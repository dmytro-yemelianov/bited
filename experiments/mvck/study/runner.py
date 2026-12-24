"""Offline container-command rehearsal. Not an AI runtime or formal-target qualification."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import math
import os
from pathlib import Path
import re
import selectors
import shutil
import subprocess
import tempfile
import time
import uuid
import runpy

ROOT = Path(__file__).resolve().parents[3]
H = runpy.run_path(str(ROOT / 'experiments/mvck/study/harness.py'))
IMAGE_ID = 'sha256:854dd8ab51d62866dbd8f5431d15ce77b12983a2a4a1e1fe43a2395dc7ef9f61'


class RunnerError(RuntimeError):
    pass


@dataclass(frozen=True)
class Limits:
    memory_bytes: int = 128 * 1024 * 1024
    workspace_bytes: int = 16 * 1024 * 1024
    temporary_bytes: int = 8 * 1024 * 1024
    pids: int = 32
    cpus: float = 0.5
    command_seconds: float = 5
    total_command_seconds: float = 20
    output_bytes: int = 65536
    total_output_bytes: int = 131072
    lifetime_seconds: int = 60

    def __post_init__(self):
        for key in ('memory_bytes', 'workspace_bytes', 'temporary_bytes', 'pids', 'output_bytes', 'total_output_bytes', 'lifetime_seconds'):
            if type(getattr(self, key)) is not int or getattr(self, key) <= 0:
                raise RunnerError('Invalid limit: ' + key)
        for key in ('cpus', 'command_seconds', 'total_command_seconds'):
            value = getattr(self, key)
            if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
                raise RunnerError('Invalid limit: ' + key)
        if self.workspace_bytes + self.temporary_bytes >= self.memory_bytes:
            raise RunnerError('Writable tmpfs must leave memory for processes')
        if self.total_command_seconds >= self.lifetime_seconds:
            raise RunnerError('Container lifetime must exceed its command budget')


def verify_container(value: dict, image_id: str, limits: Limits):
    host, config = value['HostConfig'], value['Config']
    required = {'ReadonlyRootfs': True, 'NetworkMode': 'none', 'Privileged': False,
                'Memory': limits.memory_bytes, 'MemorySwap': limits.memory_bytes,
                'NanoCpus': int(limits.cpus * 1_000_000_000), 'PidsLimit': limits.pids,
                'AutoRemove': True, 'Init': True, 'IpcMode': 'private', 'CgroupnsMode': 'private'}
    if any(host.get(key) != expected for key, expected in required.items()):
        raise RunnerError('Docker did not apply the requested isolation/resource policy')
    if (value['Image'] != image_id or config['User'] != '10001:10001'
            or host.get('Binds') or host.get('Devices') or host.get('DeviceRequests')
            or host.get('DeviceCgroupRules') or host.get('LogConfig', {}).get('Type') != 'none'
            or host.get('CapAdd') or host.get('PortBindings') or host.get('PublishAllPorts')
            or host.get('PidMode', '') not in ('', 'private') or host.get('UTSMode', '')
            or host.get('UsernsMode', '') or host.get('CapDrop') != ['ALL']
            or host.get('SecurityOpt') != ['no-new-privileges=true']):
        raise RunnerError('Unexpected privilege, image, host mount or shared namespace')
    if (config.get('Entrypoint') != ['/bin/sleep'] or config.get('Cmd') != [str(limits.lifetime_seconds)]
            or config.get('Healthcheck', {}).get('Test') != ['NONE']
            or any(not e.startswith('PATH=') for e in config.get('Env', []))):
        raise RunnerError('Unexpected bootstrap command, healthcheck or inherited environment')
    expected_tmpfs = {
        '/workspace': f'rw,exec,nosuid,nodev,size={limits.workspace_bytes},uid=10001,gid=10001,mode=0700',
        '/tmp': f'rw,noexec,nosuid,nodev,size={limits.temporary_bytes},mode=1777',
    }
    if host.get('Tmpfs') != expected_tmpfs or any(m['Type'] != 'tmpfs' for m in value.get('Mounts', [])):
        raise RunnerError('Unexpected writable storage or persistent mount')


class Engine:
    """Trusted controller: Docker socket and this object must never enter a worker."""
    def __init__(self, image=IMAGE_ID):
        if image != IMAGE_ID:
            raise RunnerError('Image is not the reviewed immutable rehearsal image; revise the profile explicitly')
        docker = shutil.which('docker')
        if not docker:
            raise RunnerError('Local Docker CLI is required')
        endpoint = subprocess.check_output([docker, 'context', 'inspect', '--format', '{{.Endpoints.docker.Host}}'],
                                           text=True, timeout=10).strip()
        if not endpoint.startswith('unix:///') or not Path(endpoint.removeprefix('unix://')).is_socket():
            raise RunnerError('Rehearsal requires a local Unix-socket Docker endpoint')
        self.configuration = tempfile.TemporaryDirectory(prefix='mvck-docker-controller-')
        self.prefix = [docker, '--config', self.configuration.name, '--host', endpoint]
        self.env = {'PATH': os.defpath, 'LC_ALL': 'C'}
        try:
            info = json.loads(self.control(['info', '--format', '{{json .}}']).stdout)
            if (info['OSType'] != 'linux' or info['CgroupVersion'] != '2'
                    or not all(info.get(key) for key in ('MemoryLimit', 'SwapLimit', 'PidsLimit', 'CpuCfsQuota'))
                    or not any('seccomp' in option for option in info['SecurityOptions'])):
                raise RunnerError('Required Linux cgroup/seccomp controls are unavailable')
            descriptor = json.loads(self.control(['image', 'inspect', image]).stdout)[0]
            if (descriptor['Id'] != IMAGE_ID or 'debian@' + IMAGE_ID not in descriptor.get('RepoDigests', [])
                    or descriptor['Os'] != 'linux' or descriptor['Architecture'] != 'arm64'
                    or descriptor['Config'].get('Volumes')
                    or any(not e.startswith('PATH=') for e in descriptor['Config'].get('Env', []))):
                raise RunnerError('Rehearsal image must have no declared volumes or extra environment')
            self.image_id = descriptor['Id']
            if not re.fullmatch('sha256:[a-f0-9]{64}', self.image_id):
                raise RunnerError('Image must have a complete immutable identifier')
            self.identity = {'image_id': self.image_id, 'repo_digests': descriptor.get('RepoDigests', []),
                             'image_os': descriptor['Os'], 'image_architecture': descriptor['Architecture'],
                             'daemon': {k: info[k] for k in ('ServerVersion', 'KernelVersion', 'OperatingSystem',
                                                            'Architecture', 'CgroupVersion', 'SecurityOptions')},
                             'endpoint': 'local Unix socket; not mounted in workers'}
        except BaseException:
            self.configuration.cleanup()
            raise

    def control(self, args, *, check=True, timeout=10, input=None):
        result = subprocess.run(self.prefix + args, env=self.env, input=input,
                                capture_output=True, timeout=timeout)
        if check and result.returncode:
            raise RunnerError('Docker control failed: ' + result.stderr.decode(errors='replace')[-1000:])
        return result

    def close(self):
        self.configuration.cleanup()


class Worker:
    def __init__(self, engine: Engine, limits=Limits()):
        self.engine, self.limits = engine, limits
        self.name = 'mvck-drill-' + uuid.uuid4().hex
        self.cid = None
        self.spent = 0.0
        self.output_spent = 0
        self.records = []
        self.uploaded = False
        self.cleanup_confirmed = False

    def __enter__(self):
        limits = self.limits
        options = ['create', '--pull', 'never', '--rm', '--init', '--name', self.name,
                   '--label', 'mvck.rehearsal=' + self.name, '--network', 'none',
                   '--read-only', '--user', '10001:10001', '--cap-drop', 'ALL',
                   '--security-opt', 'no-new-privileges=true', '--ipc', 'private', '--cgroupns', 'private',
                   '--memory', str(limits.memory_bytes), '--memory-swap', str(limits.memory_bytes),
                   '--cpus', str(limits.cpus), '--pids-limit', str(limits.pids),
                   '--ulimit', 'core=0:0', '--no-healthcheck', '--log-driver', 'none',
                   '--workdir', '/workspace', '--tmpfs',
                   f'/workspace:rw,exec,nosuid,nodev,size={limits.workspace_bytes},uid=10001,gid=10001,mode=0700',
                   '--tmpfs', f'/tmp:rw,noexec,nosuid,nodev,size={limits.temporary_bytes},mode=1777',
                   '--entrypoint', '/bin/sleep', self.engine.image_id, str(limits.lifetime_seconds)]
        try:
            candidate = self.engine.control(options).stdout.decode().strip()
            if not re.fullmatch('[a-f0-9]{64}', candidate):
                raise RunnerError('Docker returned an invalid container ID')
            self.cid = candidate
            inspected = json.loads(self.engine.control(['container', 'inspect', self.cid]).stdout)[0]
            verify_container(inspected, self.engine.image_id, limits)
            self.engine.control(['container', 'start', self.cid])
            return self
        except BaseException:
            self.close()
            raise

    def close(self):
        if self.cleanup_confirmed:
            return
        identifier = self.cid or self.name
        if self.cid is None:
            # Recover a possibly-created object only when its random ownership label matches.
            result = self.engine.control(['container', 'inspect', identifier], check=False)
            if result.returncode:
                if b'No such' in result.stderr:
                    self.cleanup_confirmed = True
                    return
                raise RunnerError('Could not confirm container creation/cleanup')
            value = json.loads(result.stdout)[0]
            if value['Config'].get('Labels', {}).get('mvck.rehearsal') != self.name:
                raise RunnerError('Refusing to remove an unowned container')
            identifier = value['Id']
        try:
            result = self.engine.control(['container', 'rm', '--force', identifier], check=False)
        except subprocess.TimeoutExpired:
            result = None
        self.cleanup_confirmed = result is not None and (result.returncode == 0 or b'No such container' in result.stderr)
        if not self.cleanup_confirmed:
            # AutoRemove and a concurrent force-remove may race. Require an actual daemon not-found response.
            for _ in range(10):
                probe = self.engine.control(['container', 'inspect', identifier], check=False, timeout=2)
                if probe.returncode and (b'No such container' in probe.stderr or b'No such object' in probe.stderr):
                    self.cleanup_confirmed = True
                    break
                time.sleep(0.1)
        if not self.cleanup_confirmed:
            raise RunnerError('Container cleanup was not confirmed')

    def __exit__(self, *args):
        self.close()

    def upload(self, data: bytes, expected: dict):
        if self.uploaded or self.cid is None or self.cleanup_confirmed:
            raise RunnerError('Packet delivery is allowed only once before worker commands')
        if H['artifact'](data) != expected or len(data) > self.limits.workspace_bytes // 2:
            raise RunnerError('Unexpected or oversized packet')
        # Trusted prepared packets only. Regenerate regular entries, never forward archive links.
        files = H['unpack'](data)
        if len(files) > 2048 or sum(map(len, files.values())) > self.limits.workspace_bytes // 2:
            raise RunnerError('Packet exceeds delivery bounds')
        result = self.engine.control(['exec', '-i', '--workdir', '/workspace', '--', self.cid,
                                      '/bin/tar', '--no-same-owner', '--no-same-permissions', '-xf', '-'],
                                     input=H['pack'](files))
        self.uploaded = True
        return {'packet': expected, 'files': len(files), 'delivery_stderr_bytes': len(result.stderr)}

    def execute(self, argv: list[str]):
        if not self.uploaded or self.cleanup_confirmed:
            raise RunnerError('Worker is not available')
        if not argv or any(not isinstance(a, str) or '\0' in a for a in argv):
            raise RunnerError('Command must be a nonempty argv list')
        remaining = self.limits.total_command_seconds - self.spent
        output_remaining = self.limits.total_output_bytes - self.output_spent
        if remaining <= 0 or output_remaining <= 0:
            self.close()
            return {'status': 'budget-exhausted', 'exit_code': None, 'output': b'', 'wall_seconds': 0.0}
        timeout = min(self.limits.command_seconds, remaining)
        output_cap = min(self.limits.output_bytes, output_remaining)
        command = self.engine.prefix + ['exec', '--workdir', '/workspace/packet',
                    '--env', 'PATH=/usr/bin:/bin', '--env', 'LC_ALL=C', '--', self.cid, *argv]
        start = time.monotonic()
        process = subprocess.Popen(command, env=self.engine.env, stdin=subprocess.DEVNULL,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        output = bytearray()
        status = 'exited'
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                selector.register(process.stderr, selectors.EVENT_READ)
                while selector.get_map():
                    left = timeout - (time.monotonic() - start)
                    if left <= 0:
                        status = 'timeout'
                        break
                    for key, _ in selector.select(min(left, 0.1)):
                        chunk = os.read(key.fileobj.fileno(), 16384)
                        if not chunk:
                            selector.unregister(key.fileobj)
                            continue
                        room = output_cap - len(output)
                        output.extend(chunk[:room])
                        if len(chunk) > room:
                            status = 'output-limit'
                            break
                    if status != 'exited':
                        break
            if status != 'exited':
                # Release stream backpressure first, then destroy all exec descendants in the container.
                process.kill()
                process.wait(timeout=5)
                self.close()
            try:
                exit_code = process.wait(timeout=max(0.1, timeout - (time.monotonic() - start)))
            except subprocess.TimeoutExpired:
                status = 'timeout'
                process.kill()
                process.wait(timeout=5)
                self.close()
                exit_code = None
        except BaseException:
            process.kill()
            process.wait(timeout=5)
            self.close()
            raise
        finally:
            process.stdout.close()
            process.stderr.close()
        elapsed = time.monotonic() - start
        self.spent += elapsed
        self.output_spent += len(output)
        record = {'status': status, 'exit_code': exit_code if status == 'exited' else None,
                  'output': bytes(output), 'wall_seconds': elapsed, 'captured_bytes': len(output),
                  'container_destroyed': self.cleanup_confirmed}
        self.records.append({**record, 'argv': list(argv), 'output': H['artifact'](bytes(output))})
        return record
