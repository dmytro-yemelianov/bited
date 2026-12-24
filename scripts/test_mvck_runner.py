"""Controller policy rejection tests; these do not contact Docker or run workers."""
import copy
import json
import os
import runpy
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
R = runpy.run_path(str(ROOT / 'experiments/mvck/study/runner.py'))


class FakeEngine:
    def __init__(self, result=None):
        self.calls = []
        self.result = result or subprocess.CompletedProcess([], 0, b'removed\n', b'')

    def control(self, args, **kwargs):
        self.calls.append(args)
        return self.result


class RunnerPolicy(unittest.TestCase):
    def setUp(self):
        self.limits = R['Limits']()
        l = self.limits
        self.container = {
            'Image': R['IMAGE_ID'],
            'Config': {'User': '10001:10001', 'Entrypoint': ['/bin/sleep'], 'Cmd': [str(l.lifetime_seconds)],
                       'Env': ['PATH=/usr/bin:/bin'], 'Healthcheck': {'Test': ['NONE']}},
            'HostConfig': {
                'ReadonlyRootfs': True, 'NetworkMode': 'none', 'Privileged': False,
                'Memory': l.memory_bytes, 'MemorySwap': l.memory_bytes,
                'NanoCpus': int(l.cpus * 1_000_000_000), 'PidsLimit': l.pids,
                'AutoRemove': True, 'Init': True, 'IpcMode': 'private', 'CgroupnsMode': 'private',
                'CapDrop': ['ALL'], 'SecurityOpt': ['no-new-privileges=true'], 'LogConfig': {'Type': 'none'},
                'Tmpfs': {
                    '/workspace': f'rw,exec,nosuid,nodev,size={l.workspace_bytes},uid=10001,gid=10001,mode=0700',
                    '/tmp': f'rw,noexec,nosuid,nodev,size={l.temporary_bytes},mode=1777',
                },
            },
            'Mounts': [{'Type': 'tmpfs', 'Destination': '/workspace'}],
        }

    def verify(self, value):
        R['verify_container'](value, R['IMAGE_ID'], self.limits)

    def test_expected_policy_is_accepted(self):
        self.verify(self.container)

    def test_privilege_namespace_and_mount_substitutions_rejected(self):
        for field, value in [('Privileged', True), ('NetworkMode', 'host'), ('PidMode', 'host'),
                             ('Binds', ['/:/host']), ('CapAdd', ['SYS_ADMIN']),
                             ('SecurityOpt', ['seccomp=unconfined']), ('Memory', 0),
                             ('PidsLimit', -1), ('ReadonlyRootfs', False), ('LogConfig', {'Type': 'json-file'})]:
            with self.subTest(field=field):
                modified = copy.deepcopy(self.container)
                modified['HostConfig'][field] = value
                with self.assertRaises(R['RunnerError']):
                    self.verify(modified)

    def test_root_user_bootstrap_env_and_persistent_storage_rejected(self):
        for field, value in [('User', '0:0'), ('Entrypoint', ['/bin/sh']), ('Cmd', ['99999']),
                             ('Env', ['MODEL_API_KEY=not-a-real-secret'])]:
            with self.subTest(field=field):
                modified = copy.deepcopy(self.container)
                modified['Config'][field] = value
                with self.assertRaises(R['RunnerError']):
                    self.verify(modified)
        modified = copy.deepcopy(self.container)
        modified['Mounts'].append({'Type': 'volume', 'Destination': '/shared'})
        with self.assertRaises(R['RunnerError']):
            self.verify(modified)

    def test_mutable_image_refused_before_docker_call(self):
        with patch.object(R['subprocess'], 'check_output') as command:
            with self.assertRaisesRegex(R['RunnerError'], 'immutable'):
                R['Engine']('debian:12')
            command.assert_not_called()

    def test_invalid_limit_values_rejected(self):
        for kwargs in ({'pids': True}, {'output_bytes': 0}, {'cpus': float('nan')},
                       {'command_seconds': float('inf')}, {'memory_bytes': 1},
                       {'total_command_seconds': 60}):
            with self.subTest(kwargs=kwargs):
                with self.assertRaises(R['RunnerError']):
                    R['Limits'](**kwargs)

    def test_packet_identity_and_delivery_order_rejected_before_control(self):
        engine = FakeEngine()
        worker = R['Worker'](engine)
        worker.cid = 'a' * 64
        with self.assertRaisesRegex(R['RunnerError'], 'Unexpected'):
            worker.upload(b'not a packet', {'sha256': '0' * 64, 'bytes': 0})
        with self.assertRaisesRegex(R['RunnerError'], 'not available'):
            worker.execute(['/bin/true'])
        self.assertEqual(engine.calls, [])

    def test_exhausted_command_and_output_budgets_destroy_container(self):
        for field, maximum in [('spent', self.limits.total_command_seconds),
                               ('output_spent', self.limits.total_output_bytes)]:
            engine = FakeEngine()
            worker = R['Worker'](engine)
            worker.cid = 'a' * 64
            worker.uploaded = True
            setattr(worker, field, maximum)
            result = worker.execute(['/bin/true'])
            self.assertEqual(result['status'], 'budget-exhausted')
            self.assertTrue(worker.cleanup_confirmed)
            self.assertEqual(engine.calls, [['container', 'rm', '--force', 'a' * 64]])

    def test_daemon_failure_does_not_count_as_confirmed_cleanup(self):
        engine = FakeEngine(subprocess.CompletedProcess([], 1, b'', b'Cannot connect to Docker daemon'))
        worker = R['Worker'](engine)
        worker.cid = 'a' * 64
        with patch.object(R['time'], 'sleep'):
            with self.assertRaisesRegex(R['RunnerError'], 'not confirmed'):
                worker.close()
        self.assertFalse(worker.cleanup_confirmed)

    def test_unowned_recovery_object_is_never_removed(self):
        value = {'Id': 'a' * 64, 'Config': {'Labels': {'mvck.rehearsal': 'someone-else'}}}
        engine = FakeEngine(subprocess.CompletedProcess([], 0, json.dumps([value]).encode(), b''))
        worker = R['Worker'](engine)
        with self.assertRaisesRegex(R['RunnerError'], 'unowned'):
            worker.close()
        self.assertEqual(len(engine.calls), 1)
        self.assertEqual(engine.calls[0][:2], ['container', 'inspect'])

    def test_output_limit_reaps_cli_before_removing_container(self):
        class Client:
            def __init__(self):
                out_r, out_w = os.pipe()
                err_r, err_w = os.pipe()
                os.write(out_w, b'x' * 2048)
                os.close(out_w)
                os.close(err_w)
                self.stdout = os.fdopen(out_r, 'rb', buffering=0)
                self.stderr = os.fdopen(err_r, 'rb', buffering=0)
                self.killed = self.reaped = False

            def kill(self):
                self.killed = True

            def wait(self, **kwargs):
                self.reaped = True
                return 0

        client = Client()

        class BackpressureEngine(FakeEngine):
            prefix = ['docker-placeholder']
            env = {}

            def control(self, args, **kwargs):
                if not client.killed or not client.reaped:
                    raise AssertionError('Removing a container before releasing exec-stream backpressure')
                return super().control(args, **kwargs)

        worker = R['Worker'](BackpressureEngine(), R['Limits'](output_bytes=1024))
        worker.cid = 'a' * 64
        worker.uploaded = True
        with patch.object(R['subprocess'], 'Popen', return_value=client):
            result = worker.execute(['/bin/ignored-synthetic-command'])
        self.assertEqual(result['status'], 'output-limit')
        self.assertEqual(result['captured_bytes'], 1024)
        self.assertTrue(result['container_destroyed'])


if __name__ == '__main__':
    unittest.main(defaultTest='RunnerPolicy')
