"""Prepare the reviewed replacement B without changing frozen A/C/D packets."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[3]
H = runpy.run_path(str(ROOT / 'experiments/mvck/study/harness.py'))
InvalidStudy = H['InvalidStudy']
REGISTRY = 'registry+https://github.com/rust-lang/crates.io-index'
EXPECTED_PACKAGES = {('nom', '8.0.0'), ('memchr', '2.5.0')}
MANIFEST = b'''[package]
name = "mvck-study-task"
version = "0.0.0"
edition = "2021"
publish = false
[dependencies]
conventional = { package = "nom", version = "=8.0.0", default-features = false, features = ["std"] }
[profile.release]
overflow-checks = true
'''
CARGO_CONFIG = b'''[source.crates-io]
replace-with = "mvck-vendored"
[source.mvck-vendored]
directory = "vendor"
[net]
offline = true
'''


def tool_hash():
    return H['digest'](Path(__file__).read_bytes())


def normalize_input(input_record: dict, store: Path) -> dict:
    direct = input_record['direct_dependency']
    selection = direct['cargo_manifest_input']
    if (direct['package'], direct['version'], selection['default_features'], selection['explicit_features']) != ('nom', '=8.0.0', False, ['std']):
        raise InvalidStudy('This reviewed recipe requires nom 8.0.0 with only explicit std enabled')
    target = input_record['target_and_toolchain_assumptions']['target']
    if target != 'aarch64-apple-darwin':
        raise InvalidStudy('Replacement target differs from the frozen formal profile')
    pins = []
    for package in input_record['runtime_dependency_closure']:
        archive_path = package.get('archive_path') or direct['archive_path']
        data = Path(archive_path).read_bytes()
        if H['digest'](data) != package['archive_sha256']:
            raise InvalidStudy('Replacement source archive checksum mismatch')
        pins.append({'package': package['package'], 'version': package['version'],
                     'archive': H['put'](store, data)})
    return {'target': target, 'direct_features': ['std'], 'default_features': False,
            'packages': sorted(pins, key=lambda p: p['package'])}


def render(common: dict, configuration: dict, store: Path, lock: bytes | None = None) -> dict:
    if (configuration.get('target') != 'aarch64-apple-darwin'
            or configuration.get('default_features') is not False
            or configuration.get('direct_features') != ['std']):
        raise InvalidStudy('Unreviewed replacement feature or target configuration')
    pins = configuration['packages']
    if len(pins) != 2 or {(p['package'], p['version']) for p in pins} != EXPECTED_PACKAGES:
        raise InvalidStudy('Replacement dependency closure differs from reviewed packages')
    files = dict(common)
    files['task/Cargo.toml'] = MANIFEST
    files.pop('task/Cargo.lock', None)
    files['.cargo/config.toml'] = CARGO_CONFIG
    for pin in pins:
        sources = H['unpack'](H['get'](store, pin['archive']))
        manifest = tomllib.loads(sources['Cargo.toml'].decode())
        if (manifest['package']['name'], manifest['package']['version']) != (pin['package'], pin['version']):
            raise InvalidStudy('Source manifest differs from the pinned package identity')
        if '.cargo-checksum.json' in sources:
            raise InvalidStudy('Unexpected pre-existing vendor checksum file')
        prefix = 'vendor/' + pin['package'] + '-' + pin['version'] + '/'
        files.update({prefix + name: data for name, data in sources.items()})
        files[prefix + '.cargo-checksum.json'] = H['canonical']({
            'package': pin['archive']['sha256'],
            'files': {name: H['digest'](data) for name, data in sources.items()},
        })
    if lock is not None:
        packages = tomllib.loads(lock.decode())['package']
        registry = {(p['name'], p['version']): p for p in packages if p.get('source')}
        if len(packages) != 3 or set(registry) != EXPECTED_PACKAGES:
            raise InvalidStudy('Lockfile has missing or extra dependencies')
        root = [p for p in packages if not p.get('source')]
        if len(root) != 1 or root[0] != {'name': 'mvck-study-task', 'version': '0.0.0', 'dependencies': ['nom']}:
            raise InvalidStudy('Unexpected task package lock entry')
        for pin in pins:
            entry = registry[(pin['package'], pin['version'])]
            expected = {'name': pin['package'], 'version': pin['version'], 'source': REGISTRY,
                        'checksum': pin['archive']['sha256']}
            if pin['package'] == 'nom':
                expected['dependencies'] = ['memchr']
            if entry != expected:
                raise InvalidStudy('Registry lock identity or dependency edges differ')
        files['task/Cargo.lock'] = lock
    return files


def materialize(directory: Path, files: dict):
    for name, data in files.items():
        target = directory / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)


def toolchain(common: dict) -> tuple[Path, str]:
    channel = tomllib.loads(common['rust-toolchain.toml'].decode())['toolchain']['channel']
    result = subprocess.run(['rustup', 'which', '--toolchain', channel, 'cargo'], text=True, capture_output=True, check=True)
    return Path(result.stdout.strip()).parent, channel


def cargo_env(directory: Path, binaries: Path) -> dict:
    # Do not inherit compiler/profile wrappers, registry credentials or user Cargo configuration.
    return {'PATH': str(binaries) + ':/usr/bin:/bin', 'RUSTC': str(binaries / 'rustc'),
            'CARGO_HOME': str(directory / '.cargo-home'), 'CARGO_NET_OFFLINE': 'true',
            'CARGO_TARGET_DIR': str(directory / 'target'), 'CARGO_TERM_COLOR': 'never'}


def metadata(directory: Path, binaries: Path, target: str, locked=False) -> tuple[dict, bytes]:
    command = [str(binaries / 'cargo'), 'metadata', '--offline', '--format-version', '1',
               '--filter-platform', target, '--manifest-path', 'task/Cargo.toml']
    if locked:
        command.append('--locked')
    result = subprocess.run(command, cwd=directory, env=cargo_env(directory, binaries), capture_output=True)
    if result.returncode:
        raise InvalidStudy('Cargo metadata failed: ' + result.stderr.decode()[-3000:])
    value = json.loads(result.stdout)
    files = {str(path.relative_to(directory)): path.read_bytes() for path in directory.rglob('*')
             if path.is_file() and not path.relative_to(directory).parts[0].startswith(('.cargo-home', 'target'))}
    return inspect_metadata(value, files), result.stdout


def inspect_metadata(value: dict, files: dict) -> dict:
    packages = value['packages']
    if {(p['name'], p['version']) for p in packages} != EXPECTED_PACKAGES | {('mvck-study-task', '0.0.0')}:
        raise InvalidStudy('Cargo resolved an unexpected dependency closure')
    nodes = {n['id']: n for n in value['resolve']['nodes']}
    names = {p['id']: p['name'] for p in packages}
    if set(nodes) != set(names):
        raise InvalidStudy('Cargo selected an unexpected resolution node')
    expected_features = {'nom': ['alloc', 'std'], 'memchr': ['std'], 'mvck-study-task': []}
    expected_edges = {'nom': ['memchr'], 'memchr': [], 'mvck-study-task': ['nom']}
    builds = []
    for package in packages:
        if sorted(nodes[package['id']]['features']) != expected_features[package['name']]:
            raise InvalidStudy('Cargo selected unreviewed features')
        node = nodes[package['id']]
        if sorted(names[d] for d in node['dependencies']) != expected_edges[package['name']]:
            raise InvalidStudy('Cargo selected unreviewed dependency edges')
        if any(kind['kind'] is not None or kind['target'] is not None
               for dependency in node['deps'] for kind in dependency['dep_kinds']):
            raise InvalidStudy('Build/development/conditional dependencies require separate qualification')
        for entry in package['targets']:
            if 'proc-macro' in entry['kind']:
                raise InvalidStudy('Procedural macros require separate qualification')
            if 'custom-build' in entry['kind']:
                source = Path(entry['src_path'])
                package_dir = Path(package['manifest_path']).parent
                relative = source.relative_to(package_dir).as_posix()
                if '..' in Path(relative).parts:
                    raise InvalidStudy('Build script escapes the vendored package')
                body = files['vendor/' + package['name'] + '-' + package['version'] + '/' + relative]
                builds.append({'package': package['name'], 'version': package['version'], 'path': relative,
                               'sha256': H['digest'](body)})
    return {'features': expected_features, 'build_scripts': sorted(builds, key=lambda b: b['package'])}


def compiler_info(binaries: Path):
    return {name: subprocess.check_output([str(binaries / name), '-Vv']).decode().strip()
            for name in ('cargo', 'rustc')}


def prepare(store: Path, base: dict, input_record: dict) -> dict:
    H['check_packets'](store, base)
    common = H['unpack'](H['get'](store, base['groups']['A']['packet']))
    config = normalize_input(input_record, store)
    binaries, channel = toolchain(common)
    versions = compiler_info(binaries)
    with tempfile.TemporaryDirectory(prefix='mvck-B-prepare-') as temporary:
        directory = Path(temporary)
        materialize(directory, render(common, config, store))
        observed, raw_metadata = metadata(directory, binaries, config['target'])
        lock = (directory / 'task/Cargo.lock').read_bytes()
    files = render(common, config, store, lock)
    groups = dict(base['groups'])
    groups['B'] = {'packet': H['put'](store, H['pack'](files)),
                   'members_sha256': {name: H['digest'](data) for name, data in sorted(files.items())}}
    result = {'schema': 'mvck-replacement-treatment-previews/0.1',
              'status': 'prepared; scaffold compile and execution controls still require qualification',
              'base_previews': H['put'](store, H['canonical'](base)),
              'baseline_snapshot_sha256': base['baseline_snapshot_sha256'], 'groups': groups,
              'configuration': H['put'](store, H['canonical'](config)), 'lock': H['put'](store, lock),
              'metadata': H['put'](store, raw_metadata), 'observed': observed, 'rust_channel': channel,
              'compiler_info': versions, 'rustflags': [],
              'preparation_tool_sha256': tool_hash(),
              'limits': ['No task implementation, task content, correctness result or engineering-cost observation.',
                         'A/C/D are unchanged; B requires future task adapters and new formal evidence.']}
    check(store, result)
    return result


def check(store: Path, record: dict) -> tuple[dict, dict]:
    if record.get('preparation_tool_sha256') != tool_hash():
        raise InvalidStudy('Replacement preparation tool changed')
    base = json.loads(H['get'](store, record['base_previews']))
    H['check_packets'](store, base)
    if record['baseline_snapshot_sha256'] != base['baseline_snapshot_sha256']:
        raise InvalidStudy('Replacement references a different kernel snapshot')
    if set(record['groups']) != set(H['GROUPS']):
        raise InvalidStudy('Unexpected treatment groups')
    for group in ('A', 'C', 'D'):
        if record['groups'][group] != base['groups'][group]:
            raise InvalidStudy('Frozen ' + group + ' starting packet changed')
    common = H['unpack'](H['get'](store, base['groups']['A']['packet']))
    config = json.loads(H['get'](store, record['configuration']))
    expected = render(common, config, store, H['get'](store, record['lock']))
    actual = H['unpack'](H['get'](store, record['groups']['B']['packet']))
    if actual != expected or {n: H['digest'](d) for n, d in actual.items()} != record['groups']['B']['members_sha256']:
        raise InvalidStudy('Replacement B differs from frozen scaffold, source archives or lock')
    observed = inspect_metadata(json.loads(H['get'](store, record['metadata'])), actual)
    if observed != record['observed']:
        raise InvalidStudy('Replacement feature/build inventory differs from recorded metadata')
    if record.get('rustflags') != []:
        raise InvalidStudy('Unreviewed replacement rustflags')
    return actual, config


def smoke(store: Path, record: dict, approval: dict, reports: Path) -> dict:
    files, config = check(store, record)
    if approval.get('replacement_previews_sha256') != H['digest'](H['canonical'](record)):
        raise InvalidStudy('Build-script approval identifies a different replacement packet')
    if approval.get('authorized') is not True or approval.get('allowed_build_scripts') != record['observed']['build_scripts']:
        raise InvalidStudy('Exact build-script execution is not approved')
    binaries, channel = toolchain(files)
    versions = compiler_info(binaries)
    if versions != record['compiler_info'] or channel != record['rust_channel']:
        raise InvalidStudy('Compiler identity changed after preparation')
    with tempfile.TemporaryDirectory(prefix='mvck-B-smoke-') as temporary:
        directory = Path(temporary)
        materialize(directory, files)
        observed, _ = metadata(directory, binaries, config['target'], locked=True)
        if observed != record['observed']:
            raise InvalidStudy('Observed feature/build execution inventory changed')
        reports.mkdir(parents=True, exist_ok=True)
        command = [str(binaries / 'cargo'), 'check', '--locked', '--offline', '--release', '--lib', '-vv',
                   '--target', config['target'], '--manifest-path', 'task/Cargo.toml']
        result = subprocess.run(command, cwd=directory, env=cargo_env(directory, binaries), capture_output=True)
        log = result.stdout + result.stderr
        log_artifact = H['put'](store, log)
        (reports / 'replacement-B-rust.log').write_bytes(log)
        if result.returncode:
            raise InvalidStudy('Replacement scaffold compile failed; see replacement-B-rust.log')
    report = {'schema': 'mvck-replacement-scaffold-check/0.1', 'status': 'passed; no study run',
              'previews_sha256': H['digest'](H['canonical'](record)),
              'approval_sha256': H['digest'](H['canonical'](approval)), 'target': config['target'],
              'profile': 'release; overflow-checks=true', 'rust_channel': channel, 'tools': versions,
              'observed': observed, 'command': command, 'log': log_artifact,
              'limits': 'Setup compile only; no participant implementation, formal refinement, runtime/performance, isolation or cost result.'}
    (reports / 'replacement-B-preparation.json').write_bytes(H['canonical'](report))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--store', type=Path, default=ROOT / 'experiments/mvck/study/artifacts')
    sub = parser.add_subparsers(dest='command', required=True)
    preparer = sub.add_parser('prepare')
    preparer.add_argument('--input', type=Path, required=True)
    preparer.add_argument('--base', type=Path, required=True)
    preparer.add_argument('--output', type=Path, required=True)
    checker = sub.add_parser('check')
    checker.add_argument('record', type=Path)
    compiler = sub.add_parser('smoke')
    compiler.add_argument('record', type=Path)
    compiler.add_argument('--approval', type=Path, required=True)
    args = parser.parse_args()
    if args.command == 'prepare':
        if args.output.exists():
            raise InvalidStudy('Replacement output already exists; choose a new descriptor')
        value = prepare(args.store, json.loads(args.base.read_text()), json.loads(args.input.read_text()))
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open('xb') as stream:
            stream.write(H['canonical'](value))
        print(json.dumps({'status': value['status'], 'output': str(args.output), 'observed': value['observed']}, indent=2))
    elif args.command == 'check':
        check(args.store, json.loads(args.record.read_text()))
        print('Replacement B exact source/lock/feature recipe checked; A/C/D unchanged')
    else:
        value = smoke(args.store, json.loads(args.record.read_text()), json.loads(args.approval.read_text()), ROOT / 'verification/reports')
        print(json.dumps(value, indent=2))
    return 0
