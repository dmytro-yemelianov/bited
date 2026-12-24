"""Content-addressed MVCK study preparation; this module never launches workers."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import tarfile
import tomllib
from datetime import datetime, timezone

GROUPS = ('A', 'B', 'C', 'D')
CONTRACTS = {
    'lean/Bited/Spec/Bytes.lean': 'Bited.Spec',
    'lean/Bited/Spec/ZigZag.lean': 'Bited.Spec',
    'lean/Bited/Reference/Decode.lean': 'Bited.Reference',
    'lean/Bited/Reference/Cursor.lean': 'Bited.Reference.Cursor',
    'lean/Bited/Parsers/Reference.lean': 'Bited.Parsers.Reference',
}


class InvalidStudy(ValueError):
    pass


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False) + '\n').encode()


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def artifact(data: bytes) -> dict:
    return {'sha256': digest(data), 'bytes': len(data)}


def put(store: Path, data: bytes) -> dict:
    record = artifact(data)
    path = store / 'blobs' / record['sha256']
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with path.open('xb') as stream:
            stream.write(data)
    except FileExistsError:
        if path.read_bytes() != data:
            raise InvalidStudy('Content-addressed blob has been modified: ' + path.name)
    return record


def get(store: Path, record: dict) -> bytes:
    identifier = record.get('sha256', '')
    if not re.fullmatch('[0-9a-f]{64}', identifier):
        raise InvalidStudy('Invalid artifact identifier')
    data = (store / 'blobs' / identifier).read_bytes()
    if artifact(data) != record:
        raise InvalidStudy('Artifact integrity failure: ' + identifier)
    return data


def unpack(data: bytes) -> dict[str, bytes]:
    """Read an archive as data; reject links, duplicates and unsafe paths."""
    output = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:*') as archive:
        members = archive.getmembers()
        roots = {PurePosixPath(m.name).parts[0] for m in members if m.name}
        if len(roots) != 1:
            raise InvalidStudy('Source archive must have exactly one root')
        for member in members:
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts or '\\' in member.name:
                raise InvalidStudy('Unsafe archive path')
            if member.isdir():
                continue
            if not member.isfile() or len(path.parts) < 2:
                raise InvalidStudy('Links and special archive entries are not permitted')
            name = str(PurePosixPath(*path.parts[1:]))
            if name in output:
                raise InvalidStudy('Duplicate archive member: ' + name)
            output[name] = archive.extractfile(member).read()
    return output


def pack(files: dict[str, bytes]) -> bytes:
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode='w') as archive:
        for name, data in sorted(files.items()):
            path = PurePosixPath(name)
            if path.is_absolute() or '..' in path.parts or '\\' in name:
                raise InvalidStudy('Unsafe packet member')
            member = tarfile.TarInfo('packet/' + name)
            member.size = len(data)
            member.mode = 0o644
            member.mtime = 0
            archive.addfile(member, io.BytesIO(data))
    return stream.getvalue()


def snapshot(root: Path, store: Path) -> dict:
    report_path = root / 'verification/reports/verification.json'
    report_bytes = report_path.read_bytes()
    report = json.loads(report_bytes)
    if report.get('status') not in ('development checks passed; release gates incomplete', 'release checks passed'):
        raise InvalidStudy('No successful baseline verification record')
    for name, expected in report['source_inputs_sha256'].items():
        path = PurePosixPath(name)
        if path.is_absolute() or '..' in path.parts or digest((root / name).read_bytes()) != expected:
            raise InvalidStudy('Verified baseline input changed: ' + name)
    artifacts = {'verification': put(store, report_bytes)}
    for name, entry in report['identity'].items():
        data = (root / entry['archive']).read_bytes()
        if digest(data) != entry['sha256']:
            raise InvalidStudy('Verified archive changed: ' + name)
        artifacts[name] = put(store, data)
    evidence = report['evidence_archive']
    data = (root / evidence['path']).read_bytes()
    if digest(data) != evidence['sha256']:
        raise InvalidStudy('Baseline evidence archive changed')
    artifacts['evidence'] = put(store, data)
    record = {
        'schema': 'mvck-baseline-snapshot/0.1', 'created_at_utc': now(),
        'status': 'verified-artifact-snapshot; not a preregistered experiment',
        'source_commit': report['source_commit'], 'working_tree_dirty': report['working_tree_dirty'],
        'release_ready': report['release_ready'], 'artifacts': artifacts,
        'formal_target': report['tools']['extraction_target'],
        'confirmatory_eligible': False,
        'limits': ['Content identity does not establish independent review or task concealment.',
                   'Only archived baseline artifacts are frozen; the working tree is not a frozen run environment.'],
    }
    identifier = put(store, canonical(record))
    index = store / 'snapshots' / (identifier['sha256'] + '.json')
    index.parent.mkdir(parents=True, exist_ok=True)
    index.write_bytes(canonical(record))
    return {'snapshot': identifier, 'record': record}


def definitions_only(name: str, data: bytes) -> bytes:
    """Explicit, fail-closed contract-only export, not a general Lean rewriter."""
    if name not in CONTRACTS:
        raise InvalidStudy('Unreviewed contract export: ' + name)
    text = data.decode()
    first_proof = re.search(r'^theorem\s', text, re.M)
    if first_proof:
        if re.search(r'^\s*(?:def|abbrev|structure|inductive|instance)\b', text[first_proof.start():], re.M):
            raise InvalidStudy('Interleaved definitions require a reviewed contract export: ' + name)
        text = text[:first_proof.start()].rstrip() + '\n\nend ' + CONTRACTS[name] + '\n'
    text = text.replace('import Bited.Proofs.DecodeCost\n', '')
    if re.search(r'^\s*(?:theorem|lemma|axiom|opaque|example|#|attribute)\b', text, re.M):
        raise InvalidStudy('Proof or command leaked into a contract-only export: ' + name)
    permitted_imports = {path.removeprefix('lean/').removesuffix('.lean').replace('/', '.') for path in CONTRACTS}
    for imported in re.findall(r'^\s*import\s+(Bited\.[\w.]+)', text, re.M):
        if imported not in permitted_imports:
            raise InvalidStudy('Contract-only module imports an unreviewed kernel module: ' + name)
    return text.encode()


def runtime_files(source: dict[str, bytes]) -> dict[str, bytes]:
    kernel = tomllib.loads(source['Cargo.toml'].decode())
    if (kernel['package']['name'], kernel['package']['version']) != ('bited', '0.2.0'):
        raise InvalidStudy('This treatment recipe is pinned to bited 0.2.0')
    if kernel.get('dependencies') or kernel.get('features') or 'build.rs' in source:
        raise InvalidStudy('Runtime manifest normalization requires review for new dependencies/features/build scripts')
    files = {name: data for name, data in source.items() if name.startswith('src/') and name.endswith('.rs')}
    files.update({name: data for name, data in source.items()
                  if name.startswith('experiments/mvck/parsers/src/') and name.endswith('.rs')})
    if not files or 'src/lib.rs' not in files:
        raise InvalidStudy('Missing kernel runtime source')
    # Both C and D get identical runtime code, including prior parser implementations.
    # Remove dev-only targets/dependencies so packets do not need benchmark/oracle sources.
    files['Cargo.toml'] = b'''[package]
name = "bited"
version = "0.2.0"
edition = "2021"
rust-version = "1.88"
publish = false
[profile.release]
overflow-checks = true
'''
    files['Cargo.lock'] = b'''version = 4
[[package]]
name = "bited"
version = "0.2.0"
'''
    files['experiments/mvck/parsers/Cargo.toml'] = b'''[package]
name = "bited-mvck-parsers"
version = "0.0.0"
edition = "2021"
rust-version = "1.88"
publish = false
[dependencies]
bited = { path = "../../..", version = "=0.2.0" }
[profile.release]
overflow-checks = true
'''
    files['experiments/mvck/parsers/Cargo.lock'] = b'''version = 4
[[package]]
name = "bited"
version = "0.2.0"
[[package]]
name = "bited-mvck-parsers"
version = "0.0.0"
dependencies = ["bited"]
'''
    return files


def group_files(source: dict[str, bytes], library: dict[str, bytes]):
    # These are treatment previews. They contain no new task, hidden gate or run claim.
    common_names = ['rust-toolchain.toml', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'LICENSE-MIT']
    common = {name: source[name] for name in common_names}
    common['lakefile.toml'] = common['lakefile.toml'].replace(b'defaultTargets = ["Bited"]', b'defaultTargets = ["Task"]')
    common['lakefile.toml'] += b'\n[[lean_lib]]\nname = "Task"\nsrcDir = "lean"\n'
    common['lean/Task.lean'] = b'import Aeneas\n\n-- No task contract or implementation has been exposed.\n'
    common['task/src/lib.rs'] = b'#![forbid(unsafe_code)]\n// Placeholder only; the independently selected task is not present.\n'
    common['OPERATING-RULES.txt'] = (
        'Treatment preview only: no participant may start a task from this packet.\n'
        'Task requirements, acceptance obligations, budgets, model revision and executor isolation must be frozen first.\n'
        'No repository history, study outcome files, sibling packets, private gate or designer conversation is permitted.\n'
        'Public toolchain dependencies may be shared; no prebuilt Bited modules may enter A, B or C.\n'
        'Common Aeneas/mathlib dependencies are permitted in every group.\n'
        'Human/AI authoring, validation and review costs are recorded separately.\n'
    ).encode()
    runtime = runtime_files(source)
    contracts = {name: definitions_only(name, source[name]) for name in CONTRACTS}
    groups = {group: dict(common) for group in GROUPS}
    groups['B'].update({'vendor/conventional/' + name: data for name, data in library.items()})
    groups['C'].update(runtime)
    groups['C'].update(contracts)
    groups['D'].update(runtime)
    groups['D'].update({name: data for name, data in source.items() if name.startswith('lean/') and name.endswith('.lean')})
    for name in ['verification/coverage.json', 'verification/axioms-allowlist.json',
                 'verification/toolchain-lock.json', 'scripts/regenerate-model', 'scripts/regenerate-parsers']:
        groups['D'][name] = source[name]
    for group, files in groups.items():
        manifest = '[package]\nname = "mvck-study-task"\nversion = "0.0.0"\nedition = "2021"\npublish = false\n[dependencies]\n'
        lock = 'version = 4\n[[package]]\nname = "mvck-study-task"\nversion = "0.0.0"\n'
        if group == 'B':
            manifest += 'leb128 = { path = "../vendor/conventional", version = "=0.2.5" }\n'
            lock += 'dependencies = ["leb128"]\n[[package]]\nname = "leb128"\nversion = "0.2.5"\n'
        elif group in ('C', 'D'):
            manifest += 'bited = { path = "..", version = "=0.2.0" }\nbited-mvck-parsers = { path = "../experiments/mvck/parsers", version = "=0.0.0" }\n'
            lock += 'dependencies = ["bited", "bited-mvck-parsers"]\n[[package]]\nname = "bited"\nversion = "0.2.0"\n[[package]]\nname = "bited-mvck-parsers"\nversion = "0.0.0"\ndependencies = ["bited"]\n'
        manifest += '[profile.release]\noverflow-checks = true\n'
        files['task/Cargo.toml'] = manifest.encode()
        files['task/Cargo.lock'] = lock.encode()
    return groups, contracts


def prepare(store: Path, snapshot_record: dict, conventional: bytes, conventional_pin: dict) -> dict:
    get(store, artifact(canonical(snapshot_record)))
    source = unpack(get(store, snapshot_record['artifacts']['lean_package']))
    if digest(conventional) != conventional_pin['checksum']:
        raise InvalidStudy('Conventional library does not match its pinned registry checksum')
    library = unpack(conventional)
    groups, contracts = group_files(source, library)
    records = {}
    for group, files in groups.items():
        packet = put(store, pack(files))
        records[group] = {'packet': packet, 'members_sha256': {name: digest(data) for name, data in sorted(files.items())}}
    result = {
        'schema': 'mvck-treatment-previews/0.1', 'created_at_utc': now(),
        'status': 'prepared; not authorized or eligible for worker execution',
        'baseline_snapshot_sha256': digest(canonical(snapshot_record)),
        'groups': records, 'conventional_library': conventional_pin,
        'conventional_archive': put(store, conventional),
        'preparation_tool_sha256': digest(Path(__file__).read_bytes()),
        'runtime_C_D_identical': True,
        'contract_exports': {name: {'original_sha256': digest(source[name]), 'definitions_sha256': digest(data)}
                             for name, data in contracts.items()},
        'runtime_manifest_normalization': 'Only dev dependencies/targets and publication metadata are removed; C/D use identical manifests. Source-model applicability must be rechecked in the prepared D packet.',
        'limits': ['Packet separation is not OS isolation.', 'No costs or outcomes have been measured.',
                   'B is a proposed comparator until an independent evaluator assesses suitability for the sealed task.'],
    }
    check_packets(store, result)
    return result


def check_packets(store: Path, record: dict) -> None:
    if record.get('preparation_tool_sha256') != digest(Path(__file__).read_bytes()):
        raise InvalidStudy('Preparation tool changed; regenerate previews before preregistration')
    identifier = record.get('baseline_snapshot_sha256', '')
    if not re.fullmatch('[0-9a-f]{64}', identifier):
        raise InvalidStudy('Invalid baseline reference')
    path = store / 'blobs' / identifier
    baseline = json.loads(get(store, {'sha256': identifier, 'bytes': path.stat().st_size}))
    source = unpack(get(store, baseline['artifacts']['lean_package']))
    conventional = get(store, record['conventional_archive'])
    if digest(conventional) != record['conventional_library']['checksum']:
        raise InvalidStudy('Conventional library checksum changed')
    expected, _ = group_files(source, unpack(conventional))
    groups = {}
    for group in GROUPS:
        entry = record['groups'][group]
        files = unpack(get(store, entry['packet']))
        if {name: digest(data) for name, data in files.items()} != entry['members_sha256']:
            raise InvalidStudy('Packet member inventory mismatch: ' + group)
        if files != expected[group]:
            raise InvalidStudy('Packet no longer matches frozen source and treatment recipe: ' + group)
        if any('/.git/' in '/' + name or name.startswith(('.lake/', 'verification/reports/')) for name in files):
            raise InvalidStudy('History, build cache or outcome leakage: ' + group)
        groups[group] = files
    for group in ('A', 'B'):
        if any(name.startswith(('src/', 'lean/Bited', 'experiments/mvck/parsers/')) for name in groups[group]):
            raise InvalidStudy('MVCK implementation/specification leaked to ' + group)
    c_contracts = {name for name in groups['C'] if name.startswith('lean/Bited')}
    if c_contracts != set(CONTRACTS):
        raise InvalidStudy('C received an unapproved formal artifact')
    for name in c_contracts:
        if groups['C'][name] != definitions_only(name, groups['D'][name]):
            raise InvalidStudy('C/D formal definitions differ: ' + name)
    c_runtime = {name: data for name, data in groups['C'].items() if name.endswith('.rs') or name.endswith(('Cargo.toml', 'Cargo.lock'))}
    d_runtime = {name: data for name, data in groups['D'].items() if name.endswith('.rs') or name.endswith(('Cargo.toml', 'Cargo.lock'))}
    if c_runtime != d_runtime:
        raise InvalidStudy('C/D starting implementation differs')


def readiness(plan: dict) -> list[str]:
    """Check declared metadata only; this cannot establish independence or authorize execution."""
    missing = []
    if plan.get('phase') != 'preregistered':
        missing.append('Protocol is a draft, not a preregistration')
    reviewer = plan.get('independent_review', {})
    authors = plan.get('design_authors', [])
    if (not reviewer.get('reviewer_id') or not reviewer.get('independence_attested')
            or reviewer.get('reviewer_id') in authors or not authors
            or reviewer.get('status') != 'accepted' or reviewer.get('unresolved_blockers') != []):
        missing.append('Independent specification/assumption review is incomplete')
    task = plan.get('sealed_task', {})
    if (not re.fullmatch('[0-9a-f]{64}', str(task.get('commitment_sha256', ''))) or not task.get('selected_before_kernel_freeze')
            or not task.get('designer_unexposed') or not task.get('independent_selector_id')
            or task.get('independent_selector_id') in authors):
        missing.append('Independent, concealed task commitment is missing')
    if any(not re.fullmatch('[0-9a-f]{64}', str(task.get(key, ''))) for key in ('acceptance_gate_sha256', 'obligation_ledger_sha256')):
        missing.append('Common acceptance gate and obligation ledger are not frozen')
    model = plan.get('model', {})
    if (not all(isinstance(model.get(key), str) and model[key].strip() for key in ('provider', 'model', 'revision', 'usage_meter'))
            or not isinstance(model.get('sampling_parameters'), dict)):
        missing.append('Exact model revision and real usage metering are not configured')
    budgets = plan.get('equal_per_arm_budgets', {})
    required = ('input_tokens', 'output_tokens', 'human_active_minutes', 'unattended_seconds', 'max_cost_usd')
    if (any(type(budgets.get(key)) not in (int, float) or not math.isfinite(budgets[key]) or budgets[key] <= 0 for key in required)
            or any(type(budgets.get(key)) is not int for key in ('input_tokens', 'output_tokens'))):
        missing.append('Equal complete per-arm budgets are not frozen')
    if not plan.get('comparator_suitability_reviewed'):
        missing.append('Conventional-library suitability for the task has not been reviewed')
    executor = plan.get('executor', {})
    if not executor.get('fresh_contexts') or not executor.get('isolation_verified') or not executor.get('explicit_worker_authorization'):
        missing.append('Fresh worker contexts, enforced isolation and explicit worker authorization are incomplete')
    if plan.get('groups') != list(GROUPS) or not plan.get('decision_rule') or not plan.get('stopping_rule'):
        missing.append('Groups, stopping rule or analysis decision rule are incomplete')
    return missing


def draft(previews: dict) -> dict:
    return {
        'schema': 'mvck-study-plan/0.1', 'phase': 'draft', 'groups': list(GROUPS),
        'design_authors': ['kernel-and-parser-author'],
        'treatment_previews_sha256': digest(canonical(previews)),
        'independent_review': {'reviewer_id': None, 'independence_attested': False, 'status': 'not-run', 'unresolved_blockers': None},
        'sealed_task': {'commitment_sha256': None, 'independent_selector_id': None,
                        'selected_before_kernel_freeze': False, 'designer_unexposed': False,
                        'acceptance_gate_sha256': None, 'obligation_ledger_sha256': None},
        'model': {'provider': None, 'model': None, 'revision': None, 'usage_meter': None, 'sampling_parameters': None},
        'equal_per_arm_budgets': {'input_tokens': 120000, 'output_tokens': 30000,
                                 'human_active_minutes': 60, 'unattended_seconds': 3600, 'max_cost_usd': None},
        'budget_status': 'proposed pilot caps; no spend or worker execution is authorized',
        'comparator_suitability_reviewed': False,
        'executor': {'fresh_contexts': False, 'isolation_verified': False, 'explicit_worker_authorization': False},
        'decision_rule': None, 'stopping_rule': 'Stop at the first exhausted cap; retain budget failures as censored outcomes.',
        'results': {group: {'status': 'not-run', 'usage': None, 'artifacts': None} for group in GROUPS},
        'inference_limits': 'Preparation and harness self-tests are not experimental observations. Pilot tasks cannot become held-out confirmatory evidence retrospectively.',
    }


def main(root: Path):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--store', type=Path, default=root / 'experiments/mvck/study/artifacts')
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('snapshot')
    prepare_parser = sub.add_parser('prepare')
    prepare_parser.add_argument('snapshot', type=Path)
    prepare_parser.add_argument('--conventional-crate', type=Path, required=True)
    prepare_parser.add_argument('--output', type=Path, required=True)
    check_parser = sub.add_parser('check')
    check_parser.add_argument('previews', type=Path)
    assess_parser = sub.add_parser('assess')
    assess_parser.add_argument('plan', type=Path)
    args = parser.parse_args()
    if args.command == 'snapshot':
        print(json.dumps(snapshot(root, args.store), indent=2))
    elif args.command == 'prepare':
        if any((args.output / name).exists() for name in ('treatments.json', 'plan.json')):
            raise InvalidStudy('Study descriptors already exist; prepare into a new output directory')
        snap = json.loads(args.snapshot.read_text())
        lock = tomllib.loads((root / 'Cargo.lock').read_text())
        selected = next(p for p in lock['package'] if p['name'] == 'leb128' and p['version'] == '0.2.5')
        previews = prepare(args.store, snap, args.conventional_crate.read_bytes(), selected)
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / 'treatments.json').write_bytes(canonical(previews))
        (args.output / 'plan.json').write_text(json.dumps(draft(previews), indent=2) + '\n')
        print(json.dumps({'output': str(args.output), 'groups': list(GROUPS), 'readiness': 'blocked by explicit preregistration inputs'}, indent=2))
    elif args.command == 'check':
        check_packets(args.store, json.loads(args.previews.read_text()))
        print('A–D packet integrity, C/D runtime equality and proof-disclosure boundaries checked')
    else:
        plan = json.loads(args.plan.read_text())
        previews = json.loads((args.plan.parent / 'treatments.json').read_text())
        check_packets(args.store, previews)
        missing = readiness(plan)
        if plan.get('treatment_previews_sha256') != digest(canonical(previews)):
            missing.append('Plan does not identify these exact treatment previews')
        print(json.dumps({'metadata_complete': not missing, 'execution_performed': False, 'missing': missing}, indent=2))
        return 2 if missing else 0
    return 0
