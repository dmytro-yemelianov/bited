"""Export and check a self-contained evaluator bundle without running its code."""
from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path
import re
import runpy
import tempfile

ROOT = Path(__file__).resolve().parents[3]
H = runpy.run_path(str(ROOT / 'experiments/mvck/study/harness.py'))
InvalidStudy = H['InvalidStudy']
STORE_PREFIX = 'experiments/mvck/study/artifacts/'
DESCRIPTOR_PREFIX = 'verification/mvck/study/'
SMOKE_CHECKS = ('guards', 'A-rust', 'A-lean', 'B-rust', 'B-lean', 'C-rust', 'C-lean',
                'D-rust', 'D-source-model-applicability', 'D-lean')
ATTACHMENTS = (
    'docs/mvck/controlled-study.md', 'docs/mvck/review-request.md', 'docs/mvck/experiments.md',
    'experiments/mvck/study/harness.py', 'experiments/mvck/study/handoff.py',
    'scripts/mvck-study', 'scripts/mvck-handoff', 'scripts/test_mvck_study.py',
    'scripts/check-study-packets',
)
DESCRIPTORS = ('baseline-snapshot.json', 'treatments.json', 'plan.json', 'run-record.template.json')
INSTRUCTIONS = b'''# MVCK evaluator bundle

This archive is for an evaluator. It contains ALL treatment packets and must not
be mounted in a participant environment. No task or independent review is supplied.

From this directory, check content using Python 3.11 or newer:

    python3 scripts/mvck-handoff verify /path/to/the-original-archive.tar.gz --sha256 EXPECTED_SHA256
    python3 scripts/mvck-study check verification/mvck/study/treatments.json
    python3 scripts/mvck-study assess verification/mvck/study/plan.json

The expected digest must come from the coordinator. A digest establishes content
identity, not authorship or independence. Data checking does not execute archived
Rust, Lean or shell code. It requires no Rust/Lean installation or original checkout.
Assess exits 2 for the unfilled draft; this is expected and is not a failed proof.

Read docs/mvck/review-request.md and docs/mvck/controlled-study.md next. The frozen
source/proof, crate and evidence archives are content-addressed blobs named in
verification/mvck/study/baseline-snapshot.json. Public dependency/toolchain caches
are not included; rebuilding proofs requires the pinned toolchain and dependencies
described by the source archive. Bundled build logs are prior preparation checks,
not an independent review, participant costs or study results.

Keep task content and private acceptance data in a separate evaluator location.
Return review findings and opaque task/gate/ledger commitments to the coordinator.
Do not give this evaluator archive to A-D participants. Distribute only their
individual packet after the final protocol/task freeze and isolation qualification.
'''


def load(files, name):
    return json.loads(files[name])


def validate_files(files: dict[str, bytes]) -> dict:
    """Check data and declarations using the installed checker, never bundled code."""
    manifest = load(files, 'handoff-manifest.json')
    if manifest.get('schema') != 'mvck-evaluator-handoff/0.1':
        raise InvalidStudy('Unsupported evaluator bundle schema')
    inventory = {name: H['artifact'](data) for name, data in files.items() if name != 'handoff-manifest.json'}
    if inventory != manifest.get('members'):
        raise InvalidStudy('Evaluator bundle member inventory mismatch')
    for name in ('experiments/mvck/study/harness.py', 'experiments/mvck/study/handoff.py'):
        if files[name] != (ROOT / name).read_bytes():
            raise InvalidStudy('Bundled checker differs from the installed checker: ' + name)
    previews = load(files, DESCRIPTOR_PREFIX + 'treatments.json')
    descriptor = load(files, DESCRIPTOR_PREFIX + 'baseline-snapshot.json')
    baseline = descriptor['record']
    baseline_bytes = H['canonical'](baseline)
    if (descriptor['snapshot'] != H['artifact'](baseline_bytes)
            or descriptor['snapshot']['sha256'] != previews['baseline_snapshot_sha256']
            or manifest.get('baseline_snapshot_sha256') != descriptor['snapshot']['sha256']):
        raise InvalidStudy('Baseline descriptor does not identify the frozen packet source')
    references = [descriptor['snapshot'], *baseline['artifacts'].values(), previews['conventional_archive'],
                  *(previews['groups'][g]['packet'] for g in H['GROUPS'])]
    expected_blobs = {STORE_PREFIX + 'blobs/' + record['sha256'] for record in references}
    actual_blobs = {name for name in files if name.startswith(STORE_PREFIX + 'blobs/')}
    if actual_blobs != expected_blobs:
        raise InvalidStudy('Evaluator bundle has missing or extraneous artifact blobs')
    for record in references:
        if not re.fullmatch('[0-9a-f]{64}', str(record.get('sha256', ''))):
            raise InvalidStudy('Invalid evaluator artifact identifier')
        if H['artifact'](files[STORE_PREFIX + 'blobs/' + record['sha256']]) != record:
            raise InvalidStudy('Evaluator artifact integrity failure')
    snapshot_name = STORE_PREFIX + 'snapshots/' + descriptor['snapshot']['sha256'] + '.json'
    if files[snapshot_name] != baseline_bytes:
        raise InvalidStudy('Snapshot index differs from the canonical baseline record')
    with tempfile.TemporaryDirectory(prefix='mvck-handoff-check-') as temporary:
        store = Path(temporary)
        for record in references:
            H['put'](store, files[STORE_PREFIX + 'blobs/' + record['sha256']])
        H['check_packets'](store, previews)
    plan = load(files, DESCRIPTOR_PREFIX + 'plan.json')
    preview_hash = H['digest'](H['canonical'](previews))
    if plan.get('treatment_previews_sha256') != preview_hash:
        raise InvalidStudy('Study plan does not identify the bundled treatments')
    smoke = load(files, 'verification/reports/study-preparation.json')
    checks = smoke.get('checks', [])
    if (smoke.get('previews_sha256') != preview_hash
            or smoke.get('harness_sha256') != H['digest'](files['experiments/mvck/study/harness.py'])
            or len(checks) != len(SMOKE_CHECKS)
            or {item['check'] for item in checks} != set(SMOKE_CHECKS)
            or any(item.get('status') != 'passed' for item in checks)):
        raise InvalidStudy('Preparation report does not cover these exact packets')
    required = {'HANDOFF.md', *(DESCRIPTOR_PREFIX + name for name in DESCRIPTORS), *ATTACHMENTS,
                *expected_blobs, snapshot_name, 'verification/reports/study-preparation.json',
                *('verification/reports/study-' + name + '.log' for name in SMOKE_CHECKS),
                'handoff-manifest.json'}
    if set(files) != required:
        raise InvalidStudy('Unexpected evaluator bundle attachment')
    return {'schema': 'mvck-evaluator-handoff-check/0.1', 'integrity': 'passed',
            'baseline_snapshot_sha256': descriptor['snapshot']['sha256'],
            'packet_groups': list(H['GROUPS']), 'members': len(files),
            'execution_performed': False, 'independent_review_established': False,
            'declared_prerequisites_missing': H['readiness'](plan)}


def build(root: Path, store: Path, study: Path, reports: Path) -> bytes:
    files = {name: (root / name).read_bytes() for name in ATTACHMENTS}
    files.update({DESCRIPTOR_PREFIX + name: (study / name).read_bytes() for name in DESCRIPTORS})
    previews = load(files, DESCRIPTOR_PREFIX + 'treatments.json')
    H['check_packets'](store, previews)
    descriptor = load(files, DESCRIPTOR_PREFIX + 'baseline-snapshot.json')
    baseline = descriptor['record']
    references = [descriptor['snapshot'], *baseline['artifacts'].values(), previews['conventional_archive'],
                  *(previews['groups'][g]['packet'] for g in H['GROUPS'])]
    for record in references:
        files[STORE_PREFIX + 'blobs/' + record['sha256']] = H['get'](store, record)
    files[STORE_PREFIX + 'snapshots/' + descriptor['snapshot']['sha256'] + '.json'] = H['canonical'](baseline)
    for name in ('study-preparation.json', *('study-' + check + '.log' for check in SMOKE_CHECKS)):
        files['verification/reports/' + name] = (reports / name).read_bytes()
    files['HANDOFF.md'] = INSTRUCTIONS
    manifest = {'schema': 'mvck-evaluator-handoff/0.1',
                'status': 'prepared for independent review; no study execution',
                'baseline_snapshot_sha256': descriptor['snapshot']['sha256'],
                'members': {name: H['artifact'](data) for name, data in sorted(files.items())}}
    files['handoff-manifest.json'] = H['canonical'](manifest)
    validate_files(files)
    return gzip.compress(H['pack'](files), mtime=0)


def verify(data: bytes, expected_sha256: str | None = None) -> dict:
    if expected_sha256 is not None and H['digest'](data) != expected_sha256:
        raise InvalidStudy('Evaluator archive differs from the expected SHA-256')
    result = validate_files(H['unpack'](data))
    result['archive'] = H['artifact'](data)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    exporter = sub.add_parser('export')
    exporter.add_argument('--output', type=Path, required=True)
    checker = sub.add_parser('verify')
    checker.add_argument('archive', type=Path)
    checker.add_argument('--sha256', required=True)
    args = parser.parse_args()
    if args.command == 'export':
        data = build(ROOT, ROOT / 'experiments/mvck/study/artifacts',
                     ROOT / 'verification/mvck/study', ROOT / 'verification/reports')
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open('xb') as stream:
            stream.write(data)
        print(json.dumps({'archive': str(args.output), **H['artifact'](data)}, indent=2))
    else:
        print(json.dumps(verify(args.archive.read_bytes(), args.sha256), indent=2))
    return 0
