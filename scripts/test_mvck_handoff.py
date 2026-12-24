"""Synthetic bundle fixtures only; these are not independent study observations."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
M = runpy.run_path(str(ROOT / 'experiments/mvck/study/handoff.py'))
H = M['H']
Fixture = runpy.run_path(str(ROOT / 'scripts/test_mvck_study.py'))['StudyPreparation']


class EvaluatorHandoff(unittest.TestCase):
    def setUp(self):
        self.fixture = Fixture(methodName='runTest')
        self.fixture.setUp()
        self.addCleanup(self.fixture.tearDown)
        self.directory = Path(self.fixture.temporary.name)
        self.study = self.directory / 'study'
        self.study.mkdir()
        self.reports = self.directory / 'reports'
        self.reports.mkdir()
        baseline = self.fixture.baseline
        descriptor = {'snapshot': H['artifact'](H['canonical'](baseline)), 'record': baseline}
        records = {'baseline-snapshot.json': descriptor, 'treatments.json': self.fixture.previews,
                   'plan.json': H['draft'](self.fixture.previews), 'run-record.template.json': {'fixture': True}}
        for name, record in records.items():
            (self.study / name).write_bytes(H['canonical'](record))
        report = {'previews_sha256': H['digest'](H['canonical'](self.fixture.previews)),
                  'harness_sha256': H['digest']((ROOT / 'experiments/mvck/study/harness.py').read_bytes()),
                  'checks': [{'check': name, 'status': 'passed'} for name in M['SMOKE_CHECKS']]}
        (self.reports / 'study-preparation.json').write_bytes(H['canonical'](report))
        for name in M['SMOKE_CHECKS']:
            (self.reports / ('study-' + name + '.log')).write_text('Synthetic fixture, not a real check.\n')
        self.archive = M['build'](ROOT, self.fixture.store, self.study, self.reports)

    def files(self):
        return H['unpack'](self.archive)

    def rehash_manifest(self, files):
        manifest = json.loads(files['handoff-manifest.json'])
        manifest['members'] = {name: H['artifact'](data) for name, data in files.items()
                               if name != 'handoff-manifest.json'}
        files['handoff-manifest.json'] = H['canonical'](manifest)

    def test_reproducible_and_not_execution(self):
        self.assertEqual(self.archive, M['build'](ROOT, self.fixture.store, self.study, self.reports))
        checked = M['verify'](self.archive, H['digest'](self.archive))
        self.assertEqual(checked['integrity'], 'passed')
        self.assertFalse(checked['execution_performed'])
        self.assertFalse(checked['independent_review_established'])
        self.assertTrue(checked['declared_prerequisites_missing'])

    def test_expected_archive_digest_required_to_match(self):
        with self.assertRaisesRegex(H['InvalidStudy'], 'expected SHA-256'):
            M['verify'](self.archive, '0' * 64)

    def test_missing_blob_even_with_rehashed_manifest_rejected(self):
        files = self.files()
        del files[next(name for name in files if '/blobs/' in name)]
        self.rehash_manifest(files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'artifact blobs'):
            M['validate_files'](files)

    def test_changed_blob_even_with_rehashed_manifest_rejected(self):
        files = self.files()
        files[next(name for name in files if '/blobs/' in name)] = b'changed'
        self.rehash_manifest(files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'integrity failure'):
            M['validate_files'](files)

    def test_extra_attachment_rejected(self):
        files = self.files()
        files['private-task.txt'] = b'should not be exported'
        self.rehash_manifest(files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'Unexpected evaluator bundle attachment'):
            M['validate_files'](files)

    def test_stale_smoke_report_rejected(self):
        report = json.loads((self.reports / 'study-preparation.json').read_text())
        report['previews_sha256'] = '0' * 64
        (self.reports / 'study-preparation.json').write_bytes(H['canonical'](report))
        with self.assertRaisesRegex(H['InvalidStudy'], 'exact packets'):
            M['build'](ROOT, self.fixture.store, self.study, self.reports)

    def test_relocated_checker_needs_no_original_checkout(self):
        with tempfile.TemporaryDirectory(prefix='mvck-relocated-fixture-') as temporary:
            root = Path(temporary)
            packet = root / 'packet'
            for name, data in self.files().items():
                destination = packet / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
            archive = root / 'fixture.tar.gz'
            archive.write_bytes(self.archive)
            result = subprocess.run([sys.executable, 'scripts/mvck-handoff', 'verify', str(archive),
                                     '--sha256', H['digest'](self.archive)], cwd=packet,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout)['integrity'], 'passed')


if __name__ == '__main__':
    unittest.main(defaultTest='EvaluatorHandoff')
