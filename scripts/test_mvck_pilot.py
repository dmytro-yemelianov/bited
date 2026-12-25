"""Evidence-link tests using synthetic setup records; no trial or build execution."""
import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parent.parent
P = runpy.run_path(str(ROOT / 'scripts/mvck-pilot'))
H = P['H']
Fixture = runpy.run_path(str(ROOT / 'scripts/test_mvck_replacement.py'))['ReplacementPreparation']


class PilotEvidence(unittest.TestCase):
    def setUp(self):
        self.fixture = Fixture(methodName='runTest')
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        self.store = self.fixture.store
        self.directory = self.fixture.directory
        self.record = self.fixture.record
        self.plan = H['draft'](self.fixture.fixture.previews)
        record_sha = H['digest'](H['canonical'](self.record))
        self.plan['treatment_previews_sha256'] = record_sha
        self.plan['treatment_previews_record'] = self.save('previews.json', self.record)
        self.approval = {'authorized': True, 'replacement_previews_sha256': record_sha,
                         'allowed_build_scripts': self.record['observed']['build_scripts']}
        self.report = {'status': 'passed; no study run', 'previews_sha256': record_sha,
                       'approval_sha256': H['digest'](H['canonical'](self.approval)),
                       'observed': self.record['observed'], 'tools': self.record['compiler_info'],
                       'target': 'aarch64-apple-darwin', 'profile': 'release; overflow-checks=true',
                       'log': H['put'](self.store, b'Synthetic setup fixture; not an actual build.\n')}
        self.plan['replacement_comparator'] = {'build_approval': self.save('approval.json', self.approval),
                                                'preparation_report': self.save('report.json', self.report)}
        self.plan['sealed_task']['commitment_sha256'] = '0' * 64
        self.plan['kernel_freeze'] = self.save('freeze.json', {
            'baseline_snapshot_sha256': self.record['baseline_snapshot_sha256'],
            'sealed_task_commitment_sha256': '0' * 64})

    def save(self, name, value):
        data = H['canonical'](value)
        path = self.directory / name
        path.write_bytes(data)
        return {'path': str(path), **H['artifact'](data)}

    def test_metadata_not_execution_and_not_ready(self):
        assessment = P['assess'](self.plan, self.store)
        self.assertFalse(assessment['execution_performed'])
        self.assertFalse(assessment['metadata_complete'])
        self.assertFalse(self.fixture.marker.exists())

    def test_changed_evidence_file_rejected(self):
        Path(self.plan['replacement_comparator']['preparation_report']['path']).write_text('{}')
        with self.assertRaisesRegex(H['InvalidStudy'], 'evidence reference changed'):
            P['assess'](self.plan, self.store)

    def test_rehashed_stale_build_report_rejected(self):
        self.report['previews_sha256'] = '0' * 64
        self.plan['replacement_comparator']['preparation_report'] = self.save('report.json', self.report)
        with self.assertRaisesRegex(H['InvalidStudy'], 'does not apply'):
            P['assess'](self.plan, self.store)

    def test_rehashed_wrong_compiler_report_rejected(self):
        self.report = copy.deepcopy(self.report)
        self.report['tools']['rustc'] = 'another compiler'
        self.plan['replacement_comparator']['preparation_report'] = self.save('report.json', self.report)
        with self.assertRaisesRegex(H['InvalidStudy'], 'does not apply'):
            P['assess'](self.plan, self.store)

    def test_wrong_task_freeze_rejected(self):
        self.plan['kernel_freeze'] = self.save('freeze.json', {
            'baseline_snapshot_sha256': self.record['baseline_snapshot_sha256'],
            'sealed_task_commitment_sha256': '1' * 64})
        with self.assertRaisesRegex(H['InvalidStudy'], 'frozen kernel/task'):
            P['assess'](self.plan, self.store)

    def test_export_exact_packet_and_no_overwrite(self):
        output = self.directory / 'B.tar'
        result = P['export_packet'](self.plan, self.store, 'B', output)
        self.assertEqual(H['artifact'](output.read_bytes()), self.record['groups']['B']['packet'])
        self.assertFalse(result['execution_performed'])
        with self.assertRaises(FileExistsError):
            P['export_packet'](self.plan, self.store, 'B', output)
        self.assertFalse(self.fixture.marker.exists())

    def test_linux_rehearsal_cannot_promote_formal_or_ai_execution(self):
        self.plan['executor'].update(isolation_verified=True, fresh_contexts=True, explicit_worker_authorization=True)
        self.plan['executor']['command_rehearsal'] = self.save('qualification.json', {
            'previews_sha256': H['digest'](H['canonical'](self.record)),
            'supported_formal_targets': [], 'ai_tool_broker_qualified': False,
            'whole_trial_budget_qualified': False})
        result = P['assess'](self.plan, self.store)
        self.assertTrue(any('formal target' in s for s in result['missing']))
        self.assertTrue(any('AI tool access' in s for s in result['missing']))
        self.assertTrue(any('Whole-trial' in s for s in result['missing']))
        self.assertFalse(result['metadata_complete'])

    def test_rehearsal_for_other_packets_rejected(self):
        self.plan['executor']['command_rehearsal'] = self.save('qualification.json', {
            'previews_sha256': '0' * 64})
        with self.assertRaisesRegex(H['InvalidStudy'], 'different treatment packets'):
            P['assess'](self.plan, self.store)


if __name__ == '__main__':
    unittest.main(defaultTest='PilotEvidence')
