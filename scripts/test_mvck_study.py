"""Adversarial preparation checks; these fixtures are not study observations."""
import copy
import io
import json
from pathlib import Path
import runpy
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
H = runpy.run_path(str(ROOT / 'experiments/mvck/study/harness.py'))


class StudyPreparation(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.store = Path(self.temporary.name) / 'store'
        self.source = {
            'Cargo.toml': b'[package]\nname="bited"\nversion="0.2.0"\n',
            'src/lib.rs': b'pub fn kernel() -> u8 { 1 }\n',
            'experiments/mvck/parsers/src/lib.rs': b'pub fn adapter() -> u8 { bited::kernel() }\n',
            'rust-toolchain.toml': b'[toolchain]\nchannel="1.88.0"\n',
            'lean-toolchain': b'leanprover/lean4:v4.31.0\n',
            'lakefile.toml': b'name="bited"\ndefaultTargets = ["Bited"]\n',
            'lake-manifest.json': b'{}\n', 'LICENSE-MIT': b'fixture license\n',
            'verification/coverage.json': b'{}\n', 'verification/axioms-allowlist.json': b'{}\n',
            'verification/toolchain-lock.json': b'{}\n',
            'scripts/regenerate-model': b'# fixture only\n', 'scripts/regenerate-parsers': b'# fixture only\n',
            'lean/Bited/Refinement/PrivateProof.lean': b'theorem prior_correct : True := trivial\n',
        }
        for name, namespace in H['CONTRACTS'].items():
            self.source[name] = ('namespace ' + namespace + '\ndef contract : Nat := 1\n'
                'theorem supplied_proof : contract = 1 := rfl\nend ' + namespace + '\n').encode()
        self.baseline = {'schema': 'mvck-baseline-snapshot/0.1',
                         'artifacts': {'lean_package': H['put'](self.store, H['pack'](self.source))}}
        H['put'](self.store, H['canonical'](self.baseline))
        self.library = H['pack']({'Cargo.toml': b'[package]\nname="leb128"\nversion="0.2.5"\n',
                                  'src/lib.rs': b'pub fn conventional() {}\n'})
        self.pin = {'name': 'leb128', 'version': '0.2.5', 'checksum': H['digest'](self.library)}
        self.previews = H['prepare'](self.store, self.baseline, self.library, self.pin)

    def tearDown(self):
        self.temporary.cleanup()

    def packet(self, group):
        return H['unpack'](H['get'](self.store, self.previews['groups'][group]['packet']))

    def replace_packet(self, group, files):
        self.previews['groups'][group] = {
            'packet': H['put'](self.store, H['pack'](files)),
            'members_sha256': {name: H['digest'](data) for name, data in files.items()}}

    def test_groups_and_runtime_identity(self):
        H['check_packets'](self.store, self.previews)
        self.assertEqual(self.packet('C')['src/lib.rs'], self.packet('D')['src/lib.rs'])
        self.assertFalse(any(name.startswith('src/') for name in self.packet('A')))
        self.assertTrue(any(name.startswith('vendor/conventional/') for name in self.packet('B')))

    def test_contracts_without_supplied_proofs(self):
        for name in H['CONTRACTS']:
            self.assertNotIn(b'theorem supplied_proof', self.packet('C')[name])
            self.assertIn(b'theorem supplied_proof', self.packet('D')[name])

    def test_interleaved_definition_export_rejected(self):
        name = next(iter(H['CONTRACTS']))
        changed = self.source[name] + b'def later_contract : Nat := 2\n'
        with self.assertRaisesRegex(H['InvalidStudy'], 'Interleaved'):
            H['definitions_only'](name, changed)

    def test_transitive_parser_proof_import_rejected(self):
        name = next(iter(H['CONTRACTS']))
        changed = b'import Bited.Parsers.Refinement\n' + self.source[name]
        with self.assertRaisesRegex(H['InvalidStudy'], 'unreviewed kernel module'):
            H['definitions_only'](name, changed)

    def test_proof_leak_even_with_rehashed_manifest_rejected(self):
        files = self.packet('C')
        files['lean/Bited/Refinement/Leaked.lean'] = b'theorem leaked : True := trivial\n'
        self.replace_packet('C', files)
        with self.assertRaises(H['InvalidStudy']):
            H['check_packets'](self.store, self.previews)

    def test_coordinated_runtime_change_rejected(self):
        for group in ['C', 'D']:
            files = self.packet(group)
            files['src/lib.rs'] = b'pub fn kernel() -> u8 { 2 }\n'
            self.replace_packet(group, files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'frozen source'):
            H['check_packets'](self.store, self.previews)

    def test_code_hidden_in_common_placeholder_rejected(self):
        files = self.packet('A')
        files['task/src/lib.rs'] = self.source['src/lib.rs']
        self.replace_packet('A', files)
        with self.assertRaises(H['InvalidStudy']):
            H['check_packets'](self.store, self.previews)

    def test_blob_tampering_rejected(self):
        record = self.previews['groups']['D']['packet']
        (self.store / 'blobs' / record['sha256']).write_bytes(b'changed')
        with self.assertRaisesRegex(H['InvalidStudy'], 'integrity'):
            H['get'](self.store, record)

    def test_wrong_registry_checksum_rejected(self):
        pin = {**self.pin, 'checksum': '0' * 64}
        with self.assertRaisesRegex(H['InvalidStudy'], 'registry checksum'):
            H['prepare'](self.store, self.baseline, self.library, pin)

    def test_reopened_snapshot_metadata_rejected(self):
        baseline = copy.deepcopy(self.baseline)
        baseline['unreviewed_change'] = True
        with self.assertRaises(FileNotFoundError):
            H['prepare'](self.store, baseline, self.library, self.pin)

    def test_draft_is_not_ready(self):
        plan = H['draft'](self.previews)
        self.assertGreaterEqual(len(H['readiness'](plan)), 8)
        self.assertTrue(all(item['status'] == 'not-run' for item in plan['results'].values()))

    def test_nonfinite_budget_is_not_accepted(self):
        plan = H['draft'](self.previews)
        plan['equal_per_arm_budgets'] = {name: float('nan') for name in plan['equal_per_arm_budgets']}
        self.assertTrue(any('budgets' in item for item in H['readiness'](plan)))

    def test_designer_cannot_be_independent_reviewer(self):
        plan = H['draft'](self.previews)
        plan['independent_review'] = {'reviewer_id': plan['design_authors'][0], 'independence_attested': True,
                                      'status': 'accepted', 'unresolved_blockers': []}
        self.assertTrue(any('review' in item.lower() for item in H['readiness'](plan)))

    def test_designer_cannot_be_independent_task_selector(self):
        plan = H['draft'](self.previews)
        plan['sealed_task'].update(commitment_sha256='0' * 64, selected_before_kernel_freeze=True,
                                  designer_unexposed=True, independent_selector_id=plan['design_authors'][0])
        self.assertTrue(any('concealed task' in item for item in H['readiness'](plan)))

    def test_archive_links_and_traversal_rejected(self):
        for name, link in [('packet/../../outside', False), ('packet/link', True)]:
            data = io.BytesIO()
            with tarfile.open(fileobj=data, mode='w') as archive:
                member = tarfile.TarInfo(name)
                if link:
                    member.type = tarfile.SYMTYPE
                    member.linkname = '/outside'
                archive.addfile(member)
            with self.assertRaises(H['InvalidStudy']):
                H['unpack'](data.getvalue())


if __name__ == '__main__':
    unittest.main()
