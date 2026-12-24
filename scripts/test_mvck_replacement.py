"""Replacement preparation guards with synthetic sources; never a study trial."""
import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parent.parent
M = runpy.run_path(str(ROOT / 'experiments/mvck/study/replacement.py'))
H = M['H']
Fixture = runpy.run_path(str(ROOT / 'scripts/test_mvck_study.py'))['StudyPreparation']


class ReplacementPreparation(unittest.TestCase):
    def setUp(self):
        self.fixture = Fixture(methodName='runTest')
        self.fixture.setUp()
        self.addCleanup(self.fixture.tearDown)
        self.directory = Path(self.fixture.temporary.name)
        self.store = self.fixture.store
        self.marker = self.directory / 'BUILD_SCRIPT_EXECUTED'
        self.sources = {
            'nom': {'Cargo.toml': b'''[package]
name="nom"
version="8.0.0"
edition="2021"
[dependencies]
memchr={version="2.3",default-features=false}
[features]
default=["std"]
alloc=[]
std=["alloc","memchr/std"]
''', 'src/lib.rs': b'pub fn primitive() {}\n'},
            'memchr': {'Cargo.toml': b'''[package]
name="memchr"
version="2.5.0"
edition="2018"
[features]
default=["std"]
std=[]
''', 'src/lib.rs': b'pub fn primitive() {}\n',
                       'build.rs': ('fn main() { std::fs::write(' + json.dumps(str(self.marker))
                                    + ', b"executed").unwrap(); }\n').encode()},
        }
        self.input = self.make_input()
        self.record = M['prepare'](self.store, self.fixture.previews, self.input)

    def make_input(self):
        pins = []
        for name, version in [('nom', '8.0.0'), ('memchr', '2.5.0')]:
            data = H['pack'](self.sources[name])
            archive = self.directory / (name + '.tar')
            archive.write_bytes(data)
            pins.append({'package': name, 'version': version, 'archive_path': str(archive),
                         'archive_sha256': H['digest'](data)})
        return {'direct_dependency': {'package': 'nom', 'version': '=8.0.0',
                    'archive_path': pins[0]['archive_path'], 'cargo_manifest_input': {
                        'default_features': False, 'explicit_features': ['std']}},
                'runtime_dependency_closure': pins,
                'target_and_toolchain_assumptions': {'target': 'aarch64-apple-darwin'}}

    def rewrite_packet(self, files):
        self.record['groups']['B'] = {'packet': H['put'](self.store, H['pack'](files)),
                                      'members_sha256': {n: H['digest'](d) for n, d in files.items()}}

    def test_preparation_does_not_execute_build_script(self):
        self.assertFalse(self.marker.exists())
        self.assertEqual(self.record['observed']['build_scripts'][0]['package'], 'memchr')
        self.assertEqual(self.record['observed']['features']['nom'], ['alloc', 'std'])

    def test_frozen_other_groups_preserved(self):
        for group in ('A', 'C', 'D'):
            self.assertEqual(self.record['groups'][group], self.fixture.previews['groups'][group])
        M['check'](self.store, self.record)

    def test_changed_frozen_group_rejected(self):
        self.record['groups']['C'] = copy.deepcopy(self.record['groups']['B'])
        with self.assertRaisesRegex(H['InvalidStudy'], 'Frozen C'):
            M['check'](self.store, self.record)

    def test_hidden_task_implementation_rejected(self):
        files, _ = M['check'](self.store, self.record)
        files['task/src/lib.rs'] = b'pub fn secretly_preimplemented() {}\n'
        self.rewrite_packet(files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'Replacement B differs'):
            M['check'](self.store, self.record)

    def test_changed_vendor_source_even_rehashed_rejected(self):
        files, _ = M['check'](self.store, self.record)
        files['vendor/nom-8.0.0/src/lib.rs'] += b'// changed\n'
        self.rewrite_packet(files)
        with self.assertRaisesRegex(H['InvalidStudy'], 'Replacement B differs'):
            M['check'](self.store, self.record)

    def test_lock_checksum_mutation_rejected(self):
        lock = H['get'](self.store, self.record['lock'])
        checksum = self.input['runtime_dependency_closure'][0]['archive_sha256'].encode()
        self.record['lock'] = H['put'](self.store, lock.replace(checksum, b'0' * 64))
        with self.assertRaisesRegex(H['InvalidStudy'], 'Registry lock identity'):
            M['check'](self.store, self.record)

    def test_forged_observed_inventory_rejected(self):
        self.record['observed']['build_scripts'] = []
        with self.assertRaisesRegex(H['InvalidStudy'], 'inventory differs'):
            M['check'](self.store, self.record)

    def test_unapproved_compile_rejected_before_build(self):
        approval = {'replacement_previews_sha256': H['digest'](H['canonical'](self.record)),
                    'authorized': False, 'allowed_build_scripts': self.record['observed']['build_scripts']}
        with self.assertRaisesRegex(H['InvalidStudy'], 'not approved'):
            M['smoke'](self.store, self.record, approval, self.directory / 'reports')
        self.assertFalse(self.marker.exists())

    def test_approval_for_other_packet_rejected(self):
        with self.assertRaisesRegex(H['InvalidStudy'], 'different replacement'):
            M['smoke'](self.store, self.record, {'replacement_previews_sha256': '0' * 64}, self.directory / 'reports')
        self.assertFalse(self.marker.exists())

    def test_proc_macro_source_rejected_without_execution(self):
        self.sources['nom']['Cargo.toml'] += b'\n[lib]\nproc-macro=true\n'
        with self.assertRaisesRegex(H['InvalidStudy'], 'Procedural macros'):
            M['prepare'](self.store, self.fixture.previews, self.make_input())
        self.assertFalse(self.marker.exists())

    def test_wrong_archive_checksum_rejected(self):
        self.input['runtime_dependency_closure'][0]['archive_sha256'] = '0' * 64
        with self.assertRaisesRegex(H['InvalidStudy'], 'checksum mismatch'):
            M['prepare'](self.store, self.fixture.previews, self.input)

    def test_changed_target_rejected(self):
        self.input['target_and_toolchain_assumptions']['target'] = 'wasm32-wasip1'
        with self.assertRaisesRegex(H['InvalidStudy'], 'target differs'):
            M['prepare'](self.store, self.fixture.previews, self.input)

    def test_repeat_preparation_has_identical_packet(self):
        repeat = M['prepare'](self.store, self.fixture.previews, self.input)
        self.assertEqual(self.record['groups']['B']['packet'], repeat['groups']['B']['packet'])
        self.assertFalse(self.marker.exists())


if __name__ == '__main__':
    unittest.main(defaultTest='ReplacementPreparation')
