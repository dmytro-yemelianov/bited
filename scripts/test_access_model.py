"""Mutation regressions for the trusted source-access instrumentation boundary."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent


class AccessModelGuard(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        for name in ['scripts/generate-access-model', 'lean/Bited/Generated/Funs.lean',
                     'lean/Bited/Cost/Generated.lean', 'verification/mvck/access-model.json']:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)

    def tearDown(self):
        self.temporary.cleanup()

    def check_model(self):
        return subprocess.run([sys.executable, str(self.root / 'scripts/generate-access-model'), '--check'],
                              capture_output=True, text=True)

    def mutate(self, name, old, new):
        path = self.root / name
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1))

    def test_current_model(self):
        self.assertEqual(self.check_model().returncode, 0)

    def test_new_unaccounted_callee_rejected(self):
        self.mutate('lean/Bited/Generated/Funs.lean',
                    'let byte ← Slice.index_usize input i', 'let byte ← hidden_reader input i')
        result = self.check_model()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Unreviewed zero-charge call', result.stderr)

    def test_zero_charge_callee_change_requires_review(self):
        self.mutate('lean/Bited/Generated/Funs.lean', 'i - self.position', 'hidden_reader self.input')
        result = self.check_model()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Zero-access callee changed', result.stderr)

    def test_counter_removal_rejected(self):
        self.mutate('lean/Bited/Cost/Generated.lean', 'readByte input i',
                    'liftR (Slice.index_usize input i)')
        result = self.check_model()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('model drift', result.stderr)


if __name__ == '__main__':
    unittest.main()
