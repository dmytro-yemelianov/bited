"""Mutation checks for adapter source linking and byte-read instrumentation."""
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
linker = runpy.run_path(str(ROOT / 'scripts/regenerate-parsers'))


class SharedSourceLink(unittest.TestCase):
    def fixtures(self):
        core = '/-- shared -/\ndef shared (x : Nat) : Nat := x + 1\n'
        raw = 'namespace Bited.Parsers.Raw\n/-- shared -/\ndef bited.shared (x : Nat) : Nat := x + 1\n'
        for name in ['read_length', 'read_frame', 'read_record']:
            raw += f'/-- adapter -/\ndef {name} (x : Nat) : Nat := bited.shared x\n'
        return raw + 'end Bited.Parsers.Raw\n', core

    def test_shared_definition_links(self):
        raw, core = self.fixtures()
        text, inventory = linker['link'](raw, core, 'Funs')
        self.assertEqual(set(inventory), {'shared'})
        self.assertIn('Bited.Generated.shared', text)
        self.assertNotIn('def bited.shared', text)

    def test_body_change_rejected(self):
        raw, core = self.fixtures()
        with self.assertRaisesRegex(ValueError, 'differs from core'):
            linker['link'](raw.replace('x + 1', 'x + 2'), core, 'Funs')

    def test_identifier_boundaries_preserved(self):
        tokens = linker['semantic_tokens']
        self.assertNotEqual(tokens('def f := g x'), tokens('def f := gx'))
        self.assertEqual(tokens('def f := g x'), tokens('def f :=\n g   x'))

    def test_semantic_attribute_change_rejected(self):
        raw, core = self.fixtures()
        with self.assertRaisesRegex(ValueError, 'differs from core'):
            linker['link'](raw.replace('def bited.shared', '@[irreducible]\ndef bited.shared'), core, 'Funs')

    def test_unknown_adapter_rejected(self):
        raw, core = self.fixtures()
        raw = raw.replace('end Bited.Parsers.Raw', '/-- unexpected -/\ndef extra := 0\nend Bited.Parsers.Raw')
        with self.assertRaisesRegex(ValueError, 'Unexpected adapter'):
            linker['link'](raw, core, 'Funs')


class ParserAccessGuard(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        for name in ['scripts/generate-parser-access-model', 'scripts/regenerate-parsers',
                     'scripts/generate-access-model', 'lean/Bited/Generated/Funs.lean',
                     'lean/Bited/Cost/Generated.lean', 'verification/mvck/access-model.json',
                     'lean/Bited/Parsers/Generated/Funs.lean', 'lean/Bited/Parsers/GeneratedAccess.lean']:
            target = self.root / name
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / name, target)

    def tearDown(self):
        self.temporary.cleanup()

    def run_guard(self):
        return subprocess.run([sys.executable, str(self.root / 'scripts/generate-parser-access-model'), '--check'],
                              capture_output=True, text=True)

    def test_current_model(self):
        self.assertEqual(self.run_guard().returncode, 0)

    def test_hidden_callee_rejected(self):
        path = self.root / 'lean/Bited/Parsers/Generated/Funs.lean'
        text = path.read_text().replace('Bited.Generated.cursor.Cursor.impl.position cursor', 'hidden_read cursor', 1)
        path.write_text(text)
        result = self.run_guard()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Unaccounted adapter operation', result.stderr)


if __name__ == '__main__':
    unittest.main()
