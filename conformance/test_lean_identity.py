# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""lean_identity(): evidence names the Lean sources by content, the same from any copy."""
import hashlib
import shutil
import tempfile
import unittest
from pathlib import Path

from lean_identity import lean_identity, lean_inputs, lean_sources_sha256, seam_lean_version


FIXTURE_VERSION = '0.9.0'


class LeanIdentityTest(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.top = Path(t.name).resolve()
        self.root = self.top / 'a'
        files = {
            'SeaM/Core/Syntax.lean': 'def x := 1\n',
            'SeaMTest/T.lean': 'example : 1 = 1 := rfl\n',
            'SeaM.lean': 'import SeaM.Core.Syntax\n',
            'Audit.lean': '#print axioms x\n',
            'lakefile.toml': f'name = "seam"\nversion = "{FIXTURE_VERSION}"\n\n[[lean_lib]]\nversion = "9"\n',
            'lean-toolchain': 'leanprover/lean4:v4.35.0\n',
            'lake-manifest.json': '{}\n',
            'README.md': 'not an input\n',
            'scripts/Gate.lean': 'not an input\n',
        }
        for rel, text in files.items():
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text(text)

    def test_inputs(self):
        self.assertEqual(lean_inputs(self.root),
                         ['Audit.lean', 'SeaM.lean', 'SeaM/Core/Syntax.lean', 'SeaMTest/T.lean',
                          'lake-manifest.json', 'lakefile.toml', 'lean-toolchain'])

    def test_hash_of_sorted_lines(self):
        lines = ''.join(f'{hashlib.sha256((self.root / p).read_bytes()).hexdigest()}  {p}\n'
                        for p in lean_inputs(self.root))
        self.assertEqual(lean_sources_sha256(self.root), hashlib.sha256(lines.encode()).hexdigest())

    def test_same_from_a_copy_and_outside_git(self):
        copy = self.top / 'elsewhere' / 'b'
        shutil.copytree(self.root, copy)
        self.assertEqual(lean_identity(copy), lean_identity(self.root))
        self.assertEqual(lean_identity(self.root)['seam_lean_version'], FIXTURE_VERSION)

    def test_changes_with_content_and_names(self):
        before = lean_sources_sha256(self.root)
        (self.root / 'README.md').write_text('changed\n')
        (self.root / 'scripts/Gate.lean').write_text('changed\n')
        self.assertEqual(lean_sources_sha256(self.root), before)
        for rel in ('SeaMTest/T.lean', 'lean-toolchain', 'Audit.lean'):
            (self.root / rel).write_text((self.root / rel).read_text() + '-- x\n')
            after = lean_sources_sha256(self.root)
            self.assertNotEqual(after, before, rel)
            before = after
        (self.root / 'SeaM/Core/Syntax.lean').rename(self.root / 'SeaM/Core/Other.lean')
        self.assertNotEqual(lean_sources_sha256(self.root), before)

    def test_value_is_sha256_hex(self):
        self.assertRegex(lean_sources_sha256(self.root), r'\A[0-9a-f]{64}\Z')

    def test_missing_input_refused(self):
        (self.root / 'lake-manifest.json').unlink()
        with self.assertRaisesRegex(FileNotFoundError, 'lake-manifest.json'):
            lean_sources_sha256(self.root)

    def test_version_is_top_level(self):
        (self.root / 'lakefile.toml').write_text('name = "seam"\n[[lean_lib]]\nversion = "9"\n')
        with self.assertRaisesRegex(ValueError, 'no top-level version'):
            seam_lean_version(self.root)


if __name__ == '__main__':
    unittest.main()
