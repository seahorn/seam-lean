# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""portable(): evidence never records an absolute path, and reads the same from a worktree."""
import tempfile
import unittest
from pathlib import Path

from portable import portable


class PortableTest(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.top = Path(t.name).resolve()
        self.main = self.top / 'seam-lean'                  # main checkout
        self.wt = self.top / 'worktrees' / 'feature'        # worktree of it
        self.sea = self.top / 'sea-mlir-solvers-v0.5'       # sibling checkout
        for d in (self.main, self.wt, self.sea / 'lib'):
            d.mkdir(parents=True)
        (self.sea / 'lib' / 'libz3.so').touch()
        (self.wt / 'build').mkdir()
        self.roots_main = [self.main.parent]
        self.roots_wt = [self.main.parent]

    def test_under_repo(self):
        self.assertEqual(portable(self.wt / 'build', self.wt, self.roots_wt), 'build')
        self.assertEqual(portable(self.main / 'a/b', self.main, self.roots_main), 'a/b')

    def test_sibling_from_main(self):
        self.assertEqual(portable(self.sea / 'lib/libz3.so', self.main, self.roots_main),
                         'sea-mlir-solvers-v0.5/lib/libz3.so')

    def test_sibling_from_worktree_same_string(self):
        f = self.sea / 'lib/libz3.so'
        self.assertEqual(portable(f, self.wt, self.roots_wt), portable(f, self.main, self.roots_main))

    def test_no_common_root_not_absolute(self):
        with tempfile.TemporaryDirectory() as other:
            r = portable(Path(other) / 'bin/z3', self.wt, self.roots_wt)
        self.assertFalse(r.startswith('/'))
        self.assertEqual(r, 'external/z3')

    def test_other_dir_beside_worktree_same_string(self):
        other = self.wt.parent / 'other' / 'build'
        other.mkdir(parents=True)
        self.assertEqual(portable(other, self.wt, [self.main.parent]), 'worktrees/other/build')
        self.assertEqual(portable(other, self.main, [self.main.parent]), 'worktrees/other/build')

    def _git_worktree(self, main, wt):
        import subprocess
        subprocess.run(['git', 'init', '-q', str(main)], check=True)
        subprocess.run(['git', '-C', str(main), '-c', 'user.name=t', '-c', 'user.email=t@t',
                        'commit', '-q', '--allow-empty', '-m', 'x'], check=True)
        subprocess.run(['git', '-C', str(main), 'worktree', 'add', '-q', str(wt), '-b', 'w'],
                       check=True)

    def test_checkout_named_after_main_not_worktree(self):
        """A build directory in a worktree of another repository never records the worktree's
        directory names: it reads as the main checkout's name and the path inside the checkout."""
        sea = self.top / 'sea-mlir'
        wt = self.top / 'worktrees' / 'sea-mlir-v1'
        self._git_worktree(sea, wt)
        (wt / 'build-release').mkdir()
        for lean in (self.main, self.wt):
            self.assertEqual(portable(wt / 'build-release', lean, [self.main.parent]),
                             'sea-mlir/build-release')
            self.assertEqual(portable(sea / 'build', lean, [self.main.parent]), 'sea-mlir/build')
            # A path that does not exist yet is spelled from its nearest existing directory.
            self.assertEqual(portable(wt / 'build-release/bin/x', lean, [self.main.parent]),
                             'sea-mlir/build-release/bin/x')

    def test_plain_dir_beside_a_worktree_is_external(self):
        """A non-git directory next to a worktree would name the directory holding the worktrees."""
        self._git_worktree(self.top / 'other-repo', self.top / 'worktrees' / 'w1')
        loose = self.top / 'worktrees' / 'loose' / 'build'
        loose.mkdir(parents=True)
        self.assertEqual(portable(loose, self.main, [self.main.parent]), 'external/build')

    def test_fallback_names_stay_distinct_through_symlinks(self):
        with tempfile.TemporaryDirectory() as other:
            o = Path(other)
            (o / 'clang').touch()
            (o / 'clang-23').symlink_to('clang')
            (o / 'clang++-23').symlink_to('clang')
            self.assertEqual(portable(o / 'clang-23', self.wt, self.roots_wt), 'external/clang-23')
            self.assertEqual(portable(o / 'clang++-23', self.wt, self.roots_wt), 'external/clang++-23')

    def test_root_not_empty_name(self):
        r = portable('/', self.wt, self.roots_wt)
        self.assertFalse(r.startswith('/'))
        self.assertNotEqual(r, 'external/')

    def test_real_worktree_discovers_main_parent(self):
        import subprocess
        subprocess.run(['git', 'init', '-q', str(self.main)], check=True)
        subprocess.run(['git', '-C', str(self.main), '-c', 'user.name=t', '-c', 'user.email=t@t',
                        'commit', '-q', '--allow-empty', '-m', 'x'], check=True)
        wt = self.top / 'worktrees' / 'real'
        subprocess.run(['git', '-C', str(self.main), 'worktree', 'add', '-q', str(wt), '-b', 'w'],
                       check=True)
        f = self.sea / 'lib/libz3.so'
        self.assertEqual(portable(f, wt), 'sea-mlir-solvers-v0.5/lib/libz3.so')
        (self.top / 'x').mkdir()
        self.assertEqual(portable(self.top / 'x', wt), 'x')
        self.assertEqual(portable(f, self.main), 'sea-mlir-solvers-v0.5/lib/libz3.so')


if __name__ == '__main__':
    unittest.main()
