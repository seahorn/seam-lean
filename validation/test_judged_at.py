#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Judged revisions (closure/judged.py): every theorem-map row names the sea-mlir
commit its parity mark was judged at, and a re-pin lists the rows judged at an
older commit whose cited C++ changed since."""
import json, subprocess, sys, tempfile, unittest
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'closure'))
import judged


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), '-c', 'user.name=t', '-c', 'user.email=t@t',
                                    '-c', 'commit.gpgsign=false', *args], text=True).strip()


class Field(unittest.TestCase):
    def test_map_rows_carry_judged_at(self):
        mapping = json.loads((HERE / 'closure/theorem-map.json').read_text())
        self.assertEqual(judged.check_field(mapping), [])

    def test_missing_and_malformed(self):
        errs = judged.check_field({'a.x': {'parity': {}}, 'b.x': {'judged_at': 'v0.6.1'},
                                   'c.x': {'judged_at': 'cfe9cc3'}})
        self.assertEqual(len(errs), 2)
        self.assertIn('without judged_at: a.x', errs[0])
        self.assertIn('bad judged_at', errs[1])


class Cited(unittest.TestCase):
    SOURCES = ['include/sea/Expr/SeaMRules.hh', 'include/sea/Expr/BvRules.hh', 'lib/VC/OpSem.cpp']

    def test_basename_path_and_unknown(self):
        paths, unknown = judged.cited(
            ['SeaMRules.hh:1341 and lib/VC/OpSem.cpp; DiffDeciderTest.cpp:12; Exact.lean:74'], self.SOURCES)
        self.assertEqual(paths, {'include/sea/Expr/SeaMRules.hh', 'lib/VC/OpSem.cpp'})
        self.assertEqual(unknown, {'DiffDeciderTest.cpp'})


class Recheck(unittest.TestCase):
    def test_rows_to_recheck(self):
        with tempfile.TemporaryDirectory() as d:
            repo = Path(d)
            git(repo, 'init', '-q')
            (repo / 'inc').mkdir()
            for n in ('a.hh', 'b.hh'):
                (repo / 'inc' / n).write_text('x\n')
            git(repo, 'add', '.'); git(repo, 'commit', '-qm', 'one')
            old = git(repo, 'rev-parse', '--short=7', 'HEAD')
            (repo / 'inc/b.hh').write_text('y\n')
            git(repo, 'commit', '-qam', 'two')
            new = git(repo, 'rev-parse', '--short=7', 'HEAD')
            (repo / 'test').mkdir()
            (repo / 'test/T.cpp').write_text('t\n')
            git(repo, 'add', '.'); git(repo, 'commit', '-qm', 'three')
            new = git(repo, 'rev-parse', '--short=7', 'HEAD')
            git(repo, 'checkout', '-qb', 'side', old)
            (repo / 'inc/a.hh').write_text('z\n')
            git(repo, 'commit', '-qam', 'side')
            side = git(repo, 'rev-parse', '--short=7', 'HEAD')
            git(repo, 'checkout', '-q', '-')
            mapping = {
                'r.same': {'parity': {'equal': 'a.hh:1'}, 'judged_at': old},   # cited file unchanged
                'r.changed': {'parity': {'gap': 'b.hh:1'}, 'judged_at': old},  # cited file changed
                'r.site': {'parity': {'equal': 'no citation'}, 'judged_at': old},  # label occurs in b.hh
                'r.gone': {'obligation': 'c.hh:3', 'parity': {'equal': 'x'}, 'judged_at': old},
                'r.pinned': {'parity': {'equal': 'b.hh:1'}, 'judged_at': new},  # judged at the pin
                'r.bad': {'parity': {'equal': 'x'}, 'judged_at': 'deadbee'},
                'r.side': {'parity': {'equal': 'a.hh:1'}, 'judged_at': side},  # not an ancestor of the pin
                'r.test': {'parity': {'equal': 'T.cpp:1'}, 'judged_at': old},  # a cited test file, added since
            }
            g = judged.Git(repo)
            errs, before, again = judged.recheck(g, new, mapping, {'r.site': ['b.hh:2']}, g.files(new))
            self.assertEqual(errs, ['judged_at deadbee is not a commit of the checkout: r.bad',
                                    f'judged_at {side} is not an ancestor of the pin {new}: r.side'])
            self.assertEqual([l for l, _ in before], ['r.changed', 'r.gone', 'r.same', 'r.site', 'r.test'])
            self.assertEqual(again, [('r.changed', old, ['inc/b.hh'], []),
                                     ('r.gone', old, [], ['c.hh']),
                                     ('r.site', old, ['inc/b.hh'], []),
                                     ('r.test', old, ['test/T.cpp'], [])])


if __name__ == '__main__':
    unittest.main()
