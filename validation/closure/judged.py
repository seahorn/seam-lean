# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Judged revisions of the parity marks (theorem-map.json `judged_at`).

Every mapped entry carries `judged_at`: the sea-mlir revision (an abbreviated
or full commit hash) at which its parity mark was judged. A re-pin then knows
which rows were judged against older C++: `judged_before` lists the rows whose
`judged_at` is not the pin, and `to_recheck` those of them for which
`git diff <judged_at> <pin>` touches a C++ source the row cites. A row cites
the sources its text names (`SeaMRules.hh:1341`, `include/sea/Expr/X.hh`,
anywhere in the entry) and the files the label occurs in.

`recheck` resolves the cited names against every file of the checkout at the
pin (a test source cited by a row counts too).

`check_field` and `recheck`'s errors are the fail-closed part (a missing or
malformed field, a revision the checkout does not have, or one that is not an
ancestor of the pin); the recheck list is a report.
"""
import re
import subprocess

REV = re.compile(r'^[0-9a-f]{7,40}$')
CITE = re.compile(r'(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]*[A-Za-z0-9_]\.(?:hh|h|cpp|td|def))\b')


def check_field(mapping):
    """Errors for entries without a well-formed `judged_at`."""
    errs = []
    for label, e in mapping.items():
        if not isinstance(e, dict):
            continue
        j = e.get('judged_at')
        if j is None:
            errs.append(f'Mapping entry without judged_at: {label}')
        elif not (isinstance(j, str) and REV.match(j)):
            errs.append(f'Mapping entry with a bad judged_at (a sea-mlir commit hash): {label}')
    return errs


def strings_of(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, dict):
        for k, v in x.items():
            if k != 'judged_at':
                yield from strings_of(v)
    elif isinstance(x, list):
        for v in x:
            yield from strings_of(v)


def cited(texts, sources):
    """(paths among `sources` the texts cite, cited names matching no source)."""
    paths, unknown = set(), set()
    for t in texts:
        for m in CITE.finditer(t):
            c = m.group(1)
            hit = {s for s in sources if s == c or s.endswith('/' + c)}
            if hit:
                paths |= hit
            else:
                unknown.add(c)
    return paths, unknown


class Git:
    def __init__(self, production):
        self.production = str(production)
        self._diff = {}

    def run(self, *args):
        return subprocess.run(['git', '-C', self.production, *args], text=True,
                              capture_output=True)

    def resolve(self, rev):
        r = self.run('rev-parse', '--verify', '--quiet', rev + '^{commit}')
        return r.stdout.strip() if r.returncode == 0 else None

    def is_ancestor(self, old, new):
        r = self.run('merge-base', '--is-ancestor', old, new)
        if r.returncode not in (0, 1):
            raise RuntimeError(f'git merge-base {old} {new}: {r.stderr.strip()}')
        return r.returncode == 0

    def files(self, rev):
        r = self.run('ls-tree', '-r', '--name-only', rev)
        if r.returncode != 0:
            raise RuntimeError(f'git ls-tree {rev}: {r.stderr.strip()}')
        return r.stdout.split()

    def changed(self, old, new):
        if (old, new) not in self._diff:
            r = self.run('diff', '--name-only', '--no-renames', old, new)
            if r.returncode != 0:
                raise RuntimeError(f'git diff {old} {new}: {r.stderr.strip()}')
            self._diff[old, new] = set(r.stdout.split())
        return self._diff[old, new]


def recheck(git, pin, mapping, label_sites, sources):
    """Rows judged before the pin, and those whose cited C++ changed since.

    Returns (errors, before, to_recheck): `before` is [(label, judged_at)],
    `to_recheck` is [(label, judged_at, sorted changed paths, sorted unknown
    cited names)]. `sources` are the files of the checkout at the pin. An
    unknown cited name (no such file at the pin) flags the row: the file it
    named is gone or renamed. A `judged_at` the checkout cannot resolve, or one
    that is not an ancestor of the pin, is an error."""
    errs, before, again = [], [], []
    pin_full = git.resolve(pin)
    if pin_full is None:
        return [f'pin {pin} is not a commit of the checkout'], before, again
    for label in sorted(mapping):
        j = mapping[label].get('judged_at')
        if not isinstance(j, str) or not REV.match(j):
            continue  # check_field reports it
        full = git.resolve(j)
        if full is None:
            errs.append(f'judged_at {j} is not a commit of the checkout: {label}')
            continue
        if full == pin_full:
            continue
        if not git.is_ancestor(full, pin_full):
            errs.append(f'judged_at {j} is not an ancestor of the pin {pin}: {label}')
            continue
        before.append((label, j))
        texts = list(strings_of(mapping[label])) + list(label_sites.get(label, []))
        paths, unknown = cited(texts, sources)
        touched = sorted(paths & git.changed(full, pin_full))
        if touched or unknown:
            again.append((label, j, touched, sorted(unknown)))
    return errs, before, again
