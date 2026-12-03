# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Machine-independent spelling of local paths for recorded evidence."""
import subprocess
from pathlib import Path

EXTERNAL = 'external'


def _git(path, *args):
    """Output of `git -C path args`, or None outside a checkout."""
    try:
        return subprocess.check_output(['git', '-C', str(path), *args],
                                       text=True, stderr=subprocess.DEVNULL).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def _main_checkout(path):
    """The main checkout of the repository that holds `path` (a worktree's main checkout), else None."""
    out = _git(path, 'rev-parse', '--path-format=absolute', '--git-common-dir')
    if out is None:
        return None
    common = Path(out).resolve()
    return common.parent if common.name == '.git' else None


def _roots(lean):
    lean = Path(lean).resolve()
    main = _main_checkout(lean)
    return [main.parent if main is not None else lean.parent]


def _existing(q):
    """`q` or its nearest existing ancestor."""
    while not q.exists() and q != q.parent:
        q = q.parent
    return q


def _in_checkout(q):
    """`<checkout>/<path>` for `q` inside a git checkout, named after the repository's main
    checkout, so a worktree reads like its main checkout; else None."""
    base = _existing(q)
    top = _git(base if base.is_dir() else base.parent, 'rev-parse', '--show-toplevel')
    if top is None:
        return None
    top = Path(top).resolve()
    main = _main_checkout(top)
    rel = q.relative_to(top)
    name = (main or top).name
    return str(Path(name) / rel)


def _holds_worktrees(d):
    """`d` holds a git worktree: a child whose `.git` is a file."""
    try:
        return any((c / '.git').is_file() for c in d.iterdir() if c.is_dir())
    except OSError:
        return False


def portable(p, lean, roots=None):
    """Spell `p` without any absolute path or local worktree directory name; the result is the same
    from the main checkout and a worktree.

    Rule, first match wins:
    1. `p` is under the repository root `lean`: the path relative to it.
    2. `p` is in another git checkout: `<name>/<path in the checkout>`, where `<name>` is the
       directory name of that repository's main checkout. A build directory in a worktree of
       sea-mlir reads `sea-mlir/build`, whatever the worktree is called.
    3. `p` is under the directory holding the checkouts (the parent of the main checkout when
       `lean` is a git worktree, else `lean`'s parent) and no directory on the way holds git
       worktrees: the path relative to it, so a sibling install reads `solvers/bin/z3`.
    4. Otherwise `external/<name>`, the name of `p` as given (symlinks not followed, so
       `clang++-23` and `clang-23` stay distinct); `external/.` when `p` has no name.

    `roots` overrides the checkout roots (for tests).
    """
    lean = Path(lean).resolve()
    q = Path(p).resolve()
    try:
        rel = q.relative_to(lean)
        return str(rel) if rel.parts else '.'
    except ValueError:
        pass
    checkout = _in_checkout(q)
    if checkout is not None:
        return checkout
    for root in (_roots(lean) if roots is None else [Path(r).resolve() for r in roots]):
        try:
            rel = q.relative_to(root)
        except ValueError:
            continue
        if any(_holds_worktrees(root.joinpath(*rel.parts[:i])) for i in range(1, len(rel.parts))):
            continue
        return str(rel) if rel.parts else '.'
    return f'{EXTERNAL}/{Path(p).name or q.name or "."}'
