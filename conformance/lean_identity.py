# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The identity of the Lean development that recorded evidence, by content.

Evidence names the Lean sources it ran with by `lean_sources_sha256`, a hash of
their content, not by a seam-lean commit id: a commit id does not survive a
history rewrite (the public history starts from one squashed commit), while
the content hash does, and anyone can recompute it from a checkout.

The Lean inputs are every file under SeaM/ and SeaMTest/, the *.lean files at
the repository root, lakefile.toml, lean-toolchain and lake-manifest.json.
Each gives a line `<sha256 of the file>  <path relative to the root>` (the
format of sha256sum, `/` as separator); the lines are sorted by path (as
bytes, UTF-8), each ends with a newline, and `lean_sources_sha256` is the
SHA-256 of their concatenation. In a shell, from the repository root:

    { find SeaM SeaMTest -type f; ls *.lean lakefile.toml lean-toolchain \\
      lake-manifest.json; } | LC_ALL=C sort | xargs sha256sum | sha256sum

`seam_lean_version` is the package version in lakefile.toml.
"""
import hashlib
import re
from pathlib import Path

TREES = ('SeaM', 'SeaMTest')
FILES = ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json')


def lean_inputs(root):
    """The Lean input files of the checkout at `root`, as sorted relative POSIX paths."""
    root = Path(root)
    paths = [p for t in TREES for p in (root / t).rglob('*') if p.is_file()]
    paths += [p for p in root.glob('*.lean') if p.is_file()]
    for name in FILES:
        if not (root / name).is_file():
            raise FileNotFoundError(f'Lean input {name} missing in {root}')
        paths.append(root / name)
    if not any(p.parts[len(root.parts)] in TREES for p in paths):
        raise FileNotFoundError(f'no Lean sources under {root}/SeaM or {root}/SeaMTest')
    return sorted({p.relative_to(root).as_posix() for p in paths}, key=lambda s: s.encode())


def lean_sources_sha256(root):
    """SHA-256 over the sorted `<file sha256>  <path>` lines of the Lean inputs."""
    root = Path(root)
    lines = ''.join(f'{hashlib.sha256((root / p).read_bytes()).hexdigest()}  {p}\n'
                    for p in lean_inputs(root))
    return hashlib.sha256(lines.encode()).hexdigest()


def seam_lean_version(root):
    """The `version` of the package in lakefile.toml (a top-level key)."""
    for line in (Path(root) / 'lakefile.toml').read_text().splitlines():
        if line.startswith('['):
            break
        m = re.fullmatch(r'version\s*=\s*"([^"]+)"\s*', line)
        if m:
            return m[1]
    raise ValueError('lakefile.toml has no top-level version')


def lean_identity(root):
    """The evidence fields that name the Lean development at `root`."""
    return {'lean_sources_sha256': lean_sources_sha256(root),
            'seam_lean_version': seam_lean_version(root)}
