#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Build the audit manual using the already installed sibling Verso checkout."""
import html
import json
import re
import shutil
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
verso = root.parent / 'verso'
expected = '304b8561790c50222551c937ce02928df0d5b445'


def capture(*args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


if not (verso / 'lake-manifest.json').exists():
    raise SystemExit('Missing built sibling Verso checkout; see docs/verso/README.md')
if capture('git', 'rev-parse', 'HEAD', cwd=verso) != expected:
    raise SystemExit('Verso revision differs from the reviewed documentation setup')
if (verso / 'lean-toolchain').read_text() != (root / 'lean-toolchain').read_text():
    raise SystemExit('Verso and SeaM toolchains differ')
manifest = json.loads((verso / 'lake-manifest.json').read_text())
for dep in manifest['packages']:
    path = verso / manifest['packagesDir'] / dep['name']
    if not path.exists() or capture('git', 'rev-parse', 'HEAD', cwd=path) != dep['rev']:
        raise SystemExit(f'Missing or mismatched Verso dependency: {dep["name"]}')
subprocess.run([sys.executable, 'scripts/build_verso_sources.py', '--check'], cwd=root, check=True)
doc = root / 'docs/verso'
subprocess.run(['lake', 'build', 'audit'], cwd=doc, check=True)
# Remove prior search shards before rendering a fresh site.
if (doc / '_out').exists():
    shutil.rmtree(doc / '_out')
subprocess.run(['lake', 'exe', 'audit', '--output', '_out'], cwd=doc, check=True)
print(f'Manual: {doc}/_out/html-single/index.html')

# Keep source links usable over SSH forwarding, without GitHub access.
source_root = doc / '_out/html-single/source'
# Bundle only modules imported by the manual, excluding parked development.
modules = set()
pending = ['SeaM', 'SeaMTest.Pointer.ConcatWitness']
while pending:
    module = pending.pop()
    if module in modules:
        continue
    modules.add(module)
    source = root / (module.replace('.', '/') + '.lean')
    for imports in re.findall(r'^import (.+)$', source.read_text(), re.M):
        pending.extend(name for name in imports.split()
                       if name == 'SeaM' or name.startswith(('SeaM.', 'SeaMTest.')))
if source_root.exists():
    shutil.rmtree(source_root)
for source in sorted(root / (module.replace('.', '/') + '.lean') for module in modules):
    destination = source_root / source.relative_to(root).with_suffix('.lean.html')
    destination.parent.mkdir(parents=True, exist_ok=True)
    lines = source.read_text().splitlines()
    content = '\n'.join(f'<span id="L{i}"><a href="#L{i}">{i:4}</a>  {html.escape(line)}</span>'
                        for i, line in enumerate(lines, 1))
    destination.write_text('<!doctype html><meta charset="utf-8"><title>'
        + html.escape(str(source.relative_to(root))) + '</title><style>'
        + 'span:target {background: #fff1a8} a {color: #777} pre {line-height: 1.5}'
        + '</style><pre>' + content + '</pre>')
