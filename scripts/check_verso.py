#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Check rendered declaration coverage and reject a wrong displayed signature."""
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
import tempfile

from build_logical_audit import declarations

root = Path(__file__).resolve().parents[1]
doc = root / 'docs/verso'
site = doc / '_out/html-single'
source = (site / 'index.html').read_text()


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag == 'a' and 'href' in attrs:
            self.links.append(attrs['href'])


links = Links()
links.feed(source)
for href in links.links:
    if href.startswith('#') and href[1:] and href[1:] not in links.ids:
        raise SystemExit(f'Missing local fragment: {href}')

source_links = [href for href in links.links if href.startswith('source/')]
if not source_links:
    raise SystemExit('Missing definition source links')
for href in source_links:
    file, fragment = href.split('#', 1)
    target = Links()
    target.feed((site / file).read_text())
    if fragment not in target.ids:
        raise SystemExit(f'Missing source fragment: {href}')

counts = {}
for file, name in [('Core/Syntax.lean', 'Expr'), ('Core/Rewrite.lean', 'RuleStep'),
                   ('MemOps/Wide.lean', 'RangeRule'), ('StoreMap/Rewrite.lean', 'SMapRule')]:
    code = next(d[2] for d in declarations(file) if d[1] == name)
    constructors = re.findall(r'^  \| (\w+)', code, re.M)
    for ctor in constructors:
        marker = f'data-binding="const-SeaM.{name}.{ctor}"'
        if marker not in source:
            raise SystemExit(f'Missing rendered constructor: {name}.{ctor}')
    counts[name] = len(constructors)
if counts != {'Expr': 48, 'RuleStep': 21, 'RangeRule': 9, 'SMapRule': 11}:
    raise SystemExit(f'Review constructor inventory change: {counts}')

pointer_counts = {}
for file, name, expected in [
    ('Pointer/Basic.lean','PTy',4), ('Pointer/Syntax.lean','Term',61),
    ('Pointer/Syntax.lean','Indices',2), ('Pointer/Syntax.lean','Entries',2),
    ('Pointer/Keyed/Syntax.lean','KeyedExpr',5),
    ('Pointer/Keyed/Syntax.lean','KeyedReadTarget',3),
    ('Pointer/Companion/Load.lean','CompanionExpr',24),
    ('Pointer/Companion/Load.lean','CompanionTarget',14)]:
    code = next(d[2] for d in declarations(file) if d[1] == name)
    constructors = re.findall(r'^  \| (\w+)', code, re.M)
    if len(constructors) != expected:
        raise SystemExit(f'Review pointer constructor inventory: {name}')
    for ctor in constructors:
        if f'data-binding="const-SeaM.Pointer.{name}.{ctor}"' not in source:
            raise SystemExit(f'Missing rendered pointer constructor: {name}.{ctor}')
    pointer_counts[name] = len(constructors)
for name in ['Term.compile_correct','Term.rewrite_compiled','KeyedExpr.compileRead_correct','CompanionExpr.compile_correct']:
    if f'data-binding="const-SeaM.Pointer.{name}"' not in source:
        raise SystemExit(f'Missing pointer compilation theorem: {name}')

bad = '''import VersoManual
import SeaM.Core.Rewrite
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaM
#doc (Manual) "Intentional mismatch" =>
```signature
SeaM.compiled_rewrite_sound {n : Nat} {s : Ty}
    {P : Condition n} {t u : Expr n s}
    (d : Derivation n P t u) (ρ : Env n) (hP : P ρ) :
    (compile t).eval ρ ≠ (compile u).eval ρ
```
'''
with tempfile.TemporaryDirectory(prefix='seam-verso-check-') as directory:
    path = Path(directory) / 'Mismatch.lean'
    path.write_text(bad)
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=doc,
                            capture_output=True, text=True)
    if result.returncode == 0 or 'error: Expected' not in result.stdout:
        raise SystemExit(f'Signature rejection failed unexpectedly:\n{result.stdout}\n{result.stderr}')
print(f'Rendered constructors: {counts}; pointer constructors: {pointer_counts}; fragment links valid; wrong signature rejected')
