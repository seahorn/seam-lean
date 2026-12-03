# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Lean constructors in the source the importers emit.

The importers (`validation/import_export.py`, `validation/import_erased.py`)
emit one definition per term node, `def tK : <Syntax> n <sort> := <body>`,
whose body names its children by definition name. These helpers read the
constructors off those bodies, resolving dot notation: a `(.c ...)` is a
constructor of the definition's syntax, except directly under `(.core ` where
it is an `Expr` constructor; `Entries.`, `Indices.` and `MapEntries.` are
spelled out.

`observation_constructors` gives, for each compared root (a `result i` line),
the constructors of the whole term under it, and separately the constructors
met only in side conditions and probes. `conformance/pointer/run.py` records
it in each run report; `conformance/coverage.py` uses it and checks its
operator tables with `body_constructors`.
"""
import re

DEF = re.compile(r'^def (t\d+) : \w+ \d+ \S+(?: \d+\))? := (.*)$', re.M)
REF = re.compile(r'\bt\d+\b')
RESULT = re.compile(r'^#eval IO\.println \("result (\d+) " \+\+ toString \(+(t\d+)\.', re.M)


def body_constructors(body, syntax):
    """Constructors written in one definition body (children excluded)."""
    out = set()
    body = re.sub(r'\(\.var (\(\.bv \d+\)|\.\w+) ', '(.var _ ', body)  # sort argument
    for m in re.finditer(r'\b(Entries|Indices|MapEntries)\.(cons|nil)\b', body):
        out.add(('SeaM.MapEntries' if m[1] == 'MapEntries' else f'SeaM.Pointer.{m[1]}') + '.' + m[2])
    for m in re.finditer(r' \.(plain|nusw|nuw)\b', body):  # index flags, not parenthesized
        out.add(f'SeaM.Pointer.IndexFlag.{m[1]}')
    for m in re.finditer(r'\(\.(\w+)', body):
        inner = body[:m.start()].endswith('(.core ')
        out.add(f'SeaM.Expr.{m[1]}' if inner else f'{syntax}.{m[1]}')
    return out


def definitions(text):
    defs = dict(DEF.findall(text))
    if not defs:
        raise ValueError('importer emitted no term definition')
    return defs


def last_definition(text):
    return DEF.findall(text)[-1][1] if DEF.search(text) else None


def term_constructors(defs, name, syntax):
    """Constructors of the term rooted at definition `name`."""
    out, seen, todo = set(), set(), [name]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        if n not in defs:
            raise ValueError(f'reference to undefined term {n}')
        seen.add(n)
        out |= body_constructors(defs[n], syntax)
        todo.extend(r for r in REF.findall(defs[n]) if r != n)
    return out


def observation_constructors(text, syntax, locations):
    """`{'roots': {location: [constructors]}, 'other': [constructors]}`.

    `locations[i]` is the location of root `i`. Roots are the `result i`
    lines; `other` collects the terms of the side-condition and probe lines.
    A constructor that occurs in both is listed in both.
    """
    defs = definitions(text)
    roots = {}
    for i, name in RESULT.findall(text):
        loc = locations[int(i)]
        if loc in roots:
            raise ValueError(f'duplicate result line for root {i}')
        roots[loc] = sorted(term_constructors(defs, name, syntax))
    other = set()
    for line in text.splitlines():
        if line.startswith('#eval') and not RESULT.match(line) \
                and not re.match(r'#eval IO\.println \("(model_erased|compiled) ', line):
            for name in REF.findall(line):
                other |= term_constructors(defs, name, syntax)
    return {'roots': roots, 'other': sorted(other)}
