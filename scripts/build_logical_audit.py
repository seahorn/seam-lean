#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Generate a dependency-free audit presentation from selected Lean source.

This deliberately extracts the project's column-zero declaration style; it is
not a Lean parser. Full source links remain authoritative. No proof is executed.
"""
import argparse
import hashlib
import html
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(r'^(?:@\[[^\n]*\]\s*)?(abbrev|def|inductive|structure|theorem)\s+([^\s:{(]+)', re.M)
BOUNDARY = re.compile(r'^(?:(?:@\[[^\n]*\]\s*)?(?:abbrev|def|inductive|structure|theorem)\s|namespace\b|end\b|mutual\b)', re.M)


def mask_comments(source):
    """Blank Lean comments, preserving offsets and newlines (including nesting)."""
    chars = list(source)
    i, depth = 0, 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            chars[i:i+2] = '  '
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            chars[i:i+2] = '  '
            i += 2
        elif depth:
            if chars[i] != '\n':
                chars[i] = ' '
            i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            end = len(source) if end < 0 else end
            chars[i:end] = ' ' * (end-i)
            i = end
        elif source[i] == '"':
            # Skip string literals so comment-like text in strings stays intact.
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == '\\' else 1
            i += 1
        else:
            i += 1
    if depth:
        raise ValueError('Unterminated block comment')
    return ''.join(chars)


def declarations(filename):
    source = (ROOT / 'SeaM' / filename).read_text()
    masked = mask_comments(source)
    result = []
    for match in DECL.finditer(masked):
        end = BOUNDARY.search(masked, match.end())
        stop = end.start() if end else len(source)
        # Keep internal constructor docstrings; remove trailing prose belonging
        # to the following declaration rather than truncating at any docstring.
        stop = match.start() + len(masked[match.start():stop].rstrip())
        code = source[match.start():stop]
        result.append((match[1], match[2], code, source.count('\n', 0, match.start()) + 1))
    return result


SECTIONS = [
    ('syntax', '2 · Syntax', 'Read MapExpr as the complete modeled source language, RangeExpr as its byte/range intermediate language, and Expr as a reusable embedded core fragment. Target is the byte-array target. These are not successive source-language extensions.', [
        ('Core/Syntax.lean', ['Ty', 'Ty.Value', 'Env']),
        ('StoreMap/Recursive.lean', ['MapExpr', 'MapEntries']),
        ('MemOps/Syntax.lean', ['RangeExpr']),
        ('Core/Syntax.lean', ['Expr', 'Target']),
    ]),
    ('rules', '3 · Primitive rules', 'Every constructor of each modeled rule judgment is shown. Premises and endpoints are exact source; this is not a production-coverage claim.', [
        ('Core/Rewrite.lean', ['RuleStep']), ('MemOps/Wide.lean', ['RangeRule']),
        ('StoreMap/Rewrite.lean', ['SMapRule']),
    ]),
    ('derived', '3a · Derived rules and pass identities', 'Selected logical endpoints, without the supporting proof-lemma inventory. Statements are visible; proof scripts are expandable.', [
        ('Core/AnnotatedRules.lean', ['Derivation.annotatedHit', 'Derivation.annotatedSub',
            'Derivation.annotatedCongruent', 'Derivation.annotatedSkip',
            'Derivation.annotatedReadIte', 'Derivation.annotatedSplitRead',
            'Derivation.annotatedExpandWrite', 'Derivation.fixedByteIn', 'Derivation.productionByteIn']),
        ('Core/Rewrite.lean', ['Derivation.skipPlacedObjects']),
        ('MemOps/Wide.lean', ['wide_ite', 'copy_numeral', 'mixed_derivation', 'object_mixed_derivation']),
        ('StoreMap/Rewrite.lean', ['SMapDerivation.wow_objects', 'SMapDerivation.wosmap_objects']),
        ('StoreMap/RecursivePasses.lean', ['smap_expand_survivors_first', 'MapExpr.mapsOnly_expand']),
    ]),
    ('theorems', '4 · Composition theorem', 'The small core theorem first; then its dependencies, allowed derivations and the recursive-language extension.', [
        ('Core/Rewrite.lean', ['compiled_rewrite_sound', 'rule_sound', 'derivation_sound', 'Derivation', 'Frame']),
        ('Core/Syntax.lean', ['compile_correct']),
        ('MemOps/Wide.lean', ['RangeDerivation', 'RangeDerivation.compiled']),
        ('StoreMap/Rewrite.lean', ['SMapDerivation', 'SMapDerivation.compiled']),
        ('StoreMap/Recursive.lean', ['MapExpr.expand_correct', 'MapExpr.compileObservation_correct', 'MapExpr.rewrite_compiled']),
    ]),
    ('semantics', 'Reference · Semantic definitions and rule helpers', 'Look up helpers as needed. This shelf is not part of the first-pass reading list; declarations already shown above are omitted.', [
        ('Core/Memory.lean', '*definitions'), ('Core/Syntax.lean', '*definitions'),
        ('MemOps/Basic.lean', '*definitions'), ('MemOps/Syntax.lean', '*definitions'),
        ('Core/WideOps.lean', '*definitions'), ('MemOps/Bounds.lean', '*definitions'),
        ('MemOps/Rewrite.lean', '*definitions'),
        ('Core/Objects.lean', '*definitions'), ('Core/Rewrite.lean', '*definitions'),
        ('MemOps/Wide.lean', '*definitions'), ('StoreMap/Basic.lean', '*definitions'),
        ('StoreMap/Rewrite.lean', '*definitions'), ('StoreMap/Commute.lean', '*definitions'),
        ('StoreMap/Recursive.lean', '*definitions'), ('StoreMap/RecursivePasses.lean', '*definitions'),
    ]),
    ('initialwords', 'Supplement · InitialWords logical contracts', 'Encoding/UNSAT and replay are distinct directions. This shelf excludes cache, emission and allocation proofs.', [
        ('InitialWords/Basic.lean', '*all'),
    ]),
]


def build():
    esc = html.escape
    files = sorted({f for _, _, _, specs in SECTIONS for f, _ in specs})
    parsed = {f: declarations(f) for f in files}
    cards = []
    counts = {}
    shown = set()
    for sid, title, intro, specs in SECTIONS:
        cards.append(f'<section id="{sid}"><h2>{esc(title)}</h2><p>{esc(intro)}</p>')
        for filename, selection in specs:
            entries = parsed[filename]
            if isinstance(selection, list):
                chosen = []
                for name in selection:
                    matches = [d for d in entries if d[1] == name]
                    if len(matches) != 1:
                        raise ValueError(f'{filename}: expected one declaration {name}, found {len(matches)}')
                    chosen.extend(matches)
            else:
                chosen = [d for d in entries if selection == '*all' or
                          (selection == '*theorem' and d[0] == 'theorem') or
                          (selection == '*definitions' and d[0] in ('def', 'abbrev', 'structure', 'inductive'))]
            for kind, name, code, line in chosen:
                identity = (filename, line)
                if sid == 'semantics' and identity in shown:
                    continue
                shown.add(identity)
                link = f'../SeaM/{filename}'
                heading = f'{filename}:{line} · {name}'
                if sid == 'rules':
                    constructors = list(re.finditer(r'^  \| (\w+)', code, re.M))
                    counts[name] = len(constructors)
                    cards.append(f'<p><b>{esc(name)}: {len(constructors)} constructors.</b></p>')
                    cards.append(f'<pre>{esc(code[:constructors[0].start()].rstrip())}</pre>')
                    masked = mask_comments(code)
                    starts = [constructors[0].start()]
                    for previous, current in zip(constructors, constructors[1:]):
                        starts.append(previous.start() + len(masked[previous.start():current.start()].rstrip()))
                    for i, constructor in enumerate(constructors):
                        stop = starts[i+1] if i+1 < len(constructors) else len(code)
                        fragment = code[starts[i]:stop].strip('\n')
                        note = ''
                        if name == 'RuleStep' and constructor[1] == 'byteIn':
                            note = '<p>Strict-width form; superseded in production by the full-circle-aware shape. See byteInFixed and Derivation.productionByteIn.</p>'
                        elif name == 'RuleStep' and constructor[1] == 'hit':
                            note = '<p>Syntactically identical addresses: a special case of hitEqual, which assumes equality of evaluated addresses.</p>'
                        cards.append(f'<article><h3>{esc(name)}.{esc(constructor[1])}</h3>{note}<a href="{link}">{esc(heading)}</a><pre>{esc(fragment)}</pre></article>')
                else:
                    statement = code.split(':=', 1)[0].rstrip() if kind == 'theorem' else code
                    proof = f'<details><summary>Full declaration and proof</summary><pre>{esc(code)}</pre></details>' if kind == 'theorem' else ''
                    cards.append(f'<article><h3>{esc(name)}</h3><a href="{link}">{esc(heading)}</a><pre>{esc(statement)}</pre>{proof}</article>')
        cards.append('</section>')
    hashes = '\n'.join(f'{hashlib.sha256((ROOT / "SeaM" / f).read_bytes()).hexdigest()}  SeaM/{f}' for f in files)
    nav = ''.join(f'<a href="#{sid}">{esc(title)}</a>' for sid, title, _, _ in SECTIONS)
    document = '''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>SeaM · Logical audit</title><style>
:root{color-scheme:light dark}body{font:17px/1.55 system-ui;margin:0;background:#f5f7fa;color:#192739}
nav{position:fixed;top:0;bottom:0;width:235px;padding:24px;background:#172b40;color:#fff;overflow:auto}
nav a{display:block;color:#c9e6ff;margin:14px 0}main{max-width:1050px;margin-left:295px;padding:30px}
h1{font-size:2.3em}h2{margin-top:55px;border-bottom:2px solid #9ab5cb;padding-bottom:10px}h3{margin:0 0 8px}
a{color:#17608b}article{background:white;border:1px solid #c9d6e0;border-radius:9px;padding:20px;margin:18px 0}
pre{white-space:pre-wrap;overflow-wrap:anywhere;font:14px/1.6 ui-monospace,monospace;background:#edf2f6;padding:15px;border-radius:5px}
summary{cursor:pointer;color:#17608b}input{box-sizing:border-box;width:100%;padding:10px}section{scroll-margin-top:20px}
@media(max-width:850px){nav{position:static;width:auto}main{margin:0;padding:20px}}
@media(prefers-color-scheme:dark){body{background:#14202c;color:#e1eaf3}article{background:#1e2d3a;border-color:#466079}pre{background:#14202c}a,summary{color:#92cdf4}}
@media print{nav,input,details{display:none}main{margin:0}article{break-inside:avoid}}
</style><nav><b>SeaM logical foundations</b><a href="LogicalAudit.md">Reading guide (Markdown)</a>
<label for="search">Filter declarations</label><input id="search" type="search" placeholder="e.g. byteIn or alignment">''' + nav + '''</nav><main>
<h1>SeaM logical foundations</h1><p>Audit semantics → syntax → rewrite rules → core theorem.
Start with <a href="LogicalAudit.md">the reading guide</a> for the semantic structure,
conformance evidence, notation and boundaries. This catalog presents exact source declarations.
Further implementation proofs and SymM work are parked.</p>
<p>Use the rule cards to inspect premises and endpoints; proof scripts can stay closed.
The semantic reference shelf is for looking up unfamiliar helpers. Source links open the entire file;
line numbers identify the declaration. This presentation is generated, not independently formalized.</p>''' + ''.join(cards) + '<details><summary>Source fingerprints</summary><pre>' + hashes + '''</pre></details>
</main><script>document.getElementById('search').addEventListener('input',e=>{const q=e.target.value.toLowerCase();document.querySelectorAll('article').forEach(a=>a.hidden=!a.textContent.toLowerCase().includes(q));});</script></html>
'''
    return document, counts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    document, counts = build()
    output = ROOT / 'docs/logical-audit.html'
    if args.check:
        if not output.exists() or output.read_text() != document:
            raise SystemExit('Catalog is stale; run python3 scripts/build_logical_audit.py')
    else:
        output.write_text(document)
    print(f'{"Checked" if args.check else "Generated"} {output}: {counts}')
