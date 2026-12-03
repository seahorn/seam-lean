#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The "What to read" chapter: the manual audit surface, grouped, with the
reasons each cut is sound and the gaps a cut would otherwise hide.

Generated from checked-in data, so the lists cannot go stale:
  audit/surface/{manual,conformance,rules}.txt, audit/manual.json,
  audit/conformance.json, audit/manual.accepted, conformance/coverage.json,
  and the Lean sources (for declaration links).
Every manual-surface declaration must fall in exactly one group of GROUPS, and
the number listed must equal the "source declarations" count of the surface
header; otherwise the generator fails.

scripts/build_verso_sources.py writes the chapter to
docs/verso/Audit/Tiers.lean (`just tiers` regenerates it; `just tiers --check`
fails if it is stale; `just verso` checks it too).
"""
import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'validation/closure'))
import ledger  # noqa: E402  (Verso helpers and declaration links)
from ledger import LedgerError, code, esc, table  # noqa: E402

OUT = ROOT / 'docs/verso/Audit/Tiers.lean'

# Reading groups, in reading order. The first group whose test accepts a
# declaration takes it.
P = 'SeaM.Pointer.'
GROUPS = [
    ('Statements',
     'The theorems whose statements are the claim: the commuting diagram for the '
     'core language, its byte-memory, pointer and companion instances, their '
     'translation theorems and the initial-word contracts; and the two equivalence '
     'forms they conclude, `Target.Equiv` and `Pointer.Term.ObsEquiv`. Only the '
     'statements are on the list; the kernel checks the proofs.',
     lambda n, k: k == 'theorem' or n in ('SeaM.Target.Equiv', 'SeaM.Pointer.Term.ObsEquiv')),
    ('Contract conditions',
     'Hypotheses of the initial-word contracts: when a word verdict is valid and a '
     'model replays, and the alignment fact replay needs. They are assumptions on '
     'the encoder, like the premises, not evaluators a test could check.',
     lambda n, k: n.startswith('SeaM.InitialWords.') or n == 'SeaM.Aligned'),
    ('Premises',
     'The global premises A-SEP, A-NULL and A-NOWRAP over the accesses of one '
     'execution, which the C++ premise report names, with the vocabulary they are '
     'stated in: accesses, registries, objects and the cells an access touches '
     '(`Span`). A-INB (`Premises.AInb`) is not on the list because no rule theorem '
     'uses it.',
     lambda n, k: n.startswith(('SeaM.Premises.', 'SeaM.Obj')) or n == 'SeaM.Span'),
    ('Pointer and companion statement types',
     'The pointer sorts, values and environments and the keyed environments the '
     'pointer and companion statements quantify over, with the relation `EnvRel` '
     'and the observation `observe` those statements are stated in, and what '
     'these need (`Value.addr`, `variableName`).',
     lambda n, k: n.startswith('SeaM.Pointer.')),
    ('Types of the statements',
     'The sorts, environments, memories and premise type every statement '
     'quantifies over. Statement types are read: no statement can be read '
     'without them.',
     lambda n, k: n in ('SeaM.Ty', 'SeaM.Ty.Value', 'SeaM.Env', 'SeaM.Address', 'SeaM.Byte',
                        'SeaM.Memory', 'SeaM.Condition')),
]
ORDER = ['Types of the statements', 'Pointer and companion statement types', 'Premises',
         'Contract conditions', 'Statements']


def surface(tier):
    lines = (ROOT / f'audit/surface/{tier}.txt').read_text().splitlines()
    head = ledger.surface_header(f'audit/surface/{tier}.txt')
    m = re.match(r'^-- source declarations: (\d+) ', lines[3])
    if not m:
        raise LedgerError(f'audit/surface/{tier}.txt: no source declaration count')
    head['source'] = int(m[1])
    rows = []
    for line in lines:
        if not line.startswith('--'):
            f = line.split(' | ')
            rows.append((f[0], f[1]))
    return head, rows


def source_declarations(rows):
    """The surface rows a reader meets in the source (mirrors isSourceDecl of
    scripts/StatementManifest.lean; the caller checks the count)."""
    kinds = dict(rows)
    structures = {n for n, k in rows if k.startswith('inductive') and
                  re.search(r'ctors=\[[^,\]]+\]$', k) and 'rec=false' in k}
    out = []
    for n, k in rows:
        parts = n.split('.')
        if k.startswith(('ctor', 'recursor')):
            continue
        if any(p.startswith(('_', 'match_', 'proof_', 'inst')) for p in parts[1:]):
            continue
        parent = '.'.join(parts[:-1])
        if parent in structures and 'hints=abbrev' in k and kinds.get(parent):
            continue  # a structure field projection
        out.append((n, k.split()[0]))
    return out


def ctor_list(rows, name):
    for n, k in rows:
        if n == name:
            m = re.search(r'ctors=\[(.*)\]$', k)
            return [c.strip().rsplit('.', 1)[1] for c in m[1].split(',')]
    raise LedgerError(f'{name} is not an inductive of the surface')


def chapter():
    L = ledger.Linker()
    man, man_rows = surface('manual')
    conf, conf_rows = surface('conformance')
    rules, rules_rows = surface('rules')
    manual = ledger.load('audit/manual.json')
    conformance = ledger.load('audit/conformance.json')
    coverage = ledger.load('conformance/coverage.json')
    status, accepted = ledger.manual_acceptance()
    signed = hashlib.sha256((ROOT / 'audit/surface/manual.txt').read_bytes()).hexdigest() == accepted

    decls = source_declarations(man_rows)
    if len(decls) != man['source']:
        raise LedgerError(f'manual surface: {len(decls)} declarations found, header says {man["source"]}; '
                          'update source_declarations in scripts/tiers_chapter.py')
    grouped = defaultdict(list)
    for n, k in decls:
        g = next((title for title, _, test in GROUPS if test(n, k)), None)
        if g is None:
            raise LedgerError(f'manual surface: {n} falls in no reading group of scripts/tiers_chapter.py')
        grouped[g].append(n)
    why = {title: text for title, text, _ in GROUPS}

    cut = [c['name'] for c in manual.get('cut', [])]
    syntax = [r for g in conformance['groups'] if g['group'] == 'source syntax' for r in g['roots']]
    conf_ctors = sum(len(ctor_list(conf_rows, n)) for n, k in conf_rows if k.startswith('inductive'))
    lanes = coverage['awaiting_evidence']
    uncovered = {c: r for spec in lanes.values() for c, r in spec['constructors'].items()}
    awaiting_roots = [r for r, c in coverage['roots'].items() if 'awaiting' in c]
    lane_roots = {l: [r for r, c in coverage['roots'].items() if c.get('lane') == l] for l in lanes}
    roots = coverage['roots']

    s = []
    w = s.append
    w(ledger.LEAN_SPDX)
    w('''-- Generated by scripts/tiers_chapter.py from the audit surfaces and coverage data; do not edit.
-- Regenerate with `just tiers`.
import VersoManual

open Verso.Genre Manual

#doc (Manual) "What to read" =>

The kernel checks every proof, but it cannot check that a statement says what
its reader believes. Someone has to accept the statements of the soundness
claim and every definition they depend on. Where conformance testing can
validate a definition, testing does that job, even before a test exists; a
person reads only what has no other known way to be accepted: the theorem
statements and the premises they assume. The manual audit surface
(`audit/surface/manual.txt`) is that reading list.
''')
    w(f'''It has {man["constants"]} constants, but only {man["source"]} of them are
declarations written by hand. The other {man["constants"] - man["source"]} are
{man["ctors"]} constructors, structure fields and names Lean generates
(matchers, auxiliary recursors), which a reader meets inside those
declarations. {ledger.acceptance_text(status, signed)}

The reading list is not the whole of what remains to be trusted. The
conformance tier holds every definition testing can validate, and most of it
awaits evidence: such a definition is neither read nor tested. It is
unaudited, like a rewrite awaiting replay, until the owner has designed tests
for it and agreed that they are adequate. This chapter lists the declarations to read, explains why
each part left off the list may stay unread, and names the gaps that leaving
it off would otherwise hide, the unaudited definitions among them. `scripts/tiers_chapter.py` generates it from the surfaces and
from `conformance/coverage.json`; it fails when a declaration of the surface
falls in no group below.

# The reading list

''')
    rows = [[esc(t), str(len(grouped[t])), esc(why[t])] for t in ORDER]
    w(table(['Group', 'Declarations', 'Why a person reads it'], rows))
    for t in ORDER:
        names = sorted(grouped[t], key=str.lower)
        w(f'\n## {t}\n\n{esc(why[t])}\n\n')
        w(', '.join(L.link(n) for n in names) + '.\n')

    w(f'''
# Why the cuts are sound

Four kinds of material are off the list. A cut is sound only where another
mechanism checks what was cut; the table names it, and the gaps below say
where no mechanism does yet.

''')
    w(table(['Cut', 'What it removes', 'What checks it instead'], [
        ['proofs',
         'every proof, in a theorem or inside a definition (the surface hashes definition '
         'values with their proofs erased)',
         'the kernel; `just axioms` admits no axiom beyond `propext`, `Classical.choice` '
         'and `Quot.sound`'],
        ['derivation judgments',
         ', '.join(code(c[len('SeaM.'):]) for c in cut) + ' and, through `SMapDerivation.range`, '
         '`RangeDerivation`: which rewrites exist and what each assumes',
         'they occur only as hypotheses of the diagram statements, and the kernel proves the '
         f'conclusion for every derivation. They are rules-tier roots ({rules["constants"]} '
         'constants in `audit/surface/rules.txt`), so a change to a constructor shows there'],
        ['conformance roots',
         f'{len(syntax)} source syntaxes, the target language, memory, pointer, companion and '
         'initial-word definitions, with their evaluators and lowerings: '
         f'{conf["constants"]} constants in `audit/surface/conformance.txt`',
         'executable conformance against the C++ implementation, and `just conformance-coverage`: '
         f'{conf_ctors - len(uncovered)} of {conf_ctors} constructors are covered by a conformance case or its Lean translations; '
         f'the other {len(uncovered)} constructors and {len(awaiting_roots)} definition roots await '
         'conformance evidence and are unaudited (listed below)'],
        ['rule theorems',
         'the rules tier: the theorems the theorem map names and what they need',
         'the kernel proves them; the trust ledger says why each is the right theorem for its '
         'C++ rewrite'],
    ]))

    w('''
## Conformance coverage and awaiting evidence

A constructor counts as covered when the committed evidence of the last
conformance run shows that an imported root contains it, or when a covered
constructor translates into it under the Lean steps the suite applies to every
root (`Pointer.Term.erase`, `MapExpr.expand`, `RangeExpr.lower`, `compile`). The
solver lane (`conformance/solver`) also credits the `Target` constructors it
applies to literal operands, when `Target.eval` agrees with sea-expr-eval (the
C++ `Expr` to z3 path) and with z3 on SMT-LIB text; z3 is the only oracle for
the Boolean connectives. The pointer suite's committed evidence records, for
each compared root (integer and address results), the Lean constructors the
importer emits, apart from side conditions and probes. Memory-sorted roots are
not compared, so constructors that occur only under them, such as the
store-map entries `Entries.cons`, are not credited.

What awaits evidence is grouped by the lane meant to test it. All of it is
unaudited: no case reaches it and nobody reads it in its place. An entry
leaves the list, and the gate requires it to, when the evidence covers it.

''')
    w(table(['Lane', 'Constructors', 'Definition roots', 'Intended testing'],
            [[esc(l), str(len(spec['constructors'])), str(len(lane_roots[l])), esc(spec['why'])]
             for l, spec in lanes.items()]))
    for l, spec in lanes.items():
        w(f'\n### Lane {l}\n\n')
        by_reason = defaultdict(list)
        for c, r in spec['constructors'].items():
            by_reason[r].append(c)
        w(table(['Constructors awaiting conformance evidence', 'Reason'],
                [[', '.join(code(c[len('SeaM.'):]) for c in sorted(cs)), esc(r)]
                 for r, cs in sorted(by_reason.items(), key=lambda x: x[1][0])]))
    w('\nThe definition roots of the conformance tier are checked the same way.\n\n')
    kind_text = {
        'executed': lambda c: f'executed: the importer emits `{c["executed"]["emits"]}`',
        'bridge': lambda c: 'tied to an executed root by ' + ', '.join(L.link(t) for t in c['bridge']),
        'via': lambda c: 'computed by ' + ', '.join(code(v[len('SeaM.'):]) for v in c['via']),
        'called_by': lambda c: 'computed inside ' + ', '.join(code(v[len('SeaM.'):]) for v in c['called_by']),
        'awaiting': lambda c: f'awaiting conformance evidence, lane {c["lane"]} (unaudited). '
        + esc(c['awaiting']),
    }
    rows = []
    for r, c in roots.items():
        kind = next(k for k in kind_text if k in c)
        rows.append([L.link(r), kind_text[kind](c)])
    w(table(['Root', 'Evidence'], rows))

    await_types = sorted({c.rsplit('.', 1)[0] for c in uncovered})
    await_types_text = ', '.join(code(t[len('SeaM.'):]) for t in await_types)
    lanes_text = '; '.join(f'{l}: {len(spec["constructors"])} constructors and {len(lane_roots[l])} roots'
                           for l, spec in lanes.items())
    smap = ', '.join(code(c) for c in ctor_list(rules_rows, 'SeaM.SMapDerivation'))
    rng = ', '.join(code(c) for c in ctor_list(rules_rows, 'SeaM.RangeDerivation'))
    der = ', '.join(code(c) for c in ctor_list(rules_rows, 'SeaM.Derivation'))
    w(f'''
# Gaps the cuts would otherwise hide

A cut moves trust; it does not remove it. Five gaps sit where a cut is made,
and a reader of the reading list alone would not see them.

## Unaudited: awaiting conformance evidence

Moving a definition to the conformance tier takes it off the reading list
before any test covers it. {len(uncovered)} constructors of {len(await_types)}
inductive types ({await_types_text}) and {len(awaiting_roots)} definition roots
await conformance evidence: {lanes_text}. Among them are the target
memory constructors and `Target.cast`, the memory and object predicates, the pointer
observation and index promises, every companion target and the initial-word
queries. Until the owner has designed and agreed tests for them, no mechanism
stands behind their meaning: a statement that relies on them relies on
unaudited definitions. The section "Conformance coverage and awaiting
evidence" above lists them by lane, with the reason for each.

## Rule side conditions

Cutting the derivation judgments hides what their constructors assume. A rule
constructor carries semantic side conditions: hypotheses about every
environment that satisfies the premise. The StoreMap rules
({L.link('SeaM.SMapRule')}) say so: their view and decision facts "are explicit
premises, not certified recognition procedures". The kernel proves each rule
under its side conditions. Nothing proves that the C++ establishes them when it
fires the rule, unless a condition is tied to a global premise
({L.link('SeaM.Premises.ASep')}, {L.link('SeaM.Premises.ANull')},
{L.link('SeaM.Premises.ANoWrap')}) or deferred to trail replay. The trust ledger
sorts the rewrite labels by which of these backs them. The vocabulary these
side conditions are written in, such as the index promise predicates
({L.link('SeaM.Pointer.IndexPromise')}, {L.link('SeaM.Pointer.indexFits')}) and
{L.link('SeaM.inFootprint')} and {L.link('SeaM.aAlign')}, is in the rules tier:
no reader of the reading list meets it, and only the guard-parity review
compares it with the C++.

## Context closure

The judgments also fix where a rule may apply. {L.link('SeaM.Derivation')} has the
constructors {der}: it closes rules under a frame
({L.link('SeaM.Frame.plug')}), under either arm of a conditional (weakening the
premise to that arm's guard) and under a stronger premise (`assuming`). That the
C++ rewrites only in these contexts is a parity claim, not a theorem. The
byte-memory closures are partial: {L.link('SeaM.SMapDerivation')} has {smap}, and
{L.link('SeaM.RangeDerivation')} has {rng}. A StoreMap rule fired under any
other operator, or a range rule under an operator `RangeDerivation` lacks, has
no derivation.

## Compiled observations

The byte-memory and pointer diagrams hold only where `compileObservation`
succeeds: they assume `a.compileObservation = some ta`. It fails on every
memory-sorted term ({L.link('SeaM.MapExpr.memory_root_rejected')}), so the
diagrams say nothing about a memory root; memory reaches the solver only
through scalar reads. The suite compares only scalar and pointer roots, and
`just conformance-coverage` checks by unfolding that on those sorts
`compileObservation e` is `some e.expand.lower`, the term the suite evaluates.
So every tested observation compiles.

## Pointer transport

{L.link('SeaM.Pointer.Term.rewrite_compiled')} is transport only: it carries a
byte-memory derivation on the erased, expanded endpoints to the compiled pointer
terms and adds no pointer rule. Pointer rules enter through
{L.link('SeaM.Pointer.Term.ObsEquiv.compiled')}, which needs the relation
{L.link('SeaM.Pointer.EnvRel')} between the source and the solver environment and
the source premise in the source environment. Erasure and model lifting do not
preserve metadata-dependent premises; whoever uses the theorem must establish
them.
''')
    return ''.join(s).rstrip() + '\n', L


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='fail if the checked-in chapter is stale')
    a = p.parse_args()
    try:
        text, linker = chapter()
    except LedgerError as e:
        sys.exit(f'tiers: FAIL: {e}')
    if linker.unresolved:
        sys.exit('tiers: FAIL: declarations not found in the sources: ' + ' '.join(sorted(linker.unresolved)))
    rel = OUT.relative_to(ROOT)
    if a.check:
        if not OUT.exists() or OUT.read_text() != text:
            sys.exit(f'tiers: {rel} is stale: run `just tiers`')
        print(f'tiers: {rel} is current')
    else:
        OUT.write_text(text)
        print(f'tiers: wrote {rel} ({len(text.splitlines())} lines)')


if __name__ == '__main__':
    main()
