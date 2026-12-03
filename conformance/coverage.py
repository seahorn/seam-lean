#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Conformance coverage gate: every constructor of every inductive in the
conformance tier occurs in a conformance case, and every definition root of
the tier is executed by the suite or tied to an executed root, unless
`conformance/coverage.json` lists it as awaiting conformance evidence, with a
reason. A listed definition is unaudited until conformance testing for it
exists and is agreed adequate; the list records what awaits evidence.

Run from the repository root after `lake build` (`just conformance-coverage`).
Inputs, all checked in:

* `audit/surface/conformance.txt`: the conformance tier (its inductives and
  their constructors); `just surface-check` keeps it current;
* `audit/conformance.json`: the conformance roots;
* the evidence file named in `coverage.json` (the committed summary of the
  last conformance run). Per run it gives either the Lean constructors of each
  compared root, apart from side conditions and probes (the fields named
  `lean_field` in `coverage.json`, written by `conformance/pointer/run.py`),
  or, in the coarse form of older runs, only the export operators each
  importer met (`field`);
* `coverage.json`: per lane, the importer, its operator table (operator ->
  Lean constructors it emits) and the Lean translations the lane applies; the
  classification of every definition root; the list of constructors awaiting
  conformance evidence (`awaiting_evidence`), grouped by the lane meant to
  test them (solver, memory, pointer, companion, initial-words).

Steps, each fail-closed:

1. Operator tables. For every operator in a lane's table, the importer is run
   on small synthetic exports (one per variant: operand count, sort, empty or
   nonempty entry lists) and the constructors in the emitted Lean for that
   node are read off. The table entry must equal the intersection over the
   variants, so it names only constructors the importer emits for every
   instance of the operator. Every operator in the evidence must have an entry.
2. Direct coverage. Only passing runs with at least one observation count;
   any other run is an error. If every run of a lane has `lean_field`, the
   constructors under its compared roots; if none has, the table images of the
   operators in the evidence; a mix is an error.
3. Translation images (`scripts/ConformanceCoverage.lean`): each lane's set is
   closed under the equation lemmas of its translations (`Pointer.Term.erase`,
   `MapExpr.expand`, ...), the Lean steps the suite applies to every imported
   root before evaluating or lowering it.
4. Constructors: every constructor of every conformance-tier inductive is
   covered or listed in `awaiting_evidence`; a listed entry that is covered, or
   that names no such constructor, is an error (the list cannot go stale).
5. Compiled observations: the diagram statements assume
   `compileObservation = some t`, but the suite lowers with `expand.lower`
   directly. The Lean helper checks by unfolding that on the scalar sorts the
   suite compares, `compileObservation` is `some` of that very term.
6. Solver lane (`solver_evidence` in `coverage.json`): the committed summary
   of `conformance/solver/run.py`. Every operator must have passed with
   cases, no mismatch, and controls that each oracle rejected; the gate
   regenerates the cases with `conformance/solver/cases.py` and fails unless
   the summary's digest of the case renderings (Lean term, sea-expr-eval line,
   SMT-LIB term), operators, case counts, oracles and Lean constructors equal
   the regenerated ones. Each operator credits its `credits` (the Lean
   constructors of its terms; none for a row that checks an encoding, such as
   umulo) directly (Target is not translated further), with the oracles that
   checked them.
7. Definition roots (theorem roots excepted): each is `executed` (the
   importer emits the named Lean expression), `bridge` (named theorems state
   it in terms of an executed root; every SeaM constant of their statements
   must lie in some audit tier, which the bridge theorems' being conformance
   roots ensures), `via` (its definition reaches named executed or bridged
   roots), `called_by` (the definitions of named executed or bridged roots
   reach it) or `awaiting` conformance evidence, with a reason.

Limits of the coarse evidence form, which the committed evidence still uses:
it records operators per run over roots, side conditions and probes together,
and not the shape of each term. So a list constructor (`Entries.cons`, ...)
is never credited (an empty list emits none), and step 3 assumes an operator
met in a run also occurs under a root (only roots are translated). The
per-root form removes both limits; it appears with the next conformance run.
"""
import argparse
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'conformance'))
from lean_constructors import body_constructors, last_definition  # noqa: E402
DATA = ROOT / 'conformance/coverage.json'
SURFACE = ROOT / 'audit/surface/conformance.txt'
ROOTS = ROOT / 'audit/conformance.json'
N = 8  # address bits of the synthetic exports
KINDS = {'executed', 'bridge', 'via', 'called_by', 'awaiting'}


class GateError(Exception):
    pass


def load_importer(path):
    spec = importlib.util.spec_from_file_location(path.stem, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def surface_rows(tier):
    """(name, kind field) of every constant of an audit surface."""
    out = []
    for line in (ROOT / f'audit/surface/{tier}.txt').read_text().splitlines():
        if not line.startswith('--'):
            fields = line.split(' | ')
            out.append((fields[0], fields[1]))
    return out


def surface_inductives(tier='conformance'):
    """Inductive name -> constructor list, from an audit surface."""
    out = {}
    for name, kind in surface_rows(tier):
        m = re.match(r'inductive .* ctors=\[(.*)\]$', kind)
        if m:
            out[name] = [c.strip() for c in m[1].split(',') if c.strip()]
    if not out and tier == 'conformance':
        raise GateError(f'{SURFACE}: no inductive types')
    return out


# ---- step 1: synthetic exports per operator

def plain_leaf(sort='bv', bits=N):
    if sort == 'bool':
        return {'op': 'bool', 'sort': 'bool', 'value': True}
    if sort == 'memory':
        return {'op': 'var', 'sort': 'memory', 'name': 'leafMem'}
    if sort == 'ptr':
        return {'op': 'var', 'sort': 'ptr', 'bits': N, 'name': 'leafPtr'}
    return {'op': 'bv', 'sort': 'bv', 'bits': bits, 'value': 0}


ARITY = {**{op: ('bool', ['bv', 'bv']) for op in
            ('eq', 'ne', 'ult', 'ule', 'ugt', 'uge', 'slt', 'sle', 'sgt', 'sge',
             'umul_no_overflow', 'smul_no_overflow', 'smul_no_underflow')},
         **{op: ('bv', ['bv', 'bv']) for op in
            ('udiv', 'sdiv', 'urem', 'srem', 'bvand', 'bvor', 'bvxor', 'shl', 'lshr', 'ashr')},
         'select': ('bv', ['memory', 'ptr']), 'constMem': ('memory', ['bv']),
         'store': ('memory', ['memory', 'ptr', 'bv']), 'ite': ('bv', ['bool', 'bv', 'bv']),
         'mset': ('memory', ['memory', 'ptr', 'bv', 'bv']),
         'mcopy': ('memory', ['memory', 'memory', 'ptr', 'ptr', 'bv']),
         'mhavoc': ('memory', ['memory', 'memory', 'ptr', 'bv']),
         'addr': ('bv', ['ptr']), 'toInt': ('bv', ['ptr']), 'toBits': ('bv', ['ptr']),
         'fromInt': ('ptr', ['bv']), 'fromBits': ('ptr', ['bv']), 'diff': ('bv', ['ptr', 'ptr']),
         'ptrEq': ('bool', ['ptr', 'ptr']), 'unitOverlap': ('bool', ['ptr', 'ptr']),
         'not': ('bool', ['bool']), 'implies': ('bool', ['bool', 'bool'])}


def plain_node(sort, op, args, **extra):
    t = {'op': op, 'sort': sort, 'args': args, **extra}
    if sort in ('bv', 'ptr') and 'bits' not in t:
        t['bits'] = N
    return t


def variants(op, erased):
    """Synthetic instances of one export operator. Schema 1 (the erased lane)
    has no pointer sort: pointer operands are bit-vectors there."""
    def leaf(sort='bv', bits=N):
        return plain_leaf('bv' if erased and sort == 'ptr' else sort, bits)

    def node(sort, op, args, **extra):
        return plain_node('bv' if erased and sort == 'ptr' else sort, op, args, **extra)
    if op == 'bv':
        return [leaf('bv')]
    if op == 'bool':
        return [leaf('bool')]
    if op == 'var':
        sorts = ['bv', 'memory'] if erased else ['bv', 'bool', 'ptr', 'memory']
        return [{'op': 'var', 'sort': s, 'name': f'x_{s}', **({'bits': N} if s in ('bv', 'ptr') else {})}
                for s in sorts]
    if op in ('add', 'sub', 'mul', 'concat'):
        return [node('bv', op, [leaf()] * k) for k in (2, 3)]
    if op in ('and', 'or'):
        return [node('bool', op, [leaf('bool')] * k) for k in (2, 3)]
    if op in ('eq', 'ne'):
        # bit-vector operands (eq, ne) and Boolean ones (boolEq, boolNe)
        return [node('bool', op, [leaf(a), leaf(a)]) for a in ('bv', 'bool')]
    if op in ARITY:
        sort, args = ARITY[op]
        return [node(sort, op, [leaf(a) for a in args])]
    if op == 'extract':
        return [node('bv', op, [leaf()], bits=4, start=0, length=4)]
    if op in ('sext', 'zext'):
        # A strict extension and an equal-width one (k = 0).
        return [node('bv', op, [leaf('bv', 4)], bits=b) for b in (4, 5, N)]
    if op in ('wselect', 'wstore'):
        args = [leaf('memory'), leaf('ptr')] + ([leaf('bv', 16)] if op == 'wstore' else [])
        return [node('bv' if op == 'wselect' else 'memory', op, args, bytes=2, alignment=0,
                     **({'bits': 16} if op == 'wselect' else {}))]
    if op == 'mfill':
        # one byte and several: the data list is a literal, not a constructor
        return [node('memory', op, [leaf('memory'), leaf('ptr')], data=d) for d in ([1], [1, 2, 3])]
    if op == 'smap':
        return [node('memory', op, [leaf('memory'), leaf('ptr')],
                     entries=[{'offset': '0', 'value': leaf()}] * k) for k in (0, 1)]
    if op in ('index', 'offset'):
        out = []
        for k in (0, 1):
            idx = [{'stride': 1, 'value': leaf()}] * k
            if op == 'index':
                out += [node('ptr', op, [leaf('ptr')], indices=idx, constant=0, byte_offset=0, flag=f)
                        for f in ('plain', 'nusw', 'nuw')]
            else:
                out.append(node('bv', op, [], indices=idx, constant=0, byte_offset=0))
        return out
    raise GateError(f'no synthetic instance for operator {op!r}')


def bindings_for(term):
    out = {}

    def walk(t):
        if t['op'] == 'var':
            s = t['sort']
            out[t['name']] = ({'default': 0, 'cells': {str(a): 0 for a in range(2 ** N)}}
                              if s == 'memory' else (True if s == 'bool' else 0))
        for a in t.get('args', []):
            walk(a)
        for e in t.get('entries', []) + t.get('indices', []):
            walk(e['value'])
    walk(term)
    return out


def emitted_constructors(text, syntax):
    """Constructors in the body of the last emitted term definition (the root)."""
    body = last_definition(text)
    if body is None:
        raise GateError('importer emitted no term definition')
    return body_constructors(body, syntax)


def check_table(lane, spec, ctors):
    importer = load_importer(Path(spec['importer']))
    erased = spec['schema'] == 1
    errors = []
    for op, want in sorted(spec['ops'].items()):
        try:
            seen = None
            for t in variants(op, erased):
                data = {'schema': spec['schema'], 'ainb': False, 'address_bits': N,
                        'roots': [{'term': t}], 'side': [], 'probes': []}
                text, kinds = importer.translate(data, bindings_for(t))
                if op not in kinds:
                    raise GateError(f'importer did not record operator {op}')
                got = emitted_constructors(text, spec['syntax'])
                seen = got if seen is None else seen & got
        except (GateError, ValueError, KeyError) as e:
            errors.append(f'lane {lane}: operator {op}: {e}')
            continue
        if set(want) != seen:
            errors.append(f'lane {lane}: operator {op}: table says {sorted(want)}, '
                          f'importer emits {sorted(seen)} for every variant')
        for c in want:
            if c not in ctors:
                errors.append(f'lane {lane}: operator {op}: {c} is not a constructor of the '
                              'conformance or manual tier')
    return errors


# ---- the gate

def run_lean(request):
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f:
        json.dump(request, f)
        path = f.name
    try:
        p = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/ConformanceCoverage.lean', path],
                           cwd=ROOT, text=True, capture_output=True)
    finally:
        Path(path).unlink()
    if p.returncode:
        raise GateError(f'ConformanceCoverage.lean failed:\n{p.stdout}\n{p.stderr}')
    lines = p.stdout.strip().splitlines()
    if not lines:
        raise GateError(f'ConformanceCoverage.lean printed nothing:\n{p.stderr}')
    return json.loads(lines[-1])


def solver_credits(spec, ctor_of, known):
    """(constructor -> oracles, errors) from the solver lane's summary."""
    errors = []
    path = ROOT / spec['file']
    if not path.is_file():
        raise GateError(f'{spec["file"]}: solver lane evidence missing')
    summary = json.loads(path.read_text())
    gen = load_importer(Path(spec['generator']))
    if summary.get('lane') != spec['lane'] or summary.get('syntax') != spec['syntax']:
        errors.append(f'{spec["file"]}: lane or syntax differs from coverage.json')
    if summary.get('mismatches') != 0:
        errors.append(f'{spec["file"]}: {summary.get("mismatches")} mismatches')
    for name, ctl in summary.get('controls', {}).items():
        for oracle, k in ctl.get('rejected_by', {}).items():
            if not k:
                errors.append(f'{spec["file"]}: control {name} was not rejected by {oracle}')
    if set(summary.get('controls', {})) != set(gen.MUTATIONS):
        errors.append(f'{spec["file"]}: controls {sorted(summary.get("controls", {}))} differ from '
                      f'the generator\'s {sorted(gen.MUTATIONS)}')
    regenerated = gen.generate()
    want = gen.summarize(regenerated)
    if summary.get('cases_sha256') != gen.cases_digest(regenerated):
        errors.append(f'{spec["file"]}: the cases digest differs from the generator\'s: rerun the solver lane')
    ops = summary.get('operators', {})
    if set(ops) != set(want):
        errors.append(f'{spec["file"]}: operators differ from the generator: rerun the solver lane')
    credits = {}
    for op, e in ops.items():
        if e.get('status') != 'pass' or not e.get('cases'):
            errors.append(f'{spec["file"]}: operator {op}: status {e.get("status")!r}, {e.get("cases")} cases')
            continue
        fields = ('constructor', 'oracles', 'cases', 'cases_by_width', 'lean_constructors', 'credits')
        if op in want and any(e.get(f) != want[op][f] for f in fields):
            errors.append(f'{spec["file"]}: operator {op} differs from the generator: rerun the solver lane')
            continue
        if not e['oracles']:
            errors.append(f'{spec["file"]}: operator {op}: no oracle')
        # A row credits only its `credits` (an encoding row credits nothing).
        for c in e['credits']:
            if not c.startswith(spec['syntax'] + '.') or c not in known:
                errors.append(f'{spec["file"]}: operator {op}: {c} is not a constructor of {spec["syntax"]}')
                continue
            credits.setdefault(c, set()).update(e['oracles'])
    return {c: sorted(o) for c, o in credits.items() if c in ctor_of}, errors


def gate(report):
    data = json.loads(DATA.read_text())
    induct = surface_inductives()
    ctor_of = {c: i for i, cs in induct.items() for c in cs}
    # Importers also emit constructors of read (manual-tier) syntax, e.g. Expr leaves.
    known = set(ctor_of) | {c for cs in surface_inductives('manual').values() for c in cs}
    errors = []

    evidence = json.loads((ROOT / data['evidence']).read_text())
    runs = []
    for k, r in enumerate(evidence['reports']):
        if r.get('status') != 'pass' or not r.get('observations'):
            errors.append(f'evidence run {k} ({r.get("case")}, {r.get("lane")}): status '
                          f'{r.get("status")!r}, {r.get("observations")} observations; only passing '
                          'runs with observations count')
        else:
            runs.append(r)
    if not runs:
        raise GateError('the evidence has no passing run')
    request = {'lanes': {}, 'executed': [], 'bridges': {}, 'via': {}, 'calledBy': {}, 'tiered': []}
    forms = {}
    for lane, spec in data['lanes'].items():
        errors += check_table(lane, spec, known)
        fine = [lane_field in r for r in runs for lane_field in [spec['lean_field']]]
        if all(fine):
            forms[lane] = 'per-root Lean constructors'
            start = sorted({c for r in runs for cs in r[spec['lean_field']]['roots'].values() for c in cs})
            for c in start:
                if c not in known:
                    errors.append(f'lane {lane}: evidence names {c}, not a constructor of the '
                                  'conformance or manual tier')
        elif not any(fine):
            forms[lane] = 'operators (coarse)'
            ops = {op for r in runs for op in r[spec['field']]}
            missing = sorted(ops - set(spec['ops']))
            if missing:
                errors.append(f'lane {lane}: evidence operators without a table entry: {missing}')
            start = sorted({c for op in ops if op in spec['ops'] for c in spec['ops'][op]})
        else:
            errors.append(f'lane {lane}: some runs have {spec["lean_field"]} and some do not')
            start = []
        request['lanes'][lane] = {'start': start, 'translations': spec['translations']}
    request['tiered'] = sorted({n for t in ('manual', 'conformance', 'rules') for n, _ in surface_rows(t)})

    # Definition roots.
    roots = json.loads(ROOTS.read_text())
    root_names = [r if isinstance(r, str) else r['name'] for g in roots['groups'] for r in g['roots']]
    theorems = {n for n, k in surface_rows('conformance') if k.startswith('theorem')}
    def_roots = [r for r in root_names if r not in induct and r not in theorems]
    classes = data['roots']
    for r in def_roots:
        if r not in classes:
            errors.append(f'definition root {r} has no entry in coverage.json roots')
    for r, c in classes.items():
        if r not in def_roots:
            errors.append(f'coverage.json roots: {r} is not a definition root of audit/conformance.json')
        kinds = set(c) & KINDS
        if len(kinds) != 1:
            errors.append(f'coverage.json roots: {r}: needs exactly one of {sorted(KINDS)}')
            continue
        kind = kinds.pop()
        if kind == 'executed':
            file, emits = c['executed']['file'], c['executed']['emits']
            if emits not in (ROOT / file).read_text():
                errors.append(f'root {r}: {file} does not emit {emits!r}')
            request['executed'].append(r)
        elif kind == 'bridge':
            request['bridges'][r] = c['bridge']
        elif kind == 'via':
            request['via'][r] = c['via']
        elif kind == 'called_by':
            request['calledBy'][r] = c['called_by']
        else:
            if not str(c['awaiting']).strip():
                errors.append(f'root {r}: awaiting evidence without a reason')
            if c.get('lane') not in data['awaiting_evidence']:
                errors.append(f'root {r}: awaiting evidence needs a lane of awaiting_evidence')
    trusted = {r for r, c in classes.items() if 'executed' in c or 'bridge' in c}
    for r, c in classes.items():
        for v in c.get('via', []) + c.get('called_by', []):
            if v not in trusted:
                errors.append(f'root {r}: relies on {v}, which is neither executed nor bridged')

    out = run_lean(request)
    errors += out['errors']
    covered = {c: lane for lane, cs in out['covered'].items() for c in cs if c in ctor_of}
    solver, errs = solver_credits(data['solver_evidence'], ctor_of, known)
    errors += errs
    for c in solver:
        covered.setdefault(c, data['solver_evidence']['lane'])

    LANES = set(data['awaiting_evidence'])
    uncovered, lane_of = {}, {}
    for lane, spec in data['awaiting_evidence'].items():
        if not str(spec.get('why', '')).strip():
            errors.append(f'awaiting_evidence: lane {lane} without a why')
        for c, why in spec['constructors'].items():
            if c in uncovered:
                errors.append(f'awaiting_evidence: {c} is listed in two lanes')
            uncovered[c], lane_of[c] = why, lane
    for c, why in uncovered.items():
        if c not in ctor_of:
            errors.append(f'awaiting_evidence: {c} is not a constructor of a conformance-tier inductive')
        elif c in covered:
            errors.append(f'awaiting_evidence: {c} is covered (lane {covered[c]}); remove it from the list')
        if not str(why).strip():
            errors.append(f'awaiting_evidence: {c}: no reason')
    gaps = sorted(c for c in ctor_of if c not in covered and c not in uncovered)
    for c in gaps:
        errors.append(f'constructor {c} occurs in no conformance case and is not listed as awaiting evidence')

    if report:
        for i, cs in sorted(induct.items()):
            print(f'{i}: {sum(c in covered for c in cs)}/{len(cs)} covered')
            for c in cs:
                if c not in covered:
                    print(f'  awaiting ({lane_of.get(c, "NO LANE")}) {c.rsplit(".", 1)[1]}: '
                          f'{uncovered.get(c, "NOT LISTED")}')
        for c, o in sorted(solver.items()):
            print(f'solver lane: {c} checked by {" and ".join(o)}')
        for r in def_roots:
            c = classes.get(r, {})
            kind = next(iter(set(c) & KINDS), 'NONE')
            print(f'root {r}: {kind}')
    ncov = sum(c in covered for c in ctor_of)
    per_lane = {l: (sum(lane_of[c] == l for c in uncovered),
                    sum(c.get('lane') == l for c in classes.values() if 'awaiting' in c))
                for l in data['awaiting_evidence']}
    summary = (f'{ncov} of {len(ctor_of)} constructors covered, {len(uncovered)} awaiting conformance evidence ('
               + ', '.join(f'{l} {k} constructors {m} roots' for l, (k, m) in per_lane.items()) + '); '
               f'{len(def_roots)} definition roots: '
               + ', '.join(f'{k} {sum(k in c for c in classes.values())}'
                           for k in sorted(KINDS))
               + '; scalar observations compile (MapExpr.compileObservation = some expand.lower); '
               + 'evidence form: ' + ', '.join(f'{l} {f}' for l, f in forms.items())
               + f'; solver lane: {len(solver)} constructors ('
               + ', '.join(f'{k} by {" and ".join(o)}' for o, k in sorted(
                   Counter(tuple(o) for o in solver.values()).items())) + ')')
    return errors, summary


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--report', action='store_true', help='list coverage per inductive and root')
    a = p.parse_args()
    try:
        errors, summary = gate(a.report)
    except GateError as e:
        sys.exit(f'conformance coverage: FAIL: {e}')
    for e in errors:
        print(f'error: {e}', file=sys.stderr)
    if errors:
        sys.exit(f'conformance coverage: FAIL ({len(errors)} errors); {summary}')
    print(f'conformance coverage: PASS; {summary}')


if __name__ == '__main__':
    main()
