#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Replay A: prove each exported rule firing in Lean with bv_decide.

For every program and lane, the exporter's firings (`premise -> lhs = rhs`) are
imported as raw pointer terms. Each firing becomes one Lean theorem

    Term.ObsEquiv (fun ρ => premise.eval ρ = true) lhs rhs

over every environment ρ. Its proof unfolds `Term.eval` to bit-vector
formulas and calls bv_decide. Python translates syntax only; Lean evaluates.
A firing is `proved`, `counterexample`, `inconclusive` (bv_decide abstracted a
term, so its counterexample may be spurious), `failed` (any other error),
`skipped` (a reason the replay cannot state it) or `unexpressible` (the export
has no term for it). Only `proved` counts as checked.
"""
import argparse, hashlib, json, os, re, statistics, subprocess, sys, time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'validation'))
sys.path.insert(0, str(ROOT / 'conformance'))
from import_export import TermEmitter, collect_segments  # noqa: E402
from lean_identity import lean_identity  # noqa: E402

# The PTR_SEGMENT export: an object is a segment node, erased to its twin
# constant obj.k (free unless a firing names LAYOUT, below).
SCHEMA = 5
ADDRESS_BITS = 8
LANES = ('seam-wide-inb0', 'seam-inb0', 'seam-wide', 'seam')
# Not run by default: only an exporter with the R-STRIDE lane has it.
OPTIONAL_LANES = ('seam-stride', 'seam-inb0-stride', 'seam-wide-stride')
# The exporter's lane contract (conformance/pointer/run.py and the export reference).
LANE_FLAGS = {
    'seam-wide-inb0': ('sea-vc --seam --seam-wide --seam-premises=0', False),
    'seam-inb0': ('sea-vc --seam --seam-premises=0', False),
    'seam-wide': ('sea-vc --seam --seam-wide', True),
    'seam': ('sea-vc --seam', True),
    'seam-stride': ('sea-vc --seam --seam-stride', True),
    'seam-inb0-stride': ('sea-vc --seam --seam-premises=0 --seam-stride', False),
    'seam-wide-stride': ('sea-vc --seam --seam-wide --seam-stride', True),
}
PROGRAMS = sorted([*(ROOT / 'conformance/cases').glob('*.mlir'),
                   *(ROOT / 'conformance/pointer/cases').glob('*.mlir'),
                   *(HERE / 'programs').glob('*.mlir')])
BV_DECIDE_TIMEOUT = 120   # seconds per SAT call
LEAN_TIMEOUT = 3600       # seconds per generated file

SIMP_LEMMAS = ', '.join([
    '↓Replay.eval_smap', 'Term.eval', 'Indices.eval',
    'Replay.lookupD', 'Pointer.ptrEq', 'addr_fromRaw', 'Value.addr_add', 'Replay.addr_ite',
    'readWide', 'packLE', 'Replay.writeWide_storeBytes', 'storeBytes',
    'storeByte', 'rangeSet', 'rangeCopy', 'rangeHavoc', 'inRange', 'distance', 'offset',
    'byte', 'Nat.reducePow', 'Nat.reduceLeDiff', 'Nat.reduceMul', '← BitVec.lt_def', 'BitVec.cast_eq', 'beq_iff_eq', 'Bool.beq_eq_decide_eq', 'BitVec.reduceOfInt',
    # The comparisons' toNat/toInt readings as BitVec predicates bv_decide decides.
    'gt_iff_lt', 'ge_iff_le', '← BitVec.le_def', '← BitVec.slt_iff_toInt_lt',
    '← BitVec.sle_iff_toInt_le', 'Bool.decide_eq_true', 'bvShl_eq',
    # The multiplication overflow predicates as double-width BitVec terms.
    'bvUMulNoOverflow_eq', 'bvSMulNoOverflow_eq_slt', 'bvSMulNoUnderflow_eq_slt'])


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def export(binary, program, lane):
    """Run the exporter; return (data, None) or (None, refusal reason)."""
    p = subprocess.run([str(binary), str(program), f'--lane={lane}', '--firings',
                        f'--address-bits={ADDRESS_BITS}'],
                       text=True, capture_output=True, timeout=300)
    if p.returncode == 1:
        if p.stdout: raise RuntimeError(f'{program} {lane}: exit 1 with output')
        tags = re.findall(r'\[([a-z][a-z0-9.-]*)\]', p.stderr)
        return None, tags[-1] if tags else p.stderr.strip().splitlines()[-1]
    if p.returncode not in (0, 3):
        raise RuntimeError(f'{program} {lane}: exit {p.returncode}\n{p.stderr}')
    data = json.loads(p.stdout)
    check_envelope(data, lane, p.returncode)
    return data, None


def check_envelope(data, lane, status):
    """Fail closed on any disagreement with the exporter contract."""
    if data.get('schema') != SCHEMA: raise ValueError('unexpected schema')
    if data.get('lane') != lane: raise ValueError('lane mismatch')
    flags, ainb = LANE_FLAGS[lane]
    if data.get('sea_vc') != flags or data.get('ainb') is not ainb:
        raise ValueError(f'lane metadata mismatch for {lane}')
    if data.get('address_bits') != ADDRESS_BITS: raise ValueError('address width mismatch')
    firings, reported = data.get('firings'), data.get('firings_unexpressible')
    if not isinstance(firings, list) or type(reported) is not int: raise ValueError('no firings')
    ids, missing = set(), 0
    for f in firings:
        if type(f.get('id')) is not int or f['id'] in ids: raise ValueError('invalid firing id')
        ids.add(f['id'])
        rules = f.get('rules')
        if not isinstance(rules, list) or not rules or not all(isinstance(r, str) and r for r in rules):
            raise ValueError('invalid firing rules')
        if 'unexpressible' in f:
            missing += 1
        elif any(not isinstance(f.get(k), dict) for k in ('lhs', 'rhs', 'premise')):
            raise ValueError('missing firing terms')
    if reported != missing or status != (3 if missing else 0):
        raise ValueError('unexpressible count/status mismatch')


def firing_lean(index, firing):
    """The Lean text of one firing, or (None, skip reason)."""
    lhs, rhs, premise = firing['lhs'], firing['rhs'], firing['premise']
    if lhs['sort'] != rhs['sort'] or lhs.get('bits') != rhs.get('bits'):
        return None, 'lhs and rhs sorts differ'
    if premise['sort'] != 'bool': return None, 'premise is not Boolean'
    try:
        premise = proved_premise(firing)
    except ValueError as e:
        return None, f'import: {e}'
    em = TermEmitter(ADDRESS_BITS, segments=True)  # symbolic: variables stay free
    try:
        names = [em.emit(t) for t in (lhs, rhs, premise)]
    except (ValueError, KeyError) as e:
        return None, f'import: {e}'
    defs = em.definitions
    sort_of = {}
    for name, ((sort, bits), slot, _) in em.symbols.items():
        sort_of[name] = (sort, bits, slot)
    # First unfold the term definitions, so that the StoreMap lemma
    # (a pre-lemma) sees each `smap` node before `Term.eval` unfolds it.
    steps = [f'refine Replay.of_{lhs["sort"]} (fun ρ hp => ?_)',
             f'simp only [lhs, rhs, premise, {", ".join(d.split()[1] for d in defs)}] at hp ⊢',
             f'simp only [{SIMP_LEMMAS}] at hp ⊢']
    if lhs['sort'] == 'memory':
        steps.insert(1, 'intro addr')
    rest = []
    for sort, bits, slot in sorted(sort_of.values(), key=lambda v: (v[0], v[1] or 0, v[2])):
        if sort == 'memory':
            rest += [f'obtain ⟨M{slot}, hM{slot}⟩ := Replay.memory_cases (ρ .memory {slot})',
                     f'simp only [hM{slot}, Replay.memOf] at hp ⊢',
                     f'clear hM{slot}']
        elif sort == 'ptr':
            rest += [f'obtain ⟨p{slot}, hq{slot}⟩ : ∃ x : BitVec {ADDRESS_BITS}, (ρ .ptr {slot}).addr = x := ⟨_, rfl⟩',
                     f'simp only [hq{slot}] at hp ⊢',
                     f'clear hq{slot}']
        elif sort == 'bv':
            rest += [f'obtain ⟨x{slot}_{bits}, hx{slot}_{bits}⟩ : ∃ x : BitVec {bits}, ρ (.bv {bits}) {slot} = x := ⟨_, rfl⟩',
                     f'simp only [hx{slot}_{bits}] at hp ⊢',
                     f'clear hx{slot}_{bits}']
        elif sort == 'bool':
            rest += [f'obtain ⟨b{slot}, hb{slot}⟩ : ∃ x : Bool, ρ .bool {slot} = x := ⟨_, rfl⟩',
                     f'simp only [hb{slot}] at hp ⊢',
                     f'clear hb{slot}']
    # The terms keep abbreviation types (PTy.Value, Address); bv_decide matches
    # BitVec syntactically, so unfold them first.
    rest.append('dsimp only [PTy.Value, Ty.Value, PTy.erase, Address, Byte] at *')
    rest.append(f'bv_decide (config := {{ timeout := {BV_DECIDE_TIMEOUT} }})')
    lines = [f'namespace F{index}', *defs,
             f'def lhs := {names[0]}', f'def rhs := {names[1]}', f'def premise := {names[2]}',
             f'replay_firing {index} in',
             'theorem holds : Term.ObsEquiv (fun ρ => premise.eval ρ = true) lhs rhs := by',
             f'  {steps[0]}', *(f'  all_goals try {s}' for s in steps[1:]),
             # A step may close the goal (simp can decide it) or find nothing
             # to rewrite; bv_decide, applied to whatever goal remains, decides.
             *(f'  all_goals try {s}' for s in rest[:-1]), f'  all_goals {rest[-1]}',
             f'end F{index}', '']
    return '\n'.join(lines), None


def proved_premise(firing):
    """The premise a firing is proved under: the exported premise, and with
    LAYOUT the layout facts of its segments (with_layouts)."""
    premise = firing['premise']
    if 'LAYOUT' in firing.get('premises', []):
        premise = with_layouts(premise, (firing['lhs'], firing['rhs'], premise))
    return premise


def layout_fact(name, addr):
    """View.layoutFact over the twin of segment `name`: addr(obj.k) = a. The
    emitter erases the segment node to the twin's var, so the Lean term is
    `.eq (.addr (.var .ptr k)) (.bv a)`, the term of View.layoutFact."""
    n = ADDRESS_BITS
    a = hex(addr) if addr >= 65535 else str(addr)  # the export's numeral form
    seg = {'op': 'segment', 'sort': 'ptr', 'bits': n, 'name': name, 'addr': a}
    return {'op': 'eq', 'sort': 'bool', 'args': [
        {'op': 'addr', 'sort': 'bv', 'bits': n, 'args': [seg]},
        {'op': 'bv', 'sort': 'bv', 'bits': n, 'value': a}]}


def with_layouts(premise, terms):
    """A firing that names LAYOUT is stated under the layout facts of the
    segments its terms mention, conjoined to its premise (the twins are free
    otherwise: a firing without LAYOUT holds at every base value)."""
    segments = collect_segments(list(terms), ADDRESS_BITS)
    if not segments: raise ValueError('a LAYOUT firing without a segment')
    facts = [layout_fact(k, a) for k, a in segments.items()]
    return {'op': 'and', 'sort': 'bool', 'args': [premise, *facts]}


CONTROL_BASE = 100000  # Lean indices of the negative controls
PREMISE_BASE = 200000  # Lean indices of the premise satisfiability checks
TRUE_TERM = {'op': 'bool', 'sort': 'bool', 'value': True}
FALSE_TERM = {'op': 'bool', 'sort': 'bool', 'value': False}


def premise_check(i, f):
    """The satisfiability check of firing i's premise, the one it is proved under
    (proved_premise: with LAYOUT, the layout facts too): `premise = false` as a
    firing, (text, reason) from firing_lean; None for a premise `true`."""
    premise = proved_premise(f)
    if premise == TRUE_TERM: return None
    return firing_lean(PREMISE_BASE + i, {'lhs': premise, 'rhs': FALSE_TERM, 'premise': TRUE_TERM})


def perturb(t):
    """A term of the same sort as t that differs from it when the fresh
    variable `control.k` is nonzero: the negative control's right-hand side.
    The free variable keeps bv_decide's normalizer from refuting the control
    without a SAT call, so a refutation comes with an assignment."""
    n = ADDRESS_BITS
    k = lambda w: {'op': 'var', 'sort': 'bv', 'bits': w, 'name': f'control.k{w}'}
    add = lambda a, b, w: {'op': 'add', 'sort': 'bv', 'bits': w, 'args': [a, b]}
    if t['sort'] == 'bv':
        return add(t, k(t['bits']), t['bits'])
    if t['sort'] == 'bool':
        c = {'op': 'var', 'sort': 'bool', 'name': 'control.b'}
        return {'op': 'ite', 'sort': 'bool', 'args': [c, {'op': 'not', 'sort': 'bool', 'args': [t]}, t]}
    if t['sort'] == 'ptr':
        bits = {'op': 'toBits', 'sort': 'bv', 'bits': n, 'args': [t]}
        return {'op': 'fromBits', 'sort': 'ptr', 'bits': n, 'args': [add(bits, k(n), n)]}
    if t['sort'] == 'memory':
        p0 = {'op': 'fromBits', 'sort': 'ptr', 'bits': n,
              'args': [{'op': 'bv', 'sort': 'bv', 'bits': n, 'value': '0'}]}
        old = {'op': 'select', 'sort': 'bv', 'bits': 8, 'args': [t, p0]}
        return {'op': 'store', 'sort': 'memory', 'args': [t, p0, add(old, k(8), 8)]}
    raise ValueError('unknown sort')


def prelude():
    text = (HERE / 'Prelude.lean').read_text()
    body = [l for l in text.splitlines() if not l.startswith('import ')]
    return '\n'.join(['import SeaM.Pointer.Syntax', 'import Std.Tactic.BVDecide', 'import Lean', *body,
                      'open SeaM SeaM.Pointer', 'set_option maxRecDepth 100000',
                      'set_option maxHeartbeats 0', 'set_option Elab.async false',
                      'set_option linter.unusedSimpArgs false', ''])


RESULT = re.compile(r'^REPLAY (\{.*\})$')


def parse_results(stdout):
    """The JSON records that `replay_firing` prints, keyed by firing index."""
    out = {}
    for line in stdout.splitlines():
        m = RESULT.match(line)
        if not m: continue
        r = json.loads(m[1])
        if type(r.get('index')) is not int or r['index'] in out: raise ValueError('bad replay record')
        if r.get('status') not in ('proved', 'error'): raise ValueError('bad replay status')
        out[r['index']] = r
    return out


TRUSTED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
# bv_decide checks its LRAT certificate by native evaluation; Lean records that
# as one auxiliary axiom per call (trusted by owner decision).
def native_axiom(index):
    """The auxiliary axioms of firing `index`'s own bv_decide calls."""
    return re.compile(rf'F{index}\.holds\._native\.bv_decide\.ax_[0-9]+')


def classify(record):
    """Final status and detail of one Lean record."""
    if record['status'] == 'proved':
        native = native_axiom(record['index'])
        extra = {a for a in record['axioms'] if a not in TRUSTED_AXIOMS and not native.fullmatch(a)}
        if extra: return 'failed', f'unexpected axioms {sorted(extra)}'
        return 'proved', ''
    text = '\n'.join(record['errors'])
    if 'potentially spurious counterexample' in text: return 'inconclusive', text
    if 'found a counterexample' in text: return 'counterexample', text
    return 'failed', text


def run_lean(path):
    t0 = time.monotonic()
    p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, text=True,
                       capture_output=True, timeout=LEAN_TIMEOUT)
    return p, time.monotonic() - t0


def replay(binary, programs, lanes, work, only=None):
    work.mkdir(parents=True, exist_ok=True)
    rows, refusals, control_rows = [], [], []
    for program in programs:
        for lane in lanes:
            data, refused = export(binary, program, lane)
            tag = f'{program.stem}.{lane}'
            if refused:
                refusals.append({'program': program.stem, 'lane': lane, 'reason': refused}); continue
            chunks, pending = [prelude()], {}
            for i, f in enumerate(data['firings']):
                if only is not None and i not in only: continue
                row = {'program': program.stem, 'lane': lane, 'id': f['id'], 'rules': f['rules'],
                       'premises': f.get('premises', []), 'op': f.get('op'),
                       'sort': f.get('lhs', {}).get('sort'), 'ms': None, 'detail': ''}
                rows.append(row)
                if 'unexpressible' in f:
                    row.update(status='unexpressible', detail=f['unexpressible']); continue
                text, reason = firing_lean(i, f)
                if reason:
                    row.update(status='skipped', detail=reason); continue
                chunks.append(text); pending[i] = row
            # Negative controls: the first replayed firing of each sort, with
            # its right-hand side perturbed and a true premise, must give a
            # counterexample. Otherwise the replay could not tell.
            controls, sorts = {}, set()
            for i, row in pending.items():
                f = data['firings'][i]
                if row['sort'] in sorts: continue
                sorts.add(row['sort'])
                text, reason = firing_lean(CONTROL_BASE + i, dict(f, rhs=perturb(f['lhs']),
                    premise={'op': 'bool', 'sort': 'bool', 'value': True}))
                if reason: raise RuntimeError(f'control not expressible: {reason}')
                chunks.append(text)
                controls[CONTROL_BASE + i] = {'program': program.stem, 'lane': lane, 'id': f['id'],
                                              'sort': row['sort']}
            # A firing proved under an unsatisfiable premise says nothing. For
            # each premise other than `true`, try to prove that it never holds:
            # a counterexample shows it satisfiable; a proof marks the firing
            # `vacuous`. The premise checked is the one proved
            # (proved_premise: with LAYOUT, the layout facts too).
            premise_checks = {}
            for i in pending:
                check = premise_check(i, data['firings'][i])
                if check is None: continue
                text, reason = check
                if reason: raise RuntimeError(f'premise check not expressible: {reason}')
                chunks.append(text); premise_checks[PREMISE_BASE + i] = i
            if not pending: continue
            path = work / f'{tag}.lean'
            path.write_text('\n'.join(chunks))
            p, secs = run_lean(path)
            (work / f'{tag}.out').write_text(p.stdout + p.stderr)
            records = parse_results(p.stdout)
            for i, row in pending.items():
                if i not in records:
                    row.update(status='failed', detail=f'no Lean record (exit {p.returncode})'); continue
                status, detail = classify(records[i])
                row.update(status=status, detail=detail, ms=records[i]['ms'],
                           sat=any(native_axiom(i).fullmatch(a) for a in records[i]['axioms']))
            for j, i in premise_checks.items():
                row = pending[i]
                check = classify(records[j])[0] if j in records else 'failed'
                row['premise_check'] = check
                if row['status'] == 'proved' and check == 'proved':
                    row.update(status='vacuous', detail='the premise is unsatisfiable')
                elif row['status'] == 'proved' and check != 'counterexample':
                    row.update(status='failed', detail=f'premise satisfiability check: {check}')
            for i, c in controls.items():
                c['status'] = classify(records[i])[0] if i in records else 'failed'
                control_rows.append(c)
            print(f'{tag}: {len(pending)} firings, {secs:.1f}s, '
                  f'{dict(Counter(r["status"] for r in pending.values()))}', flush=True)
    return rows, refusals, control_rows


def summarize(rows, refusals, controls=()):
    status = Counter(r['status'] for r in rows)
    # rules is in the rewriter's counter order, so the primary rule is not
    # reliably rules[0]: a firing counts for every label it lists.
    labels = defaultdict(Counter)
    for r in rows:
        for label in dict.fromkeys(r['rules']): labels[label][r['status']] += 1
    times = [r['ms'] for r in rows if r['status'] == 'proved' and r['ms'] is not None]
    return {
        'firings': len(rows), 'status': dict(sorted(status.items())),
        # Per label in any firing's `rules` list: the statuses of those firings.
        'labels_in_rules': {k: dict(sorted(v.items())) for k, v in sorted(labels.items())},
        # Labels that appear only in proved firings (attributed over `rules`).
        'labels_in_rules_only_proved_firings': sorted(k for k, v in labels.items() if set(v) == {'proved'}),
        'proved_ms': {'median': statistics.median(times), 'max': max(times),
                      'total': sum(times)} if times else None,
        'premise_firings': dict(sorted(Counter(
            (','.join(r['premises']) or 'none') + ':' + r['status'] for r in rows).items())),
        'export_refusals': refusals,
        'controls': dict(sorted(Counter(f"{c['sort']}:{c['status']}" for c in controls).items())),
        'controls_not_refuted': [c for c in controls if c['status'] != 'counterexample'],
        'not_proved': [{k: r[k] for k in ('program', 'lane', 'id', 'rules', 'premises', 'status', 'detail')}
                       for r in rows if r['status'] != 'proved'],
    }


def lean_commit():
    p = subprocess.run(['lake', 'env', 'lean', '--githash'], cwd=ROOT, text=True, capture_output=True)
    return p.stdout.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--build', type=Path, default=ROOT.parent / 'sea-mlir-conf/build-release')
    ap.add_argument('--sea', type=Path, default=None, help='sea-mlir checkout (for its revision)')
    ap.add_argument('--work', type=Path, default=ROOT / 'm3/results')
    ap.add_argument('--program', action='append', help='program stem (default: all)')
    ap.add_argument('--lane', action='append', choices=LANES + OPTIONAL_LANES,
                    help=f'default: {", ".join(LANES)}')
    ap.add_argument('--firing', type=int, action='append', help='firing index (debugging)')
    ap.add_argument('--evidence', type=Path, default=None, help='write the summary here')
    ap.add_argument('--note', default=None, help='recorded in the summary (e.g. the provenance of the exporter)')
    a = ap.parse_args()
    binary = (a.build / 'bin/sea-seam-export').resolve()
    programs = [p for p in PROGRAMS if not a.program or p.stem in a.program]
    if a.program and len(programs) != len(set(a.program)): raise SystemExit('unknown program')
    t0 = time.monotonic()
    rows, refusals, controls = replay(binary, programs, a.lane or LANES, a.work,
                            set(a.firing) if a.firing else None)
    summary = summarize(rows, refusals, controls)
    sea = a.sea or a.build.parent
    rev = subprocess.run(['git', '-C', str(sea), 'rev-parse', 'HEAD'], text=True,
                         capture_output=True).stdout.strip()
    summary['meta'] = {
        'sea_mlir': rev, 'sea_mlir_branch': subprocess.run(
            ['git', '-C', str(sea), 'rev-parse', '--abbrev-ref', 'HEAD'], text=True,
            capture_output=True).stdout.strip(),
        'exporter_sha256': sha256(binary), 'lean': lean_commit(),
        **lean_identity(ROOT),
        'address_bits': ADDRESS_BITS, 'lanes': list(a.lane or LANES),
        'programs': {p.stem: sha256(p) for p in programs}, 'prelude_sha256': sha256(HERE / 'Prelude.lean'),
        'wall_seconds': round(time.monotonic() - t0, 1)}
    if a.note: summary['meta']['note'] = a.note
    (a.work / 'rows.json').write_text(json.dumps(rows, indent=1))
    (a.work / 'summary.json').write_text(json.dumps(summary, indent=1, sort_keys=True))
    if a.evidence:
        a.evidence.parent.mkdir(parents=True, exist_ok=True)
        a.evidence.write_text(json.dumps(summary, indent=1, sort_keys=True) + '\n')
    print(json.dumps({'firings': summary['firings'], 'status': summary['status'],
                      'proved_ms': summary['proved_ms'], 'controls': summary['controls']}))
    # Fail closed: any firing that is neither proved nor unexpressible (the
    # export's own gap), and any control that was not refuted, fails the run.
    bad = (sum(n for k, n in summary['status'].items() if k not in ('proved', 'unexpressible'))
           + len(summary['controls_not_refuted']))
    raise SystemExit(1 if bad else 0)


if __name__ == '__main__':
    main()
