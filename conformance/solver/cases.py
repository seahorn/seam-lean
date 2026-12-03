# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Cases of the solver lane and their three renderings.

A case is one Target constructor applied to literal operands:
`{'op', 'widths', 'args'}`. From it this module renders

* a closed Lean `Target` term, evaluated with `Target.eval`;
* a sea-expr-eval line, when the tool has the operation: sea-mlir builds
  it as an `Expr`, asserts it equal to a fresh constant, and reads the value
  from the solver's model (the C++ Expr -> solver path);
* an SMT-LIB term, evaluated by the pinned z3 with `(simplify ...)`, as
  sea-mlir's utils/check-semantics.py does.

All three print unsigned values; a Bool result counts as 0 or 1. `OPS` is
the whole mapping, one row per Target constructor.

Operands range over all values at widths 1 to 4 (all legal slices for
extract, all width splits of at most 8 bits for concat). At 8, 32 and 64
bits they range over edge values (0, 1, 2^w-1, 2^(w-1), 2^(w-1)-1) and a few
seeded random values. Boolean operators range over all Bool operands.

Conventions (the controls in `MUTATIONS` break the first two):

* Lean `extract start len v` is `v.extractLsb' start len`: `len` bits from
  bit `start`, counted from the least significant bit. That is
  sea-expr-eval `extract <w> <start> <len> <v>` and SMT-LIB
  `((_ extract start+len-1 start) v)`. Lean also accepts slices that run past
  the top bit (they read zeros) and `len = 0`; the other two reject both, so
  the cases cover legal slices only.
* Lean `concat a b` puts `a` above `b`, as do `concat <wa> <wb> <a> <b>` and
  SMT-LIB `(concat a b)`.
* Lean `zext k v` and `sext k v` widen a w-bit `v` by `k` bits: sea-expr-eval
  `zext <w> <w+k> <v>` and SMT-LIB `((_ zero_extend k) v)` (sign alike).
* The division, remainder and shift operators follow SMT-LIB on every input.
  Their cases include a zero divisor, `INT_MIN / -1` (`2^(w-1)` and `2^w-1`
  are edge values) and, at the exhaustive widths, every shift amount at or
  above the width.
* sea-expr-eval has no Boolean connectives, so the Boolean operators have no
  tool line; z3 is their only oracle.
* The multiplication predicates `umulNoOverflow`, `smulNoOverflow` and
  `smulNoUnderflow` are z3's `bvumul_noovfl`, `bvsmul_noovfl` and
  `bvsmul_noudfl`. sea-expr-eval builds them only inside sea-mlir's encodings
  of `sea.umulo` and `sea.smulo` (`mulo u|s`, include/sea/Expr/ExprOverflow.hh:
  17-22 at sea-mlir 0997b89), so each predicate alone has z3 as its only
  oracle, and the rows `umulo` and `smulo` check the encodings, rendered in
  Lean as `boolNot` over the predicates, against both oracles (SMT-LIB
  `bvumulo`, `bvsmulo`). An encoding row credits no constructor (`credits`):
  its inner constructors keep the oracles of their own rows. Their cases include `0`, `max * max` and
  `INT_MIN * -1` (edge values `2^w-1` and `2^(w-1)`).
"""
import hashlib
import random
import re

WIDTHS = (1, 2, 3, 4)          # exhaustive widths
EDGE_WIDTHS = (8, 32, 64)      # edge-sample widths
CONCAT_TOTAL = 8               # exhaustive concat: hi + lo <= 8
SEED = 20261115
RANDOM_PER_WIDTH = 3

# Target constructor -> (shape, sea-expr-eval head or None, SMT-LIB operator).
# Shapes: bv2 (two w-bit operands, w-bit result), cmp2 (two w-bit operands,
# Bool result), ext (a w-bit operand widened by k bits; widths [w, k]), ite,
# extract, concat, bool1 and bool2 (Bool operands), and mulo (two w-bit
# operands, Bool result: sea-mlir's encoding of an overflow flag, a Lean term
# over several constructors; the row is named after the sea dialect operation).
OPS = {
    'add': ('bv2', 'bin bvadd', 'bvadd'),
    'sub': ('bv2', 'bin bvsub', 'bvsub'),
    'mul': ('bv2', 'bin bvmul', 'bvmul'),
    'bvAnd': ('bv2', 'bin bvand', 'bvand'),
    'bvOr': ('bv2', 'bin bvor', 'bvor'),
    'bvXor': ('bv2', 'bin bvxor', 'bvxor'),
    'udiv': ('bv2', 'bin bvudiv', 'bvudiv'),
    'sdiv': ('bv2', 'bin bvsdiv', 'bvsdiv'),
    'urem': ('bv2', 'bin bvurem', 'bvurem'),
    'srem': ('bv2', 'bin bvsrem', 'bvsrem'),
    'shl': ('bv2', 'bin bvshl', 'bvshl'),
    'lshr': ('bv2', 'bin bvlshr', 'bvlshr'),
    'ashr': ('bv2', 'bin bvashr', 'bvashr'),
    'zext': ('ext', 'zext', 'zero_extend'),
    'sext': ('ext', 'sext', 'sign_extend'),
    'eq': ('cmp2', 'cmp =', '='),
    'ne': ('cmp2', 'cmp distinct', 'distinct'),
    'ult': ('cmp2', 'cmp bvult', 'bvult'),
    'ule': ('cmp2', 'cmp bvule', 'bvule'),
    'ugt': ('cmp2', 'cmp bvugt', 'bvugt'),
    'uge': ('cmp2', 'cmp bvuge', 'bvuge'),
    'slt': ('cmp2', 'cmp bvslt', 'bvslt'),
    'sle': ('cmp2', 'cmp bvsle', 'bvsle'),
    'sgt': ('cmp2', 'cmp bvsgt', 'bvsgt'),
    'sge': ('cmp2', 'cmp bvsge', 'bvsge'),
    'umulNoOverflow': ('cmp2', None, 'bvumul_noovfl'),
    'smulNoOverflow': ('cmp2', None, 'bvsmul_noovfl'),
    'smulNoUnderflow': ('cmp2', None, 'bvsmul_noudfl'),
    'umulo': ('mulo', 'mulo u', 'bvumulo'),
    'smulo': ('mulo', 'mulo s', 'bvsmulo'),
    'ite': ('ite', 'ite', 'ite'),
    'extract': ('extract', 'extract', 'extract'),
    'concat': ('concat', 'concat', 'concat'),
    'boolNot': ('bool1', None, 'not'),
    'boolAnd': ('bool2', None, 'and'),
    'boolOr': ('bool2', None, 'or'),
    'boolImpl': ('bool2', None, '=>'),
    'boolEq': ('bool2', None, '='),
    'boolNe': ('bool2', None, 'distinct'),
}

ORACLES = ('sea-expr-eval', 'z3')

# Controls: deliberately wrong conventions on the tool and SMT-LIB side,
# which the comparison must reject.
MUTATIONS = {
    'extract-msb-first': 'extract',   # bit positions counted from the top bit
    'concat-swapped': 'concat',       # the first operand placed below the second
}


def edge_values(w, rng):
    vals = [0, 1, 2 ** w - 1, 2 ** (w - 1), 2 ** (w - 1) - 1]
    vals += [rng.randrange(2 ** w) for _ in range(RANDOM_PER_WIDTH)]
    return sorted(set(vals))


def oracles(op):
    return [o for o in ORACLES if o != 'sea-expr-eval' or OPS[op][1] is not None]


# ---- renderings

def lean_term(c):
    op, ws, xs = c['op'], c['widths'], c['args']
    shape = OPS[op][0]

    def bv(v, w):
        return f'(.bv {v}#{w})'

    def b(v):
        return '(.bool true)' if v else '(.bool false)'
    if shape in ('bv2', 'cmp2'):
        t = f'(.{op} {bv(xs[0], ws[0])} {bv(xs[1], ws[0])})'
    elif shape == 'mulo':
        a, b_ = bv(xs[0], ws[0]), bv(xs[1], ws[0])
        if op == 'umulo':
            t = f'(.boolNot (.umulNoOverflow {a} {b_}))'
        else:
            t = f'(.boolNot (.boolAnd (.smulNoOverflow {a} {b_}) (.smulNoUnderflow {a} {b_})))'
    elif shape == 'ite':
        t = f'(.ite {b(xs[0])} {bv(xs[1], ws[0])} {bv(xs[2], ws[0])})'
    elif shape == 'ext':
        t = f'(.{op} {ws[1]} {bv(xs[0], ws[0])})'
    elif shape == 'extract':
        t = f'(.extract {ws[1]} {ws[2]} {bv(xs[0], ws[0])})'
    elif shape == 'concat':
        t = f'(.concat {bv(xs[0], ws[0])} {bv(xs[1], ws[1])})'
    else:
        t = f'(.{op} ' + ' '.join(b(x) for x in xs) + ')'
    return f'bn {t}' if result_is_bool(op) else f'bvn {t}'


def result_is_bool(op):
    return OPS[op][0] in ('cmp2', 'mulo', 'bool1', 'bool2')


def tool_line(c, mutation=None):
    op, ws, xs = c['op'], c['widths'], c['args']
    shape, head, _ = OPS[op]
    if head is None:
        return None
    if shape in ('bv2', 'cmp2', 'mulo'):
        return f'{head} {ws[0]} {xs[0]} {xs[1]}'
    if shape == 'ext':
        return f'{head} {ws[0]} {ws[0] + ws[1]} {xs[0]}'
    if shape == 'ite':
        return f'ite {ws[0]} {xs[0]} {xs[1]} {xs[2]}'
    if shape == 'extract':
        w, start, length = ws
        low = w - start - length if mutation == 'extract-msb-first' else start
        return f'extract {w} {low} {length} {xs[0]}'
    if shape == 'concat':
        if mutation == 'concat-swapped':
            return f'concat {ws[1]} {ws[0]} {xs[1]} {xs[0]}'
        return f'concat {ws[0]} {ws[1]} {xs[0]} {xs[1]}'
    raise ValueError(f'no tool line for {op}')


def smt_term(c, mutation=None):
    op, ws, xs = c['op'], c['widths'], c['args']
    shape, _, smt = OPS[op]

    def bv(v, w):
        return f'(_ bv{v} {w})'

    def b(v):
        return 'true' if v else 'false'
    if shape in ('bv2', 'cmp2', 'mulo'):
        return f'({smt} {bv(xs[0], ws[0])} {bv(xs[1], ws[0])})'
    if shape == 'ext':
        return f'((_ {smt} {ws[1]}) {bv(xs[0], ws[0])})'
    if shape == 'ite':
        return f'(ite {b(xs[0])} {bv(xs[1], ws[0])} {bv(xs[2], ws[0])})'
    if shape == 'extract':
        w, start, length = ws
        low = w - start - length if mutation == 'extract-msb-first' else start
        return f'((_ extract {low + length - 1} {low}) {bv(xs[0], w)})'
    if shape == 'concat':
        a, b_ = bv(xs[0], ws[0]), bv(xs[1], ws[1])
        return f'(concat {b_} {a})' if mutation == 'concat-swapped' else f'(concat {a} {b_})'
    return f'({smt} ' + ' '.join(b(x) for x in xs) + ')'


# ---- enumeration

def mk(op, widths, args):
    return {'op': op, 'widths': list(widths), 'args': list(args)}


def extract_slices(w):
    """Legal (start, len) pairs: all at widths up to 8, a spread at wider ones."""
    if w <= 8:
        return [(s, n) for n in range(1, w + 1) for s in range(0, w - n + 1)]
    out = set()
    for n in sorted({1, 8, w // 2, w - 1, w}):
        for s in (0, 1, (w - n) // 2, w - n - 1, w - n):
            if 0 <= s <= w - n:
                out.add((s, n))
    return sorted(out, key=lambda p: (p[1], p[0]))


def ext_amounts(w):
    """Extension amounts k: 1 to 4 at the exhaustive widths, 1, 8 and w above.
    k = 0 is legal SMT-LIB and Lean (the operand itself), but sea-mlir's Expr
    extensions widen strictly: sea-expr-eval aborts on an equal-width one."""
    return list(range(1, 5)) if w <= 4 else sorted({1, 8, w})


def generate(only=None):
    """All cases, in a fixed order (`only`: the cases of one operator)."""
    rng = random.Random(SEED)
    edges = {w: edge_values(w, rng) for w in EDGE_WIDTHS}
    sets = [(w, range(2 ** w)) for w in WIDTHS] + [(w, edges[w]) for w in EDGE_WIDTHS]
    out = []
    for op, (shape, _, _) in OPS.items():
        if shape in ('bv2', 'cmp2', 'mulo'):
            cs = [mk(op, [w], [a, b]) for w, vs in sets for a in vs for b in vs]
        elif shape == 'ext':
            cs = [mk(op, [w, k], [a]) for w, vs in sets for k in ext_amounts(w) for a in vs]
        elif shape == 'ite':
            cs = [mk(op, [w], [c, a, b]) for w, vs in sets for c in (0, 1) for a in vs for b in vs]
        elif shape == 'extract':
            cs = [mk(op, [w, s, n], [a]) for w, vs in sets for s, n in extract_slices(w) for a in vs]
        elif shape == 'concat':
            cs = [mk(op, [hi, lo], [a, b]) for hi in range(1, CONCAT_TOTAL)
                  for lo in range(1, CONCAT_TOTAL - hi + 1)
                  for a in range(2 ** hi) for b in range(2 ** lo)]
            for w in EDGE_WIDTHS:
                for hi in sorted({1, w // 2, w - 1}):
                    lo = w - hi
                    avals, bvals = edge_values(hi, rng), edge_values(lo, rng)
                    cs += [mk(op, [hi, lo], [a, b]) for a in avals for b in bvals]
        elif shape == 'bool1':
            cs = [mk(op, [], [a]) for a in (0, 1)]
        else:
            cs = [mk(op, [], [a, b]) for a in (0, 1) for b in (0, 1)]
        if only is None or only == op:
            out += cs
    return out


def cases_digest(cases):
    """sha256 over the three renderings of every case, in order."""
    h = hashlib.sha256()
    for c in cases:
        h.update(f'{lean_term(c)}\n{tool_line(c) or ""}\n{smt_term(c)}\n'.encode())
    return h.hexdigest()


def case_width(c):
    """The width a case is counted under: operand width, concat total, 1 for Bool."""
    shape = OPS[c['op']][0]
    if shape == 'concat':
        return c['widths'][0] + c['widths'][1]
    return c['widths'][0] if c['widths'] else 1


def lean_constructors(term):
    """Target constructors written in a Lean case term."""
    return sorted({f'SeaM.Target.{m}' for m in re.findall(r'\(\.(\w+)', term)})


def constructor(op):
    """The Target constructor a row checks; a mulo row checks an encoding
    (its Lean constructors are listed in `lean_constructors`)."""
    return None if OPS[op][0] == 'mulo' else f'SeaM.Target.{op}'


def credits(op, ctors):
    """The constructors a passing row credits, with its oracles: those of its
    terms, except for a mulo row, which checks an encoding and credits
    nothing. Its inner constructors (boolNot, boolAnd and the predicates)
    are credited by their own rows only, so sea-expr-eval, which builds the
    predicates only inside the encodings, does not credit them."""
    return [] if OPS[op][0] == 'mulo' else sorted(ctors)


def summarize(cases):
    """Per operator: its Target constructor, the Lean constructors of its
    terms, the constructors it credits, its oracles and the case count per
    width."""
    ops = {}
    for c in cases:
        e = ops.setdefault(c['op'], {'constructor': constructor(c['op']),
                                     'oracles': oracles(c['op']), 'cases': 0,
                                     'cases_by_width': {}, 'lean_constructors': set()})
        e['cases'] += 1
        w = str(case_width(c))
        e['cases_by_width'][w] = e['cases_by_width'].get(w, 0) + 1
        e['lean_constructors'] |= set(lean_constructors(lean_term(c)))
    for e in ops.values():
        e['lean_constructors'] = sorted(e['lean_constructors'])
    for op, e in ops.items():
        e['credits'] = credits(op, e['lean_constructors'])
        e['cases_by_width'] = dict(sorted(e['cases_by_width'].items(), key=lambda kv: int(kv[0])))
    return ops


# ---- batch files and outputs

LEAN_HEADER = """import SeaM.Core.Syntax
open SeaM

/-! Generated by conformance/solver/run.py. One closed Target term per case. -/

def ρ0 : Env 8 := fun s _ => match s with
  | .bool => false
  | .bv _ => 0
  | .memory => fun _ => 0

def bvn {w : Nat} (t : Target 8 (.bv w)) : Nat := (Target.eval ρ0 t).toNat
def bn (t : Target 8 .bool) : Nat := if Target.eval ρ0 t then 1 else 0
"""


def lean_program(cases, chunk=256):
    """A Lean program printing one value per case, in order."""
    parts, names = [LEAN_HEADER], []
    for k in range(0, len(cases), chunk):
        names.append(f'chunk{k // chunk}')
        body = ',\n  '.join(lean_term(c) for c in cases[k:k + chunk])
        parts.append(f'def {names[-1]} : Array Nat := #[\n  {body}]\n')
    parts.append('def main : IO Unit := do\n'
                 + ''.join(f'  for v in {n} do IO.println v\n' for n in names))
    return '\n'.join(parts)


def tool_input(cases, mutation=None):
    """sea-expr-eval input for the cases that have a tool line."""
    return ''.join(tool_line(c, mutation) + '\n' for c in cases if OPS[c['op']][1] is not None)


def smt_input(cases, mutation=None):
    return ''.join(f'(simplify {smt_term(c, mutation)})\n' for c in cases)


def parse_values(text, count, who):
    vals = text.split()
    if len(vals) != count:
        raise ValueError(f'{who} printed {len(vals)} values for {count} cases')
    if not all(re.fullmatch(r'0|[1-9][0-9]*', v) for v in vals):
        raise ValueError(f'{who} printed a value that is not an unsigned decimal')
    return [int(v) for v in vals]


def parse_z3(text, count):
    """z3 `(simplify ...)` results: true, false, #b... or #x... numerals."""
    out = []
    for tok in text.split():
        if tok in ('true', 'false'):
            out.append(int(tok == 'true'))
        elif re.fullmatch(r'#b[01]+', tok):
            out.append(int(tok[2:], 2))
        elif re.fullmatch(r'#x[0-9a-fA-F]+', tok):
            out.append(int(tok[2:], 16))
        else:
            raise ValueError(f'unexpected z3 output {tok!r}')
    if len(out) != count:
        raise ValueError(f'z3 printed {len(out)} values for {count} cases')
    return out


def spread_tool(cases, values):
    """Tool values aligned with all cases (None where the tool has no line)."""
    it = iter(values)
    out = []
    for c in cases:
        if OPS[c['op']][1] is None:
            out.append(None)
            continue
        v = next(it, None)
        if v is None:
            raise ValueError('fewer tool values than tool lines')
        out.append(v)
    if next(it, None) is not None:
        raise ValueError('more tool values than tool lines')
    return out


def mismatches(cases, lean, tool, z3):
    """Cases where an oracle disagrees with Lean, with all values."""
    if not (len(cases) == len(lean) == len(tool) == len(z3)):
        raise ValueError('case and value counts differ')
    return [dict(c, lean=x, tool=t, z3=z) for c, x, t, z in zip(cases, lean, tool, z3)
            if x != z or (t is not None and x != t)]
