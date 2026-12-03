# Solver lane

The solver lane checks `SeaM.Target.eval` on the bit-vector and Boolean
Target constructors. Each case applies one constructor to literal operands;
the `umulo` and `smulo` cases apply sea-mlir's encodings of the overflow flags,
`boolNot` over the multiplication predicates.
`cases.py` renders the case three ways, and `run.py` evaluates all cases of a
rendering in one call:

| Evaluator | Rendering | What it exercises |
|-----------|-----------|-------------------|
| Lean | closed `Target` term, printed by `Target.eval` | the formal semantics |
| sea-expr-eval (sea-mlir `tools/sea-expr-eval`) | one input line | sea-mlir builds the term as an `Expr`, asserts it equal to a fresh constant, and z3 returns the value in a model |
| z3 | SMT-LIB term under `(simplify ...)` | z3's own bit-vector and Boolean semantics, as in sea-mlir's `utils/check-semantics.py` |

A case passes when both oracles that apply to it agree with Lean. Any
disagreement fails the run and prints the case in all three renderings.

Run it from the Lean checkout, given a sea-mlir build that contains
`bin/sea-expr-eval` (`ninja sea-expr-eval`):

```sh
just solver-conformance --sea ../sea-mlir-conf --build ../sea-mlir-conf/build-release
```

The z3 binary is `SEA_Z3` from the build's CMake cache, the z3 that sea-mlir
was configured with. The run first runs `lake build SeaM.Core.Syntax`, so it
evaluates the Lean modules of the recorded commit. It takes about 20 seconds,
mostly in Lean. It is
not part of `just check`. Commit the Lean inputs (`SeaM/`, `cases.py`,
`run.py`) first: the run refuses uncommitted inputs and records the commit.

## Cases

| Operators | Exhaustive | Edge samples |
|-----------|------------|--------------|
| `add sub mul udiv sdiv urem srem bvAnd bvOr bvXor shl lshr ashr eq ne ult ule ugt uge slt sle sgt sge` | all operand pairs at widths 1 to 4 | widths 8, 32, 64 |
| `umulNoOverflow smulNoOverflow smulNoUnderflow umulo smulo` | all operand pairs at widths 1 to 4 | widths 8, 32, 64 |
| `zext sext` | every value at widths 1 to 4, widened by 1 to 4 bits | widths 8, 32, 64, widened by 1, 8 and the width |
| `ite` | both conditions, all operand pairs at widths 1 to 4 | widths 8, 32, 64 |
| `extract` | every legal slice of every value at widths 1 to 4 | every legal slice at 8; a spread of slices at 32, 64 |
| `concat` | every width split with total at most 8, all values | splits 1, w/2, w-1 of total 8, 32, 64 |
| `boolNot boolAnd boolOr boolImpl boolEq boolNe` | all Bool operands | none |

Edge values at width w are 0, 1, 2^w-1, 2^(w-1) and 2^(w-1)-1, plus three
random values from a fixed seed. So every width has a zero divisor and
`INT_MIN / -1` (`2^(w-1)` by `2^w-1`), and the exhaustive widths have every
shift amount at or above the width. The multiplication rows have `0`, `max * max`
and `INT_MIN * -1` at every width.

## Conventions

| Target | sea-expr-eval | SMT-LIB |
|--------|---------------|---------|
| `extract start len v` (`extractLsb'`: `len` bits from bit `start`, from the least significant end) | `extract w start len v` | `((_ extract start+len-1 start) v)` |
| `concat a b` (`a` in the high bits) | `concat wa wb a b` | `(concat a b)` |
| `ult ule ugt uge slt sle sgt sge` | `cmp bvult w a b` ... `cmp bvsge w a b` | `(bvult a b)` ... `(bvsge a b)` |
| `zext k v`, `sext k v` (widen a w-bit v by k bits) | `zext w w+k v`, `sext w w+k v` | `((_ zero_extend k) v)`, `((_ sign_extend k) v)` |
| `eq`, `ne` | `cmp =`, `cmp distinct` | `=`, `distinct` |
| `ite c a b` | `ite w c a b` (c is 0 or 1) | `(ite c a b)` |
| `add sub mul udiv sdiv urem srem bvAnd bvOr bvXor shl lshr ashr` | `bin bvadd` ... `bin bvashr` | `bvadd` ... `bvashr` |
| `boolNot boolAnd boolOr boolImpl boolEq boolNe` | none | `not and or => = distinct` |
| `umulNoOverflow smulNoOverflow smulNoUnderflow` | none | `bvumul_noovfl bvsmul_noovfl bvsmul_noudfl` |
| `umulo` (`boolNot (umulNoOverflow a b)`), `smulo` (`boolNot (boolAnd (smulNoOverflow a b) (smulNoUnderflow a b))`) | `mulo u`, `mulo s` | `bvumulo`, `bvsmulo` |

All evaluators print unsigned values; a Bool result counts as 0 or 1.

Two controls check that the comparison notices a wrong convention: extract
with bit positions counted from the most significant bit, and concat with
its operands swapped. Each control rewrites the sea-expr-eval lines and the
SMT-LIB terms, keeps the Lean values, and must be rejected by both oracles.
The unit tests (`test_cases.py`, in `just unit`) read all three renderings
back with independent reference evaluators. With `SEA_EXPR_EVAL` and
`SEA_Z3` set, they also run the controls through the real tools.

## Evidence

`evidence/summary.json` lists, per operator, its Target constructor, the
oracles that checked it, the case count per width, and the Lean constructors
of its terms. It also records the control results. `evidence/manifest.json`
records the sea-mlir revision, the hashes of sea-expr-eval, z3 and the linked
z3 library, the z3 version, the compiler, the host, the Lean commit and
version, and the wall times.

`just conformance-coverage` credits the constructors each passing operator
lists in `credits` (the Lean constructors of its terms; none for `umulo` and
`smulo`), with its oracles. It regenerates the cases and fails if the
summary no longer matches them: the summary records a sha256 digest over the
three renderings of every case (`cases_sha256`), so any change to a
rendering in `cases.py` needs a new run.

## Limits

* sea-expr-eval has no Boolean connectives. z3 on SMT-LIB text is the only
  oracle for the six Boolean operators, so the C++ path does not check them
  alone; it checks `boolNot` and `boolAnd` only inside the `umulo` and `smulo`
  encodings.
* sea-expr-eval builds the multiplication predicates only inside sea-mlir's
  encodings of `sea.umulo` and `sea.smulo` (`mulo u|s`). Each predicate alone
  has z3 as its only oracle; the C++ path checks the two signed predicates
  only through their conjunction. A row that checks an encoding credits no
  constructor (`credits` in the summary is empty), so the coverage gate
  credits `boolNot`, `boolAnd` and the three predicates with z3 only, from
  their own rows.
* sea-expr-eval and the SMT-LIB oracle use the same z3 (the manifest records
  the library and the binary). They are not independent of how z3 evaluates
  closed terms; they differ in the path to z3 (sea-mlir's `Expr` marshalling
  and model reading, against SMT-LIB text).
* A non-z3 oracle is possible: sea-expr-eval takes `--solver=yices` or
  `--solver=bitwuzla` in a sea-mlir build that enables them. This lane does
  not use one.
* Extensions widen by at least one bit. sea-mlir's `Expr` extensions widen
  strictly (sea-expr-eval aborts on an equal-width one), so the lane has no
  case for `zext 0` or `sext 0`; `SeaMTest/Core/ScalarOps.lean` pins them.
* `ite` is checked at bit-vector sorts only; no case has a Bool-sorted `ite`.
  `Target.bool` is credited from the `ite` conditions and the Boolean
  operands. sea-expr-eval receives an `ite` condition as a 0/1 numeral.
* sea-expr-eval and the z3 oracle evaluate closed terms. They check each
  operation alone, not the terms production builds or how it simplifies them.
* Widths above 4 are sampled, not exhaustive.
* Lean `extract` also accepts slices past the top bit (they read zeros) and
  zero-length slices. The oracles reject both, so no case covers them.
* `Target.cast` changes only the Lean type index. The C++ `Expr` language has
  no counterpart, so it stays awaiting evidence.
* There is no memory: `constMem`, `select` and `store` await a lane with
  arrays.
