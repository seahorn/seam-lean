# Bitwise low-zero evidence

AND preserves every low zero bit supplied by either operand. OR and XOR
preserve the low zero bits shared by both operands. Thus AND takes the
maximum of the operand counts; OR and XOR take their minimum. The proofs
reduce bitwise operations modulo 2^k and use the operands' zero residues.
Counterexamples show why OR and XOR cannot use AND's maximum rule.

These implications extend the arithmetic evidence in TargetLowZero. Each
has a Target.HasLowZero counterpart that preserves the assumptions P.
Binary steps can be composed over n-ary operands; they do not specify a
recognizer or a traversal order. Production starts the AND count at zero
and the OR/XOR/ADD counts at w; multiplication starts at zero. These initial
counts and the binary implications give the production fold counts.

## Constant left shift

`Target.shiftLeftBy k x` is a view: multiplication by the w-bit value of
2^k. Its evaluator equals `x.eval ρ <<< k`. Shifting adds k to the low-zero
count, capped at w. Shifts of at least w yield zero, and shifting by zero
preserves the input. Literal folding and the unsigned bit-vector amount
interpretation have separate equations.

The amount k is the unsigned value of a source numeral. It is not masked
to the data width. Well-typed SMT shifts have matching operand widths; the
more general Lean amount lemma also permits different widths. This matters for over-width shifts, whose SMT bit-vector
meaning is zero. The view uses mathematical natural exponentiation; it is
not a proposal to construct enormous host integers in a production checker.
A future executable translator can select zero immediately when k ≥ w.

`masked_shift_refusal` illustrates the full argument on an arbitrary 8-bit
term x: `(x AND 252) << 1` cannot equal 6. The mask gives two low zero bits;
the shift gives three; 6 has a nonzero residue modulo 8. The proof composes
local evidence with Target.eq_low_zero, with no enumeration of x.

## Production correspondence and limits

Together with TargetLowZero, these theorems provide semantic implications
for every operator branch in `zeroLow` at sea-mlir 0870370
(include/sea/Expr/BvRules.hh): numeral, multiplication, addition, OR, XOR,
AND, conditional, and constant left shift. Returning zero for unsupported
terms or exhausted recursion depth is justified by LowZero.trivial.

This covers the logical ingredients, not the C++ algorithm. Numeral
scanning, count arithmetic, n-ary iteration, and exported evidence remain
outside the claim. No source AST or importer changes were made. There is
no new executable conformance result or checked production firing. General
variable shifts and right shifts remain outside this increment.

## Validation

The default `lake build` imports TargetLowZeroBits through SeaM.
The axiom gate covers 20 declarations.

Views support semantic certificates: the checker proves Equiv of translated
terms. No executable Lean rewrite algorithm consumes these translations.
If one later needs to distinguish shifts structurally from multiplication,
the shift should gain its own constructor at that boundary.

The solver-side view checks and additional zeroLow branch tests are in
sea-mlir 0870370 (`unittests/BvRules/BvRulesTest.cpp`). Those tests check 198 validity queries against
Z3 and Yices. This Lean increment did not rerun them and does not replace
the pending importer-conformance check. The production rule pin remains
0870370.
