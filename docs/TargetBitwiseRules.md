# Bitwise scalar normalization

Target now has binary bvAnd, bvOr and bvXor constructors with BitVec
AND/OR/XOR semantics. PositiveWidths checks both operands. These constructors
make the operator visible in a rule statement without expanding it into a
per-bit Boolean expression.

TargetBitwiseRules states the local equations and fixed right-fold list
equations for production bv.ac.and/or/xor at sea-mlir 0870370. The laws hold
for every bit width. Production's refusal at width zero is a strategy/type
boundary; it does not invalidate the more general mathematical equations.

## Units, absorbers and duplicates

| Operator | Empty fold / unit | Absorber | Duplicate step |
|---|---|---|---|
| AND | all ones | zero | x AND x becomes x |
| OR | zero | all ones | x OR x becomes x |
| XOR | zero | none | x XOR x becomes zero |

Each operator has associativity, commutativity, unit, literal-folding,
self-operation and congruence equations. Its list form has evaluation,
permutation, append, singleton, unit removal, adjacent literal folding and
duplicate/pair handling. AND/OR also have local and list absorber equations.

Permutation preserves multiplicity. Duplicate removal and XOR cancellation
are separate proved steps. xor_not_idempotent records why replacing XOR's
pair cancellation with AND/OR-style duplicate removal would be wrong.

## Production-shaped compositions

For each n-ary rule, flatten with the list append equation; move numerals or
equal operands together with a supplied permutation; fold literals or apply
the duplicate/pair theorem; remove the unit; order the remaining operands.
An AND zero or OR all-ones absorbs the list after permutation to the front.
Singleton results collapse to the operand; empty results are their units by
definition.

These are semantic ingredients for a certificate. No sorting algorithm,
duplicate detector, parser or certificate emitter is implemented here.
The previous add/mul certificate example demonstrates how to compose this
style of step with Target.Equiv congruence.

## Representation boundary

Only Target gains these constructors. Source Expr/RangeExpr/MapExpr/pointer
Term and the importers are unchanged; existing compilation continues to
produce its previous subset. There is no new executable conformance or checked
production firing. Connecting exported BAND/BOR/BXOR to these constructors
remains a separate translation/conformance obligation.

TargetLowZeroBits now proves low-zero divisibility implications and supplies
a constant-left-shift view. Logical and
arithmetic right shifts remain outside the current rule inventory.

## Checks

```sh
lake build
```

The audit covers 48 declarations. The default root imports the bitwise module;
evidence records its complete Lean diagnostics and axiom dependencies.

Production tests the folded numeral for absorption: fold the numerals first,
then apply the absorber law. An odd XOR run uses cancel_pair repeatedly and
then singleton. Boolean complement equations have no production counterpart
at this pin. Neither does a rule connecting EQ(BAND(…), 1#1) to Boolean AND;
toBool1_and/or/xor now document that semantic bridge at width one; no
production firing uses them.

bvAndList_certificate_example checks [x,3,x,5] → [x,1] by permutation,
folding 3 AND 5 to 1 under the two x operands, then duplicate removal.
