# List-fold soundness for scalar normalization

Production addition and multiplication have n-ary operand lists. The target AST
is binary. addList and mulList give those lists a fixed right-fold meaning,
with zero and one respectively as the empty-list values.

ScalarFoldRules proves generic fold laws and instantiates them for Target
addition and multiplication. This closes the gap between local AC equations
and whole-list permutation statements. It does not supply a sorting algorithm
or import a production firing.

## What a caller supplies

A permutation theorem requires a List.Perm witness for the two operand lists.
Associativity and commutativity then show that the folds have equal values.
The witness preserves multiplicity: this cannot justify dropping duplicate
summands or factors.

Separate equations combine adjacent literal operands, remove the unit, and
absorb multiplication by zero. The append equations justify flattening nested
lists while preserving their order. A caller can compose these steps to
certify a chosen normalization; the module does not decide which steps to use.

The generic laws apply to semantic values. Evaluation homomorphism lemmas
connect syntax folds to those values. All Target instances state Equiv True,
so they require neither object bounds nor no-wrap assumptions.

## Concatenation and future instances

Concat is not commutative. Its existing Target.concat_associate theorem
justifies a local reassociation; no permutation law applies. Moreover,
heterogeneous concat changes the result-width index, so the homogeneous fold
theorems here are not by themselves its n-ary certificate. A separate typed,
order-preserving certificate remains pending.

Bitwise AND/OR/XOR can use the generic laws after their constructors and local
identities are available. Their duplicate-removal or pair-cancellation laws
are additional steps, not consequences of permutation.

## Checks

```sh
lake build SeaM.Target.ScalarFold
```

The audit covers twenty declarations: six generic fold laws and fourteen
Target evaluation/rewrite laws. Evidence includes complete Lean diagnostics.
No production sorting, traversal, certificate emitter or exporter translation
is verified by these statements.

## Ingredients of a production certificate

For bv.ac.mul: flatten with mulList_append; bring numerals together with
mulList_perm; combine them with mulList_fold_literals; handle zero or one
with mulList_zero / mulList_drop_one; order remaining operands and place the
numeral with another permutation. Empty lists are the unit by definition;
mulList_singleton collapses a one-element list. mulList_certificate_example
composes permutation and folding under unchanged heads using Target.Equiv
congruence. It checks the symbolic equation [x,3,y,2] → [x,y,6] at width eight.

add.normalize uses the same steps with addList_append/perm/fold_literals,
drop_zero and singleton. There is no coefficient collection in that rule.

TargetBooleanFolds gives AND/OR instances with empty true/false, permutation,
append, singleton, unit and absorber laws, plus duplicate and complement
steps. Complement laws have no production step at 0870370; they are spare
semantic equations. Permutation alone still cannot remove a duplicate.
