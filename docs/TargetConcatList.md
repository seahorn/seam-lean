# Ordered concatenation

A concatenation joins operands of different widths. Unlike an arithmetic or
bitwise fold, its intermediate width changes at every step, and changing
operand order changes its value. ConcatList n ws records the width sequence
ws in its type. A structural widthSum gives the result width; the head
supplies the most significant bits.

The fold is total. Its empty case is the unique zero-width literal, a
mathematical unit. Production need not accept an empty concatenation or a
zero-width term. An importer must validate the production operands before
constructing this typed list; no importer is implemented here.

## Equations

fold_append flattens two consecutive lists without reordering them. Its cast
accounts only for equality of the total widths. fold_singleton removes the
empty trailing unit. Related records pointwise semantic equivalence under
assumptions P at the same width sequence; fold_congr lifts that evidence.

fold_merge_at combines adjacent operands at any position; fold_merge combines heads into a binary concat while preserving
the tail. fold_literals specializes the head equation to two literals. fold_flatten_at
splices a nested fold at any position, preserving its prefix and suffix. Together
with TargetSliceRules' binary adjacent-slice equation, these are ingredients
for bv.concat.flatten/num/merge at production pin 0870370. They do not certify
a production traversal or emit a firing certificate. The explicit
permutation_invalid example distinguishes ordered concatenation from the
commutative folds used by AND, OR, XOR, addition and multiplication.

The width equalities are proofs, not runtime casts or extra assumptions.
widthSum, fold, and append are reducible abbreviations, allowing Lean to
match the dependent width equalities directly. The deprecated compatibility
flag is no longer needed.

## Validation

The default build imports TargetConcatList through SeaM.
The axiom gate covers all eighteen theorems.

## Production-shaped certificates

The inclusive-bound bridge prod_concat_merge translates production's
low(high-part)=high(low-part)+1 condition to the slice equation. Its two
low≤high hypotheses are Extract typing obligations; no no-wrap assumption
is added. An importer must still enforce the production width constraints.

partial_merge_certificate_example merges two interior adjacent slices under
an unchanged high operand. num_certificate_example folds 0x12 and 0x34 to
0x1234. flatten_certificate_example splices an interior nested concatenation.
These use the positional equations, Related/fold_congr, and existing cast
congruence; no general cast-transport library was needed.

concat_span_certificate_example extracts bits 21:12 of concat(a,b,c,d),
where each operand has eight bits, producing concat(b[5:0],c[7:4]). It applies
the low, cross and high binary slice laws down the fold. In general, a slice
skips irrelevant high operands with the low law, cuts crossing operands and
recurses with the cross law, and finishes with the high/full laws. fold_pair
and fold_singleton remove trailing mathematical units from a parts list.
These examples establish universal equations, not tests of a C++ traversal.

flatten_head_example also covers production’s head-nested flattening shape.
concat_span_to_fold completes the span example at the translated n-ary output
(fold of the two surviving slices), rather than stopping at a binary concat.
These follow-ups reuse the positional laws and fold_pair.
