# Comparison decisions on the erased Target

A comparison may be decided from identical values, constant values, a common
base, or a modular residue. TargetComparisonRules supplies these equations on
the erased Target language. It reuses PointerDecisions' divisibility theorem
rather than creating another arithmetic argument.

The distinction between an equation and its discovery matters. For example,
`eq_common_view` requires evidence that both operands equal a shared base plus
their respective offsets. It then cancels the base. It does not prove that a
C++ view extractor produced those offsets correctly.

## Mapping at production 0870370

| Production decision | Target theorem or existing connection |
|---|---|
| cmp.refl from sameAddr | eq_of_equiv; a syntactically repeated operand also uses bv_eq_refl |
| cmp.bvnum | eq_literals; translation must use the numeral's reduced, typed BitVec value |
| cmp.same-base with equal/symbolic offsets | eq_common_view, followed by eq_of_equiv when the offsets are known equal |
| cmp.same-base with numeral offsets | eq_same_base_literals after the view equivalences |
| cmp.cancel returning a residual equality | eq_common_view, or TargetLinearRules' multiset certificate when sums need permutation and literal transfer |
| cmp.cancel returning a constant decision | sub_linear_cancel supplies the constant difference; eq_constant_difference decides both zero and nonzero residues |
| cmp.congruence | eq_power_two_apart, from a difference equation and checked coefficient/constant residues |

The source cases are SeaMRules.hh:2355–2420 (decidePairUncached),
2422–2463 (incongruent), and 2796–2860 (eq). The same family label can cover
more than one proof shape. `cmp.refl` is not always syntactic reflexivity:
when sameAddr used canon or erased equality, the certificate must supply the
corresponding Equiv. A rule name alone is not evidence.

Cancellation witnesses describe the erased deciderSummands, not raw BADD
children. In particular, a pointer-index summand needs its erased scalar view
before a multiset witness can justify cancellation.

These Target statements apply after address erasure. Source pointer observations
still use the accepted PointerDecisions/PointerExactRules and compilation
connections. No preservation of pointer identity or metadata follows from
address equality. Access-only A-INB/layout decisions remain in their existing
conditional theorems; none is turned into an unrestricted program comparison.

## Congruence evidence

`linearCombination xs` is a sum of literal coefficients times arbitrary Target
terms. Its evaluator is proved equal to Pointer.linearValue. A caller supplies:

- an equivalence expressing a-b as that combination plus a literal d;
- a divisor k of 2^w which divides every coefficient;
- a nonzero residue for d modulo k.

The existing address_ne_of_linear_difference theorem then proves a and b
unequal. All evidence is used under the same assumptions P. The production
specialization takes k=2^t with t≤w. Production chooses t using trailing-zero
counts and refuses certain endpoint cases; the theorem permits any valid
certificate and does not require maximality or reproduce that strategy.

Production's incongruent uses coefficient-bearing LinearForms, unlike
BvRules.hh's eq collector, which only cancels repeated terms. These are distinct
proof obligations. Neither extractor is implemented or verified here.

linearCombination_append, scale, sub, sub_const, perm and merge provide local evidence
for joining coefficient lists, distributing a coefficient, subtracting two
forms, reordering terms, and merging adjacent equal terms. A certificate can
compose these laws instead of asking a decision procedure to rediscover the
whole difference equation. sub_const includes the constants on both sides;
the residue example now composes only Target laws and literal identities.
For a coefficient on the right, bv_mul_comm bridges to scale’s left-literal
form.

## Examples and negative controls

same_base_residue_example cancels base from base+8x+1 and base+8y, then uses
coefficients 8 and 248 (the 8-bit representation of -8) with constant 1.
The difference equation uses the local subtraction law.
cancel_constant_example cancels permuted summands with sub_linear_cancel;
its true and false specializations exercise both constant outcomes.
common_view_bare_base covers a bare base with zero offset.

unrelated_comparison_control shows why numeric residues alone cannot justify
rejecting an unrelated equality: the difference equation is essential.
no_apart_without_coefficients shows that coefficient divisibility is essential.
PointerDecisionExamples contains the other negative controls:
wrong_modulus_counterexample/no_apart_without_hk show that the divisor must
divide 2^w; divisible_constant_counterexample/no_apart_without_hd show that
a nonzero residue is necessary. Those tests exercise the same arithmetic
lemma reused here. TargetLinearRules supplies multiplicity and sign controls.

## Scope and validation

The logical mapping is implemented; its local-evidence and endpoint follow-ups
are implemented. Evidence generation,
source-to-Target import, finite production correspondence for these certificates,
and any completeness claims remain outside this increment.

The default build includes the module. The axiom gate covers all
23 declarations.
