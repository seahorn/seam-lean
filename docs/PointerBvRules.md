# Scalar normalization at the BV boundary

Erasing pointers leaves BV arithmetic and Boolean choices. Production simplifies
those expressions before asking SMT. Soundness therefore needs equations for
these scalar rewrites as well as the memory rules. The scope is the whole
premise-free normalization class, including rules outside BvRules.hh; this
first increment covers only the rows marked below.

The canonical statements now live in TargetBvRules, TargetBooleanRules,
TargetSliceRules, TargetAdditiveRules and TargetExtensionRules. They state
pointwise equality on the erased Target language under an explicit predicate.
The older pointer-source equations remain compatibility lemmas; source clients
can use of_target_equiv to derive them from the Target laws. TargetBvRules also
supplies that reverse transport, instantiated by the source bv_sub_self theorem.

Target and the source languages have explicit Boolean not, and, or,
implication, equality and inequality constructors. The importers emit them for
the export's not, and, or and implies, and for eq and ne over Booleans. The
source view `bvNe` remains available.
See TargetScalarRules.md for the current representation boundary and checks.

## Inventory

Source snapshot: sea-mlir 0870370, include/sea/Expr/BvRules.hh and SeaMRules.hh.
Labels identify production families; a family can require several equations.
A theorem for reordering operands does not verify production's sorting algorithm.

| Family | Logical work and current coverage |
|---|---|
| bv.zext.num, bv.sext.num | TargetExtensionRules: non-narrowing ITE/concat views, evaluation bridges and literal folds; zext_literal and sext_literal fold the zext and sext constructors the importers emit |
| bv.extract.num/full/extract/concat | TargetSliceRules: literal/full/nested and three concat regions; nesting requires containment |
| bv.concat.flatten/num/merge | TargetSliceRules: binary associativity, literal folding and adjacent-slice merge; TargetConcatList supplies typed ordered flatten/merge at any position, singleton, congruence and literal folds; importer pending |
| bv.ac.mul | This increment: associativity, commutativity, identity, zero, literal folding; ScalarFoldRules supplies list permutation, literal/unit/zero and flattening equations; firing certificate generation remains pending |
| bv.ac.and/or/xor | TargetBitwiseRules: real constructors, local equations and list-fold instances; the importers emit bvAnd, bvOr and bvXor; firing generation pending |
| bv.eq.refl/order | This increment: reflexivity and symmetry |
| bv.eq.bool | TargetBooleanRules: ITE view and literal/symmetry equations |
| bv.eq.ite-const | TargetAdditiveRules: literal-ITE equality, composed with Boolean branch simplification |
| bv.eq.linear | TargetLinearRules: collection equations, shared-multiset cancellation certificate and all residual/sign branches; no coefficient collection; emitter/importer pending |
| bv.eq.low-zero | TargetLowZero / TargetLowZeroBits: all operator implications and residue refusal; TargetLinearRules supplies the composite linear-step/refusal theorem and worked sum example; concrete firing emission/import pending; view SMT tests are in sea-mlir 0870370 |
| bool.and/or | TargetBooleanRules: local AC, identity and duplicate equations; TargetBooleanFolds supplies permutation, append, unit, absorber and duplicate equations; firing emission pending |
| bool.ite-neg-cond | TargetBooleanRules.ite_neg_condition: branch swap |
| ite.neg-cond | TargetBooleanRules.ite_opposite_nested / symmetric: opposite nested condition |
| bool.ite-and-or | TargetBooleanRules: all six arm equations |
| bool.ite-same-cond | This increment: both nested-arm equations |
| bv.ite-merge | TargetBooleanRules: OR/AND merge equations |
| bool.impl | TargetBooleanRules: five simplification equations |
| add.pull-ite, add.normalize | TargetAdditiveRules: local AC, literal and ITE laws; ScalarFoldRules supplies list permutation/literal/unit/flattening laws; concrete firing certificates remain pending |
| sub.self/const/same-base | TargetBvRules: self/common-base; TargetAdditiveRules: symbolic-minus-literal (the earlier two-literal equation alone was insufficient) |
| sub.ite-same-base | TargetAdditiveRules: both operand positions and common-base instances |
| diff.self/same-base/ite-same-base/erase | PointerExactRules equations and their compositions (see PointerCompanionConsumers.md) |
| bool.neg, bool.neg-ite, cmp.neq | TargetBooleanRules: constant/double/conditional negation; ne_to_not_eq / boolNe_to_not_eq rewrite explicit inequality constructors |
| cmp.cancel, cmp.congruence | TargetComparisonRules maps common-view, constant-difference and power-of-two residue decisions, reusing PointerDecisions; evidence extraction/import pending |
| ite.true/false/same/bool | TargetBooleanRules.ite_true/false and not_view; TargetAdditiveRules.ite_equal_branches / boolean_ite_true_false; non-syntactic ite.same requires Target.ite_same_of_equiv and a branch-equality certificate |
| cmp.bool | TargetBooleanRules Boolean literal equality equations |
| cmp.ite-push | TargetBooleanRules.eq_ite_left / boolEq_ite_left / eq_ite_both / boolEq_ite_both; symmetry supplies right-operand instances |
| cmp.refl/bvnum/same-base | TargetComparisonRules: eq_of_equiv, eq_literals, eq_common_view and same-base literal decisions; source address rules remain in PointerDecisions/PointerAliases |
| ptr.eq.order | PointerExactRules.ptrEq_symmetric; ordering is an algorithm choice |
| offset.flat | PointerOffsetRules: signed-stride expansion, modular constant folding, compiler transport and per-firing hn normalization certificate to the translated endpoint (product/sum/permutation laws available); emitter pending |

This inventory is a work list, not a claim that all production firings have
certificates. Later production changes need a new source comparison.

## Remaining work

The inventory names local semantic equations. It does not certify C++ sorting,
coefficient extraction, rewrite budgets or canonical-form uniqueness.
collect_coefficients and distribute_literal are parked source algebraic schemas:
no rule at the pinned production revision performs those rewrites.

ScalarFoldRules.md now provides generic fold laws and direct Target add/mul
instances. Concat needs
order-preserving reassociation, never an AC permutation rule. TargetBitwiseRules.md now supplies binary Target bitwise constructors and
their local/list equations. Only constant left shift
is needed by the current rules, through low-zero reasoning; logical/arithmetic
right shifts are outside this immediate scope.

For unsupported subterms, a future firing importer may abstract each maximal
typed subterm as a variable, using one shared node-to-variable mapping across
both sides and premises. A universal equality under that abstraction implies
the concrete equality. It must neither split identical nodes into independent
bindings nor silently accept an operator that the rule inspects.

Views for extension and constant left shift need two independent checks:
production-value conformance through the importer, and symbolic SMT validity
queries against the solver's operator semantics. The latter belong in sea-mlir
unit tests alongside BvRulesTest.cpp. The solver-side tests are in sea-mlir 0870370
(`unittests/BvRules/BvRulesTest.cpp`); importer conformance
remains pending. The importers map each Boolean operator to its own
constructor; none is translated to an ITE.

## Checks

```sh
lake build SeaM.Pointer.Scalar.Bv
```

All twelve declarations are covered by the axiom gate. The claims here are logical equations;
production firing correspondence remains a separate check.

Boolean complement laws remain in the inventory as spare true equations:
TargetBooleanRules and TargetBooleanFolds complement laws — no production
step at 0870370. See TargetLowZero.md and TargetLowZeroBits.md
for the distinction between residue refusal and a composite low-zero firing.
