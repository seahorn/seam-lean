# Additive and conditional normalization

The canonical erased-target statements now live in TargetAdditiveRules.lean.
This page also describes the retained source-level lemmas. See
TargetScalarRules.md for the representation and review boundary.

Addition and subtraction in the scalar boundary are modular. Reassociation,
coefficient collection and common-base cancellation therefore need no no-wrap
assumptions. Conditional rules choose the same arithmetic operation on each
branch.

PointerAdditiveRules supplies local equations over existing syntax. Its source
reference is sea-mlir 0870370: SeaMRules.hh's add/sub rules and BvRules.hh's
literal-ITE equality rule.

## Correspondence

| Production family | Logical coverage |
|---|---|
| add.normalize | Associativity, commutativity, zero and literal folding |
| add.pull-ite | Both operand positions |
| sub.const | sub_literal_right: symbolic a minus literal b becomes a plus literal -b |
| sub.ite-same-base | Both ITE operand positions, plus their common-base cancellation instances |
| bv.eq.ite-const | eq_ite_literals, followed by Boolean constant-branch simplification |

The earlier bv_sub_const theorem evaluates two literals. Its original
attachment to the whole sub.const family was too broad. The production rule
accepts a symbolic left operand; sub_literal_right closes that gap. A small
counterexample distinguishes the correct negative literal from the planted
positive-literal fault in production's SubConst test hook.

For literal-ITE equality, the first equation produces an ITE of two Boolean
literals. Equal literals collapse by ite_equal_branches; true/false returns
the condition by boolean_ite_true_false; false/true is definitionally boolNot.
Equality symmetry handles the opposite operand order. These steps cover the
four result shapes in BvRules.hh without a new Boolean constructor.

## Limits

These equations support local rewrites and their composition. They do not
certify production's flattened polynomial representation, traversal, coefficient
collector, arithmetic on host integers, or rewrite budgets. In particular,
add.normalize still needs a whole-expression certificate before an arbitrary
production firing can be checked.

The hypotheses are True, and all statements use the existing ObsEquiv and
compilation transport. No AST, evaluator, exporter or conformance fixture
changes are included. Existing PointerDecisions supplies common-summand
equality cancellation and modular divisibility facts.

## Checks

```sh
lake build SeaM.Pointer.Scalar.Additive
```

The audit contains sixteen equations and one counterexample.
collect_coefficients and distribute_literal are parked algebraic schemas.
Neither add.normalize nor bv.eq.linear collects coefficients or distributes
multiplication in the pinned production revision. PointerObservationRules
provides toInt_ite, addr_ite and toBits_ite for observed-pointer ITE inputs.
