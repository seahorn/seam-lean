# Boolean normalization

The canonical erased-target statements now live in TargetBooleanRules.lean.
This page also describes the retained source-level lemmas. See
TargetScalarRules.md for the representation and review boundary.

Boolean normalization removes redundant choices from the BV formulas that
SeaM produces. `boolNot`, `boolAnd`, `boolOr`, `boolImpl`, `boolEq` and
`boolNe` are Term constructors, and the importers emit them for the export's
not, and, or and implies, and for eq and ne over Booleans. `bvNe` remains a
view: BV inequality as negated BV equality.

The evaluation lemmas give each constructor and the view its usual Boolean
meaning. The view introduces no semantic axiom.

## Rewrite equations

All equations quantify over arbitrary environments and have premise True.
The generic ITE equations preserve every result sort, including memory.

| Production family at 0870370 | Equations in PointerBooleanRules |
|---|---|
| bool.and/or | Associativity, commutativity, identity, absorber, duplicate and complement laws |
| bool.neg | Negation of true/false and double negation |
| bool.neg-ite | Negation distributes over the two branches |
| bool.ite-neg-cond | Swap branches when negating the condition |
| ite.neg-cond | Opposite nested condition; Target ite_opposite_nested / symmetric |
| bv.eq.bool | Boolean equality with true/false; symmetry handles a literal on the left |
| bool.ite-and-or | Four literal-arm cases and both condition-as-arm cases |
| bv.ite-merge | Merge matching values with OR or AND of path conditions |
| bool.impl | True/false on either side and reflexivity |
| cmp.neq | Evaluation bridge to negated BV equality |

The equations justify local steps in a flattened Boolean simplification.
They do not certify a whole flattened list, the production duplicate detector,
or its ordering. Such a certificate can compose these local laws.

Same-condition nested ITEs were already covered by PointerBvRules. The view
equations here make the neighboring Boolean transformations explicit.

## Review boundary

There are 39 audited declarations: six evaluation bridges and 33 rewrite
equations. Proofs split on evaluated Boolean conditions; they do not inspect
the syntax or assume that production recognizes the same shape. Existing
ObsEquiv transport connects the equations to compilation when both observations
compile. No C++ firing, exporter support or new conformance run is claimed.

The next useful increment is extract/concat arithmetic, which already has AST
constructors. Bitwise and extension rules still need a syntax decision.

## Checks

```sh
lake build SeaM.Pointer.Scalar.Boolean
```

Evidence includes the complete Lean diagnostic response and axiom audit.

boolean_ite_and and boolean_ite_or state the ite to and/or rewrite against the
source constructors, as their Target counterparts do. PointerCongruence
provides source ite_congr/trans/weaken for composing local rules. Production
leaf/normal-form guards are strategy restrictions, not soundness premises.
