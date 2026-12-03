# Canonical scalar rules on Target

The scalar rewrite library now states its canonical equations on the erased
Target language. A firing checker sees these terms directly, without choosing
a pointer-source preimage. Target.Equiv P a b means that a and b evaluate to
the same value in every environment satisfying P.

TargetBvRules, TargetBooleanRules, TargetSliceRules, TargetAdditiveRules and
TargetExtensionRules contain the scalar equations,
now in Target form. TargetBooleanRules uses explicit boolNot, boolAnd, boolOr,
boolImpl and boolEq constructors. Their evaluator gives the ordinary Boolean
operations. The PositiveWidths predicate recurses into their operands.

## What changed

Boolean AND/OR rewrite statements now compare a constructor with an ITE.
In the older pointer-source views, two such statements were definitional
identities. They remain valid compatibility lemmas, but no longer serve as
the canonical importer-facing statement. not_view, impl_view and boolEq_view
justify the ITE encodings of the new constructors.

The inventory distinguishes bool.ite-neg-cond (swap branches) from
ite.neg-cond (collapse an opposite nested condition), and includes
ite.true/false/same/bool, cmp.neq, comparison-ITE pushes and sorting rows.
Coefficient collection and distribution are parked: the pinned production
does neither.

Target.prodExtract uses production's inclusive high/low indices.
prod_extract_extract requires the outer high index to fit the inner slice.
The bound is decidable from exported literal indices, not an inferred
aliasing or path premise. zeroExtendTo and signExtendTo likewise take the
recorded target width and an explicit non-narrowing proof.

## Source compatibility

Existing source equations retain their names and proofs for current clients.
of_target_equiv derives a source equation from a Target equation and two
compilation witnesses; Pointer.Term.bv_sub_self now uses this route. Further
source clients can migrate as needed, without duplicating canonical rules.

Only Target gained Boolean constructors in this increment. A later increment
gave Expr, RangeExpr, MapExpr and pointer Term the constructors `boolNot`,
`boolAnd` and `boolOr` (and the bit-vector operators, comparisons and
extensions of the export), compiled one to one into Target; the importers
map the export's `not`, `and` and `or` to them. A third increment gave the
source languages `boolImpl`, `boolEq` and `boolNe` and the multiplication
overflow predicates `umulNoOverflow`, `smulNoOverflow` and `smulNoUnderflow`
(Target gained the latter three); the importers map `implies`, `eq` and `ne`
over Booleans, and the export's `umul_no_overflow`, `smul_no_overflow` and
`smul_no_underflow` to them. `bvNe` remains a source view. The existing
compiler still emits its former subset of Target and its correctness proof
rebuilds unchanged.

PointerObservationRules adds the toInt/addr/toBits ITE equations used before
conditional scalar rules. The own-A-INB/layout stride theorem now composes
the premise bridge with StoreMap skipping in one source statement.

## Checks and limits

The full library and regression build, targeted scalar build, and
the axiom gate check this increment. They cover:
canonical scalar laws and boundary facts, source transport, observation-marker
laws, and the composed stride rule.

This establishes logical equations and the meaning of the new constructors.
It does not claim an exporter round trip, a concrete firing certificate, or
new executable conformance. Production guards are in sea-mlir 0870370. The default-on final-query
type check discharges extract containment; constructor assertions add a
check where widths are cheaply known. Symbolic SMT checks of views remain
separate work in sea-mlir.

```sh
lake build
lake build SeaM.Target.Boolean SeaM.Target.Slice SeaM.Target.Additive SeaM.Target.Extension SeaM.Pointer.Observation SeaMTest.Pointer.Decide.ParentBounds
```

Target now also has ne (BV operands) and boolNe constructors, so cmp.neq
relates distinct terms. bvNe is a compatibility alias for ne. TargetCongruence
supplies composition and constructor congruence, plus ite_same_of_equiv for
a certified semantic branch equality. Syntactic equality is only one instance.

Production Boolean AND/OR/XOR are n-ary. Binary boolAnd/boolOr use the fixed
folds in TargetBooleanFolds. Boolean XOR/IFF exist in production but have no
rewrite rule in this inventory. i1 arithmetic uses bitwise BAND/BOR/BXOR on
bv1; the Boolean family here describes guards, path conditions and Boolean ITEs.

The default SeaM root imports the pointer and scalar modules; their example
controls are in the SeaMTest library, also a default target. A successful default lake build
therefore covers this library as well as the earlier memory development.
