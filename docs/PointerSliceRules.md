# Extract and concatenation normalization

The canonical erased-target statements now live in TargetSliceRules.lean.
This page also describes the retained source-level lemmas. See
TargetScalarRules.md for the representation and review boundary.

An extract keeps a consecutive slice of bits; a concatenation places its first
operand above its second. SeaM's scalar rules move extracts through concatenations
and merge adjacent slices. The model already has both constructors, so these
equations require no syntax or evaluator changes.

Lean extraction uses a start and length and pads out-of-range bits with zero.
Production uses inclusive high/low indices. For a valid production extract,
the translation is start = low and length = high - low + 1. A checker must
establish validity before using that translation; this increment does not
verify the C++ type checker or integer calculations.

## Equations and bounds

| Production family at 0870370, BvRules.hh | Logical equation |
|---|---|
| bv.extract.num | slice_literal: evaluate a literal slice |
| bv.extract.full | slice_full: extract all bits |
| bv.extract.extract | slice_nested: add starts, provided start + length ≤ inner length |
| bv.extract.concat | slice_concat_low/high/cross: select the low operand, high operand, or concatenate their slices |
| bv.concat.num | concat_literal: evaluate two literal operands |
| bv.concat.flatten | concat_associate: reassociate with an explicit width cast |
| bv.concat.merge | concat_adjacent_slices: merge consecutive slices of the same operand |

Nested containment is essential. Extracting bit 1 from a one-bit slice returns
a padded zero, even when bit 1 of the original operand is one. The theorem
nested_containment_needed records this counterexample. Valid SMT extracts
provide the required bound; a raw model term need not.

The concat split equations remain valid for padded slices. The low case requires
start + length ≤ low width. The high case requires low width ≤ start. The
crossing case requires start < low width < start + length. These cases cover
all natural starts and lengths, including zero-length slices in the model.
The crossing equation preserves the original result width through an explicit
cast, whose equality omega proves.

Adjacent-slice merging needs only adjacency, since both sides pad identically.
Associativity likewise changes only the expression for the result width, not
the bits.

## Scope

The nine rewrite equations and one counterexample are logical statements.
Binary concat equations can justify local steps in an n-ary normalization;
they do not verify the production list traversal or its width arithmetic.
Literal equations describe the required BitVec result, not a proof of the
C++ big-integer computation. Production firing import and correspondence
remain separate work.

All rewrite equations are ObsEquiv True and use the existing compilation
transport. Existing byte reconstruction in PointerReassembly remains useful;
these equations add arbitrary-width scalar slices.

## Checks

```sh
lake build SeaM.Pointer.Scalar.Slice
```

All ten declarations are covered by the axiom gate. No new executable conformance is claimed.

Target.prodExtract uses the inclusive high/low convention, and
prod_extract_extract states the production-shaped nested rule. A checker
discharges high(outer) ≤ high(inner) - low(inner) from the literal indices.
This is the outer extract's high < width typing obligation. At sea-mlir
0870370, sea-vc --vc-typecheck (on by default) checks the final query and
rejects invalid extracts before solving. This is the production discharge
when the option is enabled, not merely an unchecked convention. The
constructor additionally asserts extractInRange when the operand width is
cheaply known (ExprOpBv.hh:554–573). The Lean model does not prove either
C++ check. This corrects the earlier page's omission of final-query typing.

Binary cases compose through concat_associate and the source
concat_congr/extract_congr laws in PointerCongruence. An uncut production
child corresponds to slice_full. Zero-length and padded slices are model-only
cases, not valid production extracts.

TargetConcatList now demonstrates bv.extract.concat on a heterogeneous fold
in concat_span_certificate_example: apply the low/cross/high slice laws down
the fold and remove trailing units with fold_pair/fold_singleton. See
TargetConcatList.md for positional concat certificates and inclusive merging.
