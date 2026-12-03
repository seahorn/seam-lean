# Offset flattening

OFFSET denotes a sum of index-stride products, an integer constant c, and a
byte displacement K. PointerOffsetRules makes that sum an explicit scalar
term without changing its value. Signed strides and both constants are
reduced modulo the address width; no no-wrap promise is required.

Indices.flat expands the products in their recorded order. offsetFlat joins
that expansion with BitVec.ofInt n (c+K). Term.offset_flat proves observational
equivalence with the original OFFSET, using the existing independent
Indices.eval and modular integer conversion. The compiler-transport theorem
works for successfully compiled endpoints and related environments, including
indices whose scalar expressions depend on memory reads.

## Production endpoint

At production pin 0870370, SeaMRules.hh:1255–1289 offSum also normalizes each
product, collects additive terms and literals, chooses an order, drops a zero
constant, and collapses the sum. The offset.flat dispatch at :4484–4487
returns that result. The raw mathematical expansion is therefore an
intermediate certificate term, not a claim about production's output shape.

offset_normalized_compiled requires a separate Target.Equiv from the compiled
expansion to the translated result. Existing product, sum, permutation,
literal and unit laws can supply it. The theorem then composes expansion,
compilation and normalization to reach that result. Memoization, scratch-rule
invocation, stable partitioning and sorting are not verified algorithms here.
The logical equation remains valid whichever certified order is chosen.

The per-firing normalization obligation is hn, not a default proof:
bv_mul_one/zero/const and mulList_* normalize products; addList_drop_zero,
addList_fold_literals and add_literal collect constants; addList_perm chooses
the output order; add_zero and addList_singleton remove fold units and
collapsed sums. addList_append and the congruences connect these steps.
No automatic certificate emitter is supplied.

Collapsing c and K into c+K is specific to offset.flat. Rules that inspect
them separately, including signed-displacement rules, need their own
representation argument. The VC’s choice of a signed stride representation
for nusw nodes is not modeled as an algorithm here; this equation depends
only on the resulting modular value.

Production index operands arrive at address width. The source Indices type
requires that width; earlier sign-extension by the frontend is
not proved by the offset equation. Wider indices are rejected by the op verifier. Empty indices are a valid mathematical
case but are not claimed as a production OFFSET constructor.

## Checks and scope

offset_signed_example expands a stride of -2 with c=260 and K=-5 at width
eight to x*254+255. The unreduced c=260 is a mathematical test; production
stores c=4, with the same residue. offset_stride_sign_control shows that using +2 instead
changes the result. offset_empty checks the constant-only mathematical case.
The compiler theorem keeps successful compilation and environment relation
explicit; it does not manufacture metadata or discharge frontend premises.

This adds the logical equation and the normalization interface. No exporter, concrete firing certificate, or new executable
conformance run is added. The default build includes the module, and
the axiom gate covers all seven declarations.

The certificate endpoint convention is to connect the
translated original OFFSET erasure directly to the normalized addList result.
offset_normalized_compiled remains available as the compositional theorem;
the emitter may compose the c+K folding internally. No emitter is implemented.
