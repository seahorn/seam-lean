# Index promises and byte stride separation

A flagged index still evaluates modulo the address width. Its flag supplies an
assumption about an executed access; it does not change the value or make an
arbitrary computed pointer safe. To use integer stride arithmetic, we first
connect that modular value to an exact integer address.

## Promises

`Indices.integerSum` interprets indices as signed for `nusw`, unsigned for `nuw`,
and multiplies them by the stored integer strides. `IndexPromise` records the
order-free frontend facts for positive address width:

- P1: every product fits the appropriate signed or unsigned range.
- P2: the complete offset, including the constant `c`, fits that range.
- P3: the unsigned base plus that offset lies in `[0, 2^n)`.

It asserts no property of intermediate partial sums. Plain indices have no
eligible promise. The byte offset `K` is deliberately excluded from P1–P3.
The integer statement matches `ExprOpPtr.hh::promise` for n-bit strides and
constants, where its wider BV formula is exact. Arbitrary mpz attributes need
that representability condition separately. As in `PtrIndex.md`, `K` belongs to a derived
access, not to the frontend's original promise.

`Indices.integerSum_bits` and `Term.index_address_bits` prove that reduction of
the integer expression gives the existing modular evaluator, for every flag.
`Term.index_address_exact` then proves equality with the unsigned integer address
when both in-space bounds hold. `IndexPromise.address_exact` supplies those
bounds from P3 at `K=0`. For nonzero `K`, the access needs additional bounds.
P1 and P2 are part of the frontend contract even though this bridge uses only P3.

## Byte StoreMap separation

For one indexed read and one entry over the same base, let

```
read  = base + sum(indices * strides) + c + K
entry = base + o.
```

Assume both integer addresses lie in `[0, 2^n)`. If `g` divides the variable
sum but does not divide `o-c-K`, the two addresses differ. Equality would cancel
the base and force the variable sum to equal that non-divisible constant.
Unlike modular congruence, this integer argument allows `g` that does not divide
`2^n`; exactness of both addresses is what makes it sound.

`index_ne_entry` proves the address fact. `Term.smap_stride_skip` uses it to
remove the newest StoreMap entry from a byte read. At `K=0`,
`smap_stride_skip_promised` obtains the read bounds from P3. A helper proves sum
divisibility when every individual stride is divisible; the general theorem
accepts divisibility of the sum, so it also accommodates combined coefficients.
No coefficient collector or gcd algorithm is represented.

`smap_stride_skip_p2` covers `K=0`, `nusw`, and `0 ≤ o < 2^(n-1)` without
an entry-placement bound. P2 puts the complete offset in the signed range.
Modular equality with `o` then implies integer equality by injectivity within
that range. Unlike the P3 exact-address bridge above, this proof uses P2.

The rule retains the entire remaining map. It is not a model of the R-ABORT
scan, and it does not establish the facts for every entry the scan visits.
ITE leaves can use the existing conditional-equivalence rules, but this
increment does not add a traversal certificate for such leaves. A head-entry
skip applies at depth after the preceding entries are decided, or under the
retained ITE branches using congruence.

## Production correspondence

Reference: sea-mlir 0870370, `ExprOpPtr.hh::promise` and
`SeaMRules.hh::strideApartEntry`. Every stride firing records PremLayout.
For nonzero K, production checks the layout interval and records the
leaf's own one-unit PremAInb.

The Lean theorem states the address-space bounds explicitly. It does not assume
that the presence of a flag or a reported premise bit establishes those bounds.
Entry placement comes from PremLayout. The leaf's integer bound follows
from index_own_ainb_layout_bounds (PointerParentBounds.md). We neither change nor verify their C++ emission.

| Production case | Recorded premises | Logical coverage and remaining obligations |
|---|---|---|
| K=0, nusw, nonnegative offset below signed maximum | PremPtrIndex + PremLayout | `smap_stride_skip_p2`; sum divisibility must be justified from combined coefficients |
| K=0, nuw, any normalized nonnegative offset | PremPtrIndex + PremLayout | `smap_stride_skip_p2_nuw`; unsigned P2 covers `0 ≤ o < 2^n` without placement |
| K≠0 | PremPtrIndex + PremLayout + PremAInb (own address, one unit) | `smap_stride_skip_own_layout` composes the own-access bound and entry placement |
| Ackermann pair / full spans | Per-access bounds and index promises | PointerStrideSpans.md; complete span bounds and same-base equations remain explicit |

An earlier production revision had no layout interval, and the correspondence
against it did not establish these bounds. The layout interval handles K of either sign inside the layout interval when its own A-INB holds.
At 0870370, a SAT firing check is diagnosed as not discharged, rather than
as a soundness violation. Scope and premise extraction remain external.

The P2 theorem does not
cover entry offsets above the signed range. The new universal counterexample
uses offset 200 at width eight: such an entry would need an object larger than
half the address space. Above the signed range, production's fitting placement
check is a real extra obligation, not a consequence of signed P2.

## Validation and limits

```sh
lake build SeaMTest.Pointer.Index.Stride
```

All 24 theorem declarations are audited. Examples use signed index -1 and
stride 24 at width eight: the address is exact, 24 need not divide 256, and the
StoreMap skip transports through compilation. The same bits fail the unsigned
product promise. Negative and positive K examples exhibit wraparound if either
bound is omitted; universal weakened-rule counterexamples now tie both failures
to the rule. A satisfied nuw promise and a nuw skip are included. Build and all three Lean diagnostics pass. No production firing
or conformance run is claimed; semantic definitions in the existing evaluator
were not changed.

Related increments now cover chains, full-span separation and companion/keyed
memory. The byte theorem is not the full span
R-STRIDE theorem. Completeness and C++ implementation proofs remain outside scope.

The composed own-layout theorem requires object fitness and own A-INB even
at K=0, so it represents the nonzero-K row. The K=0 rows retain their
weaker promise/P2 statements; they do not acquire an A-INB requirement.
