# Bounds for derived addresses

A positive-width access inside a fitted object cannot wrap past the address
space. `Obj.inBounds_end` proves `a.toNat + units ≤ 2^n` from object bounds
and `Obj.fits`; `Obj.rangeCond_end` connects the emitted finite range condition
to that result. This supplies the bound previously assumed by `span_in_space`.

## Production's own-access bound

At sea-mlir 0870370 (`SeaMRules.hh::strideApartEntry`), nonzero-K stride
decisions use the leaf's own one-unit A-INB and a layout interval:

```text
base + size - 2^n ≤ K ≤ base
```

`index_own_ainb_layout_bounds` combines that interval, object fitness,
the original index promise and the leaf's own range condition. It proves
that the integer address is nonnegative and its complete span ends within
the address space. The two possible wrapping cases contradict the object's
linear lower or upper bound. The theorem allows any positive leaf width;
production records one unit.

The production instance also identifies the index base with the placed
object base. Placement supplies the StoreMap entry's integer bound; the new
lemma supplies the read bound. No parent access needs to be discovered.

## Parent-contained subaccesses

For a promised original index with K=0, `index_parent_span_bound` combines this
end bound with `IndexPromise.address_exact`. The resulting bound is on the
integer address, not just its modular bit pattern. The placed object may differ
from the index base; its actual parent-address range condition is what matters.

`index_derived_span_bounds` then handles a subaccess at offset K with width r:

```text
0 ≤ K,  K + r ≤ parentWidth
    ⇒ 0 ≤ integerAddress(K),  integerAddress(K) + r ≤ 2^n.
```

`index_derived_exact` turns that into exact integer interpretation of the
modular derived address. These are precisely the premises consumed by the
stride-span theorems; both access widths retain their own bounds.

## What this discharges

This is a separate assumption-regime fact for expansion-written offsets
inside a checked parent access. The caller supplies the parent's executed-access
promise, its A-INB range condition, the object's fit invariant, and containment
of the derived subaccess. The theorem does not discover a parent, establish
matching path scopes, or verify how C++ emits these facts.

A-INB on an arbitrary derived pointer alone is insufficient. A negative offset
can wrap to an address that remains inside a fitted object, without its integer
address being nonnegative. The example at K=-1 in a full-space object captures
this distinction. Production rejects this example: K=-1 is below the layout interval for a
full-space object. Parent containment remains an alternative logical regime,
not the current production derivation.

## Checks

```sh
lake build SeaMTest.Pointer.Decide.ParentBounds
```

All thirteen theorems are audited with standard Lean axioms only. Both modules have
complete empty Lean diagnostics. Examples cover the last byte of a full-space
parent, direct use by span_in_space, negative-offset wrapping despite modular
A-INB, and failure of the end bound if object fitness is dropped. No production
firing or executable conformance is claimed; existing semantics are unchanged.

Obj.inBounds_end retains a positive-width premise for the current proof;
its conclusion is also true for zero units, since a.toNat ≤ 2^n holds for
every address. Positivity is load-bearing in rangeCond_iff_inBounds for a
full-space object, not in the mathematical end-bound conclusion.

Term.smap_stride_skip_own_layout now composes the own-A-INB/layout bound
with smap_stride_skip. It names the index promise, placed-base equality,
one-unit own range condition, layout interval, entry bound and divisibility.
No parent-access discovery is hidden in the statement.
