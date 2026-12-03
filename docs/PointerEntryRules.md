# StoreMap entry decisions

A StoreMap reads the newest entry whose modular offset matches the queried
address. `Term.smap_entry_hit` returns that value under address equality;
`smap_entry_skip` drops one entry under address inequality. Raw integer keys
need not be unique: 1 and 257 designate the same offset at width eight.

`entry_address_iff` connects offset lookup to address comparison.
`smap_entry_guard` expands a retained entry using any Boolean guard whose
meaning matches address equality under the explicit predicate `P`. These laws
supply the individual steps before same-value grouping. They do not prove a
production scan, decision procedure, or that exported premises justify a step.
The source language here has byte-valued entries, not arbitrary wide cells.

## Production correspondence

At sea-mlir 0870370, `rowStoreMap` visits entries newest-first. A Yes decision
maps to `smap_entry_hit`, No to `smap_entry_skip`, and Unknown retains an ITE
level. `smap_entry_guard_overlap` supplies that level's concrete
`IS_OVERLAP(ptrAt(b, k), q)` shape. For nonzero k and a non-index base it uses a plain index; at zero,
`smap_entry_guard_zero` uses b directly. An existing index is updated by
withByteOffset in production; relating that shape requires a separate view
equation, not the non-index guard theorem. `accessSpans` names every entry, so each decision may carry its own
premise; composing steps must retain their conjunction.

These laws act on the head entry. Below a retained entry, apply the guard law
and ITE congruence; after a skip, use equivalence composition. This is the
current manual checker interface: one law per step, not a certificate for an
entire `row.smap-abort` record. Such a certificate is not implemented here.

## Checks

The examples compose a skip with an older hit, transport a skip through the
scalar compiler, and check newest-entry priority for colliding modular keys.
All nine theorems are audited. This is logical coverage only; no production
firing or conformance run is claimed.

```sh
lake build SeaMTest.Pointer.Entries
```
