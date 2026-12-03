# Pointer reconstruction

A split pointer load can produce a concatenation of slices rather than a single
`toBits(p)` term. If those slices cover the pointer's bits in order, decoding the
concatenation recovers the same address. Conditions in the slices require a case
split before applying this equation.

## Contiguous slices

`SliceAssembly v start len t` says that concat tree `t` represents the interval
of `v` starting at bit `start` with length `len`. Offsets count from the least
significant bit. The certificate has four constructors:

- `slice`: extract the specified interval directly.
- `whole`: use the original value, with start zero and its full width.
- `join`: concatenate a higher interval with the immediately preceding lower
  interval, both from the same value.
- `cast`: transport across an equality of widths.

`SliceAssembly.sound` proves that evaluating this tree gives precisely that
interval. `SliceAssembly.resolve` specializes it to start zero and the full
pointer width, proving `fromBits(t) ≈ p` when the slices come from `toBits(p)`.
As elsewhere, pointer equivalence observes addresses, not metadata.

The statement handles arbitrary chunk sizes and concat nesting. It does not
require byte-sized chunks, positive widths, or alignment assumptions. Extracts
have the model's zero-padding semantics; the final full-width certificate fixes
the interval to the pointer's actual bits. Every sub-certificate of a full-width certificate has `start + len ≤ n`: joins
partition the parent interval, and casts preserve it. Thus padding cannot
contribute bits to the reconstructed pointer.

## Conditional reconstruction

`Term.resolve_cases` combines two address equations under complementary Boolean
premises. Each premise may use the condition to simplify repeated occurrences
anywhere in the expression before reconstructing the pointer. The conclusion
resolves the original bits to an ITE of the two pointers.

The examples include a 16-bit pointer reconstructed from two bytes, a 24-bit
pointer assembled from nested 4-, 12- and 8-bit pieces, and conditional bytes
with a repeated condition. The conditional result is transported through erasure,
expansion and compilation. Two counterexamples prove that the swapped and gapped trees admit no
`SliceAssembly` certificate. Further examples nest two splits with a retained
leaf, and place a repeated condition below a foreign condition. The inner
split retains the outer branch premise.

## Connection to production

At sea-mlir `0870370`, `SeaMRules.hh::loadResolveConcat` recognizes contiguous
extracts from one `to_bits` value, with a full-width special case. Its split
routine conditions the slices, retaining unresolved leaves when it stops.
The new results supply the interval reconstruction and Boolean case-split laws;
the preceding exact-rule increment supplies local ITE pulls and bit round trips.

This is logical coverage, not a proof that the C++ recognizer constructs a valid
certificate. We do not model its flattening, memoization, condition selection or
split budget. Nor is there an automatic proof checker for its firing records. The laws also
admit shapes the recognizer does not: a concat produced inside a slice by
condition specialization, equivalent but non-identical conditions, zero-width
pieces and Lean width casts. Casts have no C++ counterpart.

An executable fixture checks the underlying semantics before rewriting: two
4-bit pieces reconstruct an 8-bit pointer selected by a repeated condition.
Both choices pass all five existing observation paths. This fixture is related
to, but is not the identical AST of, the 16-bit Lean example. When the fixture
was added, no `sea-seam-export` lane set `pullConcatIte`; only
`sea-vc --seam-pull-concat` did. A rules-enabled control observed
`bool.ite-same-cond` and no load-resolution firing, as expected. sea-mlir
0870370 has the `seam-inb0-pull-concat` exporter lane, which sets it.

## Validation

```sh
lake build SeaMTest.Pointer.Reassembly
```

The axiom gate covers all 15 theorem declarations.

[Same-value read grouping](PointerGrouping.md) supplies the next separate logical increment. Conditional index
promises and companion-memory rules remain unfinished; address-equality
completeness remains parked.
