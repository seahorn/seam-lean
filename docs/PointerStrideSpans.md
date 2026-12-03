# Stride-separated access spans

A pointer's exact start does not guarantee that its entire access fits in the
address space. A two-byte access at 255 in an eight-bit space also touches zero.
Stride reasoning about ordinary integer intervals therefore needs a bound on
each complete span, using its own width.

`span_in_space` connects the existing circular footprint to integer bounds when
`start + width ≤ 2^n`. If two such spans overlap, their start difference lies
strictly between `-readerWidth` and `writerWidth`. Endpoints are excluded:
adjacent spans touch but do not overlap.

## Separation rule

Suppose the start difference has the form `g*m + D`. If no integer `m` puts that
value in the open overlap interval, the spans are disjoint.
`separate_of_stride_gap` proves this sufficient condition. It does not assert a
converse for fixed addresses: a congruence class may contain an overlapping
difference even though the actual start difference is disjoint.

For two same-base index terms, `index_spans_separate` obtains the exact starts
from their separate in-space bounds and uses

```
D = (c₂ + K₂) - (c₁ + K₁).
```

The variable-sum difference must be divisible by `g`. Constants and `K` remain
integers, without reduction modulo the address space; `g` need not divide `2^n`.
`Term.wide_stride_skip` then connects this result to wide read-over-write and
removes the disjoint write from the read.

Both lower bounds and both full-span upper bounds are explicit premises. This
increment does not derive them from A-INB, prove frontend instrumentation, or
compose chains of promised nodes. It also does not implement the numerical
search for an integer in the overlap interval.

## Relation to the design

Reference: sea-mlir `0870370`, `docs/design/PtrIndex.md` section 5. The logical
no-overlap test is formalized as a sufficient condition. The design's phrase
“spans are disjoint iff no integer m …” should be read as a uniform exclusion
test over the possible differences, not an iff for one fixed assignment. The
examples show this distinction: starts 0 and 16 with byte widths are disjoint,
but their class `8*m` also contains zero. No production rule is changed here.

This theorem supplies the memory equation for a stride-separated wide read.
It does not claim that the ordinary C++ wide-read path currently applies it:
the previously inspected SeaM R-ABORT rule is the narrower byte StoreMap case.

## Validation

```sh
lake build SeaMTest.Pointer.Index.StrideSpans
```

All 11 declarations pass the axiom audit; both modules have complete empty Lean
diagnostics. Examples include unequal widths two and three in distinct stride
classes modulo eight, compilation transport under the stated premises, adjacent
endpoints, a wrapping-span counterexample and the distinction between sufficient
and necessary conditions. Existing semantics were not changed; no new production
firing or conformance run is claimed.
