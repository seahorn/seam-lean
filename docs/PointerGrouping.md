# Same-value read grouping

Several writes of one value can produce a read expression of the form
`ite(c₁, v, ite(c₂, v, … z))`. Grouping replaces it with
`ite(c₁ ∨ c₂ ∨ …, v, z)`. The guards may overlap: every successful branch
returns the same value, so their priority no longer matters. Priority still
matters across a write of a different value.

## Boolean equation

`Term.sameValueRun v z cs` constructs the nested ITEs in newest-first order.
`Term.anyGuard cs` expresses disjunction as `boolOr` folded from the left,
the importer's reading of an exported n-ary `or`. `Term.same_value_group` proves the equation for any result sort and
any finite list of guards. `Term.same_value_hit` proves that a run whose
fallback is also `v` always returns `v`.

These are syntax macros and logical equations. They neither add a semantic
operation nor implement a production grouping algorithm.

## Byte-memory reads

`GroupedRead P q v m cs z` supplies the memory facts needed before grouping.
It describes a read of `m` at `q`, with common byte value `v`, retained guards
`cs`, and fallback `z`. Its four cases are:

- Stop at the current memory: the fallback is its read at `q`.
- Stop at a known hit writing `v`: the fallback is `v`.
- Retain a write of `v`: its guard must equal address equality under `P`.
- Skip a write of any value: its address must differ from `q` under `P`.

`GroupedRead.expand` proves the resulting nested read branches using the
existing read-over-write rules. `GroupedRead.sound` then applies the Boolean
grouping equation. One predicate `P` covers the whole certificate; any fact
implied by `P` can justify any step. A checker must ensure that the recorded
premise implies every fact used by the certificate. The certificate itself
neither assigns premises to individual writes nor enforces a production walk.

This statement concerns byte `store` and `select`. There is no wide-store
merging claim and no alignment, no-wrap or object-disjointness assumption.
If a decision uses object separation or layout, the relevant address fact
must first be justified under the stated premises.

## StoreMap runs

`Entries.prependSame` prepends a newest-first sequence of offsets carrying
one value. `Term.smap_same_run` connects its lookup semantics to the nested
ITE expression; `Term.smap_same_group` groups those branches. Keys are modular,
so neither distinct raw offsets nor uniqueness of normalized keys is required.
The untouched tail remains a StoreMap read, preserving its newest-entry priority.

For grouping a run inside a larger read expression, constructor congruence
carries the Boolean equation through the surrounding ITEs. Selection or pruning
of entries is separate: this theorem does not certify a StoreMap scan algorithm.
A run below another value follows by `smap_same_run` on a singleton entry,
then `ite_congr` and `smap_same_group` on its fallback.

Production compares `IS_OVERLAP(ptrAt(b, k), q)` for an entry. At unit width,
this is the same equation as our offset guard, `addr(q) - addr(b) = ofInt(k)`:
subtracting the base turns address equality into offset equality modulo `2^n`.
`Term.smap_stride_skip` and `smap_stride_skip_promised` cover skipping the
newest entry using stride separation. General typed StoreMap entry hit/skip
and retained-guard equations are now supplied in [PointerEntryRules.md](PointerEntryRules.md).
The production pruning algorithm and its inferred premises remain outside scope.

## Production correspondence

The production reference is sea-mlir `0870370`, `SeaMRules.hh::row` and
`rowStoreMap`, counters `row.store-group` and `row.smap-group`.
The former retains equal-value writes, may skip writes decided apart, and may
terminate at an equal-value hit. Below the top write it refuses decisions that
need additional premises. Our certificate instead states all required facts
explicitly under `P`; it does not model the walk or enforce that strategy.

For a store chain, `accessSpans` records the read and top write only. An older
write's A-INB condition cannot justify a skip unless the recorded premise
already implies the needed address inequality. For a StoreMap, the recorded
premise covers every entry. This explains why the two production walks use
different restrictions on decisions.

The grouping counters are bookkeeping, not trail rule names. Exported firings
use `row.store` or `row.smap-abort`, with a grouped RHS of the form
`ite(or(c₁, …, cₖ), v, fallback)`. The importer left-folds OR into `boolOr`, which is `anyGuard`; `test_import_or.py`
checks the syntax and truth table. The fixture uses newest-first walk order.
A reordered guard list fails closed today; no permutation matcher is claimed.

Production also groups `select`/`store` chains whose cells are wider than a
byte. `GroupedRead` covers byte cells; `same_value_group` covers the Boolean
part at any result sort. This differs from merging byte-overlapping `wstore`
operations, for which this increment makes no claim.

The StoreMap path groups consecutive equal-valued residual ITE branches.
`same_value_group` is their scalar equation, and `smap_same_group` connects a
contiguous run directly to the modeled StoreMap semantics. This does not prove
that C++ selected the right residual entries, generated equivalent guards, or
recorded every premise. A conformance fixture recorded a `row.store`
grouping firing; see below.

## Validation

```sh
lake build SeaMTest.Pointer.Grouping
```

The examples include a universally quantified compiled two-store result, a skip
across another value with an explicit premise, termination at an older hit, and
StoreMap offsets `1`, `257`, `-255` at width eight. Counterexamples reject crossing
an unjustified different-value write and combining unequal branch results.
In particular, `no_certificate_across_other_value` rules out every guard list
for the crossing example under `True`, and `no_two_value_grouping` refutes the
universal two-value grouping law. `wrapping_keys_coincide` computes that the
three example offsets normalize to the same key.
That conformance follow-up used two symbolic stores of byte 7 over
a constant byte-19 memory. Six runs cover newest hit, older hit and miss in
raw-wide and seam-wide-inb0 lanes. All three rules-lane exports carry a grouped
`row.store` firing with premise `true`, no premise flags and one-unit cells.
Generated Lean terms instantiate `GroupingExamples.two_stores` directly,
including the imported OR. Thus `P = True` matches this firing's
recorded regime; this fixture does not exercise a conditional A-INB skip.

That follow-up's check script is not kept.

```sh
python3 -m unittest discover -s validation -p test_import_or.py
```

The importer test checks all eight truth assignments of a three-guard OR and its
definitional equality to `anyGuard`.

All 16 theorem declarations are covered by the axiom gate.
