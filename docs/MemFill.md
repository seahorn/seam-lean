# Constant-data fill (`MFILL`)

sea-mlir's `sea.mem.fill` writes a list of constant bytes at a destination,
as a global initializer does (`docs/design/MemFill.md` at sea-mlir cfe9cc3).
Without `--seam`, `sea-expand-mem-fill` turns each fill into one store per cell
(per byte on a byte memory), in order, so a 4 KiB initializer becomes 4096
nested stores. Since sea-mlir v0.6.1 (cfe9cc3), `--seam` keeps a fill of a byte
memory as one term, `mfill(M, d, n, data)`, and reads through it by its own
rules. This model specified the term first; the C++ followed it.

## Meaning

`rangeFill m d data` (`SeaM/MemOps/Basic.lean`) is the memory after the fill.
The cell at circular distance `k` from `d` holds byte `k` of the data when
`k < data.length`, and keeps its old value otherwise. The op verifier
(`sea::verifyMemFillData`, `lib/Dialect/Sea/SeaOps.cpp` at cfe9cc3) requires
`data.length < 2 ^ n`. Under that bound the fill writes exactly the circular
range `inRange d (BitVec.ofNat n data.length)` (`inRange_fillLength`), so the
footprint lemmas of the other range operations apply to it.

## Scope

- Byte memories only. Word layouts, where a cell holds several bytes, are out
  of scope.
- The data is full bytes, as in the implemented op (a dense integer
  attribute). The design note's undefined-byte holes are not modeled.
- The main use is a global initializer: the destination is a fixed pointer and
  the data is known. Read rules therefore cover reads whose offset from the
  destination is decided. Every other read keeps the store expansion, as
  `row.mfill-expand` does; the expansion theorem justifies that fallback.

The term exists in the pointer language (`Pointer.Term.mfill`, which erases
to it), the map language (`MapExpr.mfill`, which expands to it) and the range
language (`RangeExpr.mfill`). The destination of `Term.mfill` is any pointer
term; for a global it is the erased segment `obj.k` plus a numeral, and a rule
that reads the object's address names the layout fact.

## Theorems

Pieces, in `SeaM/MemOps/Basic.lean`:

- `rangeFill_eq_fillStores`: a fill equals the in-order store chain that
  `sea-expand-mem-fill` emits on a byte memory, when
  `data.length ≤ 2 ^ n`. The bound is needed: past `2 ^ n` bytes the chain
  wraps and a later store overwrites an earlier byte, while the fill keeps the
  earlier one (`SeaM.FillExamples.fill_expansion_needs_bound`).
- `rangeFill_append`: a fill of `xs ++ ys` is a fill of `xs` followed by a
  fill of `ys` at `d + xs.length`, when the two fit the address space
  (control: `fill_split_needs_bound`).
- `rangeFill_replicate`: a fill of `k` copies of one byte is a memset of
  length `k`, when `k < 2 ^ n` (control: `fill_replicate_needs_bound`).
- `rangeFill_take`: only the first `2 ^ n` bytes of the data matter.

Syntax and lowering, in `SeaM/MemOps/Syntax.lean`:

- `RangeExpr.lower` lowers a fill to the store chain of its first `2 ^ n`
  bytes; `RangeExpr.lower_correct` stays total.
- `RangeExpr.lower_mfill`: under the bound, a fill lowers to exactly the
  lowering of its store expansion `RangeExpr.fillStores`, the form sea-mlir's
  VC builds without `--seam` and for `row.mfill-expand`.
- `RangeExpr.eval_mfill_eq_fillStores`: under the bound, a fill means its
  store expansion.

Reads at a decided offset `k` from the destination, in
`SeaM/MemOps/Wide.lean` (namespace `RangeFill` for the syntax forms):

- `wide_fill_hit`, `RangeFill.hit_sound`: a read of `r` bytes inside the data
  (`k + r ≤ data.length`) that does not wrap (`k + r ≤ 2 ^ n`) equals the
  numeral `fillValue data k r` (control: `fill_hit_needs_bound`).
- `wide_fill_skip`, `RangeFill.skip_sound`: a read after the data
  (`data.length ≤ k`) that does not wrap back onto it equals the read of the
  older memory (control: `fill_skip_needs_bound`).
- `wide_fill_skip_of_disjoint`, `RangeFill.skip_disjoint_sound`: the same at
  any address, from a `RangeDisjoint` footprint, so the production-bound
  lemmas apply.
- `wide_fill_mixed`, `RangeFill.mixed_sound`: any read at offset `k` equals
  the pack of its bytes. Byte `i` is the constant data byte when
  `(k + i) mod 2 ^ n < data.length` and a select of the older memory
  otherwise. The numerals decide each choice, so no guard term remains.

`SeaMTest/MemOps/Fill.lean` reads a 4-byte global whole, after its end, and
across its end and its start.

## The rules of sea-mlir v0.6.1

`SeaM/Pointer/MemFill.lean` states each rule of the C++ (`include/sea/Expr/SeaMRules.hh`
at cfe9cc3) as a `Term.ObsEquiv` whose premise is the decision the rule rests on:

- `row.mfill-hit`, `row.mfill-skip`: `Term.mfill_hit`, `Term.mfill_skip` (the
  read at `d + k`, `k` a numeral; control: `skip_needs_bound`).
- `row.mfill-skip-disjoint`: `Term.mfill_skip_disjoint` (the read outside the
  circular range), and the premise-based decisions `Term.mfill_skip_ASep`,
  `Term.mfill_skip_ANull_range`, `Term.mfill_skip_ANull_read`.
- `row.mfill-split`: `Term.mfill_split_dst`, `Term.mfill_split_read`.
- `row.mfill-expand`: `Term.mfill_eq_fillStores`, `Term.select_mfill_expand`,
  for any address terms of the bytes that evaluate to `d + i` (control:
  `expand_needs_addresses`). At the addresses the C++ builds, `d` for byte 0
  and `addressPlus(d, i)` after it (`Term.fillAddr`), `Term.mfill_eq_fillAddr`
  holds with no premise.
- `wide.mfill-hit`, `wide.mfill-skip`, `wide.mfill-skip-disjoint`:
  `Term.wselect_mfill_hit`, `Term.wselect_mfill_skip`,
  `Term.wselect_mfill_skip_disjoint`, `Term.wselect_mfill_skip_ASep` and the
  A-NULL forms. A partial overlap goes through the byte fallback
  (`RangeFill.mixed_sound`).
- `mem.fill-replicate`: `Term.mfill_replicate`, `Term.mfill_splat` (the form
  the rule tests), and `RangeExpr.eval_mfill_replicate`,
  `RangeExpr.eval_mfill_splat`.
- `addr.prune-size0-range` on a fill: `Prune.mfill_prune`,
  `mfill_prune_null`.
- The readings: `Readings.mfill_hit_reading`, `mfill_skip_reading`,
  `wselect_mfill_hit_reading`, `wselect_mfill_skip_reading`,
  `mfill_replicate_reading`.
- The reading of `row.mfill-expand` (`SeaM/Pointer/MemFillReading.lean`): each
  store of the expansion writes inside the fill's write, through the same
  provenance (`Readings.mfill_expand_prov`). Its integer offset is the fill's
  plus `i` (`Readings.mfill_expand_reading`) when `2 * data.length ≤ 2 ^ n`
  and an unflagged destination node `b[xs] + c + K` has `0 ≤ c` and
  `c + data.length ≤ 2 ^ n`. Two cases keep only the provenance:
  - an unflagged node outside that range: `addressPlus` stores `c + i` modulo
    `2 ^ n` (controls: `MemFillReadingExamples.expand_reading_needs_plain_bound`,
    `expand_reading_needs_plain_end`);
  - a promised node with `2 * data.length > 2 ^ n`, which the op verifier
    allows: `addressPlus` reads `i ≥ 2 ^ (n - 1)` signed and stores byte `i`
    at `K + i - 2 ^ n`, outside the fill's span (control:
    `expand_reading_needs_half_bound`). Under A-INB of the fill's write and
    the `--check-inb` object-size bound (objects below `2 ^ (n - 1)` units),
    `Readings.two_mul_width_le_of_AInb_small` gives the bound back.
- The reading of `row.mfill-split` (same file) is kept whole, with no side
  condition. The C++ result is an ite tree over the conditions of `d` and the
  read address, with data bytes and the read below at the read address as
  leaves (`FillLeafTree`). It builds no address term, so it makes only
  accesses of the read it replaces (`Readings.mfill_split_reading`; the
  binary splits `Readings.mfill_split_dst_reading` and
  `Readings.select_ite_reading`). A read below at the fill's destination
  would not keep it (control:
  `MemFillReadingExamples.split_skip_needs_read_address`). In every
  environment the tree's value is a leaf decided on the leaf pair the ite
  conditions select (`FillLeafTree.selects`), and the read of the fill at
  that pair makes only accesses of the original read
  (`Readings.leafPair_accesses`), so the premises the leaf rules consume
  transfer.

The solver boundary removes a read over a fill left in the query by the read
equation `ite((j - d) <u n, lookup(j - d), select(M, j))`, `lookup` an ite
chain over the data. `fillLookup_eq` gives the chain's meaning below the length,
and `rangeFill_readEq` is the equation (`data.length < 2 ^ n`; control:
`fill_readEq_needs_bound`), with the syntax forms
`RangeExpr.select_mfill_readEq` and `Term.select_mfill_readEq` (control:
`readEq_reversed_wrong`).

## Not modeled

The fill rules are theorems about evaluation, not constructors of the rewrite
judgment `RangeRule`. The value theorems of `row.mfill-split` are the binary
splits; the C++ tree also splits an ite of `d` and an ite of the read address
with one condition together (`FillLeafTree.both`), which no value theorem
states; its skip leaves read `select(M, idx)` at the whole read address where
the binary splits give `select(M, j_i)` at the leaf address, equal on the path
but not stated. Both importers translate the exported `mfill` node
(`validation/test_import_mfill.py`); until a conformance run meets a fill,
`conformance/coverage.json` lists `Term.mfill`, `MapExpr.mfill` and
`RangeExpr.mfill` as awaiting evidence.
