# Validation and trust boundary

The project pins Lean 4.35.0 and has no external package dependencies.
Reproduce the current checks from the repository root:

```sh
just check
```

The axiom gate (`scripts/AxiomGate.lean`) checks every constant under `SeaM.`
and `SeaMTest.`, so it covers both library results and the boundary examples;
only `propext`, `Quot.sound`, and `Classical.choice` may occur. No `sorry`, custom
semantic axiom or `native_decide` is used in these proofs.

## What each check establishes

| Evidence | Establishes | Does not establish |
| --- | --- | --- |
| General Lean proofs | Stated identities/implications for every input satisfying their hypotheses | Intended semantics or C++ implementation refinement |
| Kernel-reduced examples | Concrete boundary behavior and counterexamples to omitted premises | General correctness or complete operator coverage |
| Axiom gate | Dependencies of listed results | That every relevant theorem is listed, or its statement is the desired claim |

Examples exercise circular overlap, full-circle widths, nondivisor widths,
copy snapshots, shared havoc memories, alignment transfer, StoreMap duplicate
chronology and nested operands, and InitialWords direction/premise boundaries.
Their names and imports are collected in [SeaMTest.lean](../SeaMTest.lean).

## Executable correspondence experiment

An earlier executable correspondence experiment, outside this repository,
compared sea-mlir programs with Lean evaluation of exported OpSem terms. It is
not shipped and its results are not evidence for this release; the shipped suite
is `conformance/` (see `conformance/README.md`).

## Known gaps

`validation/closure/theorem-map.json` maps each C++ rewrite label to Lean
theorems. An entry can carry marks that say where the mapping is incomplete.
`just coverage` counts and lists them (`validation/closure/inventory.py`
documents the format):

- `awaiting-replay`: the theorems' guard cannot be compared with the C++
  firing condition by reading, so the match awaits replay of the real rule.
- `gap`: a known mismatch in shape or in firing. A rewrite that loses or
  creates a reading a consumer can see needs this mark, and the inventory
  fails without it.
- `reading`: the accesses (provenance, offset, cells) a premise consumer reads
  off the rewritten term, and whether the rewrite keeps, loses or creates them.
- `judged_at` (every entry): the sea-mlir commit at which the parity mark was
  judged. `just coverage --rev <pin>` lists the entries judged at another
  commit, and as "to recheck" those whose cited C++ sources changed between
  `judged_at` and the pin; `--strict-judged` makes that list an error.

A `gap` on a created reading does not by itself mean the C++ is unsound: the
Lean program reading is narrower than the rewrite. A row says when it is; the
view that `ptr.load-resolve` creates is the pointer's run-time object only
under the named assumptions `ptr-meta-intact` and `ptr-int-copy-inb`.

The premises A-SEP, A-NULL and A-NOWRAP that an unsat `--check-inb` job
discharges hold over the accesses labelled with each pointer's run-time
(metadata) object. SeaM decides by the syntactic view of a pointer. The two
agree under the `view-provenance` assumption
(`validation/closure/assumptions.json`). It did not hold at sea-mlir a8ea692:
a pointer whose view named another object than its own could make a `--seam`
answer a wrong unsat while the job reported every premise discharged. At
82b3982 a decision reads a view base only when it is the pointer's metadata
provenance, and `ite.same` keeps a branch only under the canonical-form,
provenance (at the root and, by `canonKeepSums`, at every position) and access
guard; this is read against the Lean shapes (`provO`,
`sim_ite_same_then_canon`, `provO_eq_of_canon`, `provLe_of_canon`), not proved
of the C++. The
exception is a pointer rebuilt from loaded bytes (`ptr.load-resolve`): its
provenance is the stored pointer's, which is the loaded pointer's metadata
object only under `ptr-meta-intact` (the default `--ptr-meta-addr=off`) or
`ptr-int-copy-inb` (`--ptr-meta-addr=check`); the job names each in
`check-inb.discharges under=`. It does not name `ptr-meta-intact` when the
default zero root companions (`--ptr-meta-root=zero`) and a program with no
integer write and no partial pointer write into a pointer-holding memory
establish it by syntax: that case rests on the lowering's invariant, read and
not proved, and on the align annotations of the aligned pointer writes, which
sea-mlir trusts as every front-end annotation (counted, not named in
`under=`, discharged by a `--check-align` job). The ledger fails on a row whose reading consumes or creates a
provenance and does not carry `view-provenance`, and on a `ptr.load-resolve`
row that does not carry both load-gain assumptions.

Sites without a label are listed in `validation/closure/sites.json`; those
with no theorem stay unmapped.

## Evidence handling

Old evidence is not kept; this document describes current validation only.

A successful axiom
check must not be confused with a successful source scan.
