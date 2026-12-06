# Replay A: proving the rewriter's rule firings

The C++ rewriter of sea-mlir records each rule application as a *firing*:
a premise and two raw SeaM terms, with the claim `premise -> lhs = rhs`
(pointers compared by address, memories cell by cell). Replay A states every
firing as a Lean theorem about the raw pointer semantics of `SeaM.Pointer` and
proves it with `bv_decide`. A firing that `bv_decide` refutes is a rewrite
the semantics does not allow.

This is an experiment. It is not part of `just check`.

## Running it

```sh
just replay-a --build ../sea-mlir-conf/build-release
just replay-a --program storemap --lane seam      # one program, one lane
just replay-a --evidence m3/evidence/replay-a.json
```

The driver `replay_a.py` exports each program in four lanes
(`seam-wide-inb0`, `seam-inb0`, and the premise lanes `seam-wide`, `seam`),
writes one Lean file per program and lane to `m3/results/`, runs
`lake env lean` on it, and writes `rows.json` (one row per firing) and
`summary.json`. Addresses are 8 bits wide.

The programs are the conformance fixtures (`conformance/cases`,
`conformance/pointer/cases`) and the programs in `programs/`: rule probes,
and reduced reproducers. Six of them are sea-mlir test programs; each names
its source in its first line.

## What a firing's theorem says

For a firing with terms `lhs`, `rhs` and `premise`, the theorem is

```lean
theorem holds : Term.ObsEquiv (fun ρ => premise.eval ρ = true) lhs rhs
```

`Term.ObsEquiv` (in `SeaM/Pointer/Syntax.lean`) quantifies over every
environment `ρ`, so every term variable is free: integers, Booleans, pointers
(with any base, displacement and metadata) and memories. The importer is the
conformance importer's `TermEmitter` (`validation/import_export.py`) with no
input bindings; Python translates syntax and evaluates nothing. The export is
schema 5: an object is a `segment` node with its address, which the importer
reads as its twin constant `obj.<k>`, free like any variable. A firing that
names `LAYOUT` is stated under the layout facts `addr(obj.<k>) = a` of the
segments in its terms (`View.layoutFact`), conjoined to its premise. At
sea-mlir cfe9cc3 the exported premise of a `LAYOUT` firing already states
these facts, and the replay conjoins them again. The premise satisfiability
check covers the conjoined premise.

The statement is over the source terms, not over their compiled `Target`
form. `compileObservation` rejects memory-sorted terms, so a `Target`
statement could not cover memory firings, and `Term.eval` already unfolds to
bit-vector operations.

## How the proof goes

The proof script is the same for every firing:

1. An introduction lemma per sort (`Replay.of_bv`, `of_bool`, `of_ptr`,
   `of_memory`) restates the observation as an equation at `BitVec` or `Bool`
   type; for a memory it is an equation at a universally quantified address.
2. `simp only` unfolds the term definitions, then `Term.eval` and the memory
   operations (`storeByte`, `writeWide` via `storeBytes`, `readWide`, the
   range operations, StoreMap lookup) into bit-vector terms.
3. Each variable is replaced by a fresh `BitVec` or `Bool`. A pointer
   variable is observed only through its address, which becomes one 8-bit
   vector.
4. Each memory variable becomes a 2048-bit vector `M`, read at address `a`
   as bits `8a .. 8a+7` (`Replay.memOf`). This loses no memory:
   `Replay.memory_cases` proves that every memory over 8-bit addresses has
   this form. Reads at symbolic addresses become shifts, so `bv_decide`
   needs no uninterpreted functions.
5. `bv_decide` closes the goal.

The lemmas are in `Prelude.lean`; each generated file includes its text.
`replay_firing` (also in the prelude) elaborates one theorem and prints its
status, time, error messages and axioms.

## Statuses

| status | meaning |
|---|---|
| `proved` | the theorem checks; its axioms are the standard three plus `bv_decide`'s native certificate check |
| `counterexample` | `bv_decide` refuted the claim and printed an assignment |
| `inconclusive` | `bv_decide` abstracted a term it does not support, so its counterexample may be spurious |
| `failed` | any other error (a gap in the proof script) |
| `vacuous` | the theorem checks, but its premise is unsatisfiable, so it says nothing |
| `skipped` | the replay cannot state the firing (the reason is recorded) |
| `unexpressible` | the export has no term for the firing (`firings_unexpressible`) |

Only `proved` counts as checked. The run fails unless every firing is
`proved` or `unexpressible`.

Labels are attributed over the whole `rules` list: the list is in the
rewriter's counter order, so the first label is not reliably the rule that
fired. A label therefore appears in a proved firing, which does not mean
that this label's rule was the step proved. The summary's
`labels_in_rules` gives, per label, the statuses of the firings that list
it; `labels_in_rules_only_proved_firings` lists the labels that appear only
in proved firings.

Each Lean file also carries negative controls: for the first firing of each
sort, the same `lhs` against a right-hand side that differs when a fresh
variable is nonzero. Every control must give a counterexample; otherwise the
run fails.

## What it trusts

`bv_decide` checks its LRAT certificate by native evaluation
(`Lean.ofReduceBool`); Lean records that as one auxiliary axiom per call.
The owner accepted this for the experiment. A proof may use only these
axioms of its own `bv_decide` calls and the three standard axioms.

The replay also trusts:

- the exporter, to print the terms the rewriter built;
- the Python term translation (`TermEmitter` in
  `validation/import_export.py`), which maps exported terms to `Term`
  syntax. Every export operator has its own `Term` constructor; the
  translation renames, checks widths and left-folds the n-ary `add`, `mul`,
  `concat`, `and` and `or`. It is validated by the concrete conformance
  runs, which compare the same translation against `sea-run`, and by a unit
  test that checks each operator in Lean against `BitVec` at small widths.

Each theorem is an instance at 8-bit addresses. A rewrite that is wrong only
at 32 or 64 bits is outside the claim.

## Results at sea-mlir v0.8.0 (067e18ac)

34 programs in the four default lanes gave 2339 firings with 113 labels,
all proved; 18 program-lane pairs were refused (the lanes' contract, as
below). 88 proved firings rest on a premise (59 A-SEP, 27 LAYOUT, 2 ALIGN);
each premise is satisfiable. All 309 negative controls were refuted.
Median 0.19 s per proof, maximum 6.7 s; 19 minutes in all
(`evidence/replay-a.json`; a second run of the same lanes,
`evidence/replay-a-native-ops.json`, gave the same counts). The three
stride lanes gave 1475 firings with 115 labels, all proved, and 218
refuted controls (`evidence/replay-a-stride-lanes.json`).

## Results at sea-mlir v0.6.1 (cfe9cc3)

34 programs in the four default lanes gave 2132 firings with 111 labels,
all proved; 18 program-lane pairs were refused. 88 proved firings rest on
a premise (59 A-SEP, 27 LAYOUT, 2 ALIGN). All 309 negative controls were
refuted. Median 0.21 s per proof, maximum 6.5 s; 18 minutes in all. The
three stride lanes gave 1323 firings, all proved, and 212 refuted
controls. At the exporter bd59228 the same lanes gave 2158 and 1325
firings over as many labels; `cmp.congruence` (on by default since
19a433a) now fires and `bv.eq.low-zero` no longer does. No program has a fill, so no `mfill`
firing is replayed.

## Results at sea-mlir 0997b89

31 programs in four lanes gave 2086 firings with 111 labels. 18
program-lane pairs were refused by the exporter (12 multi-byte accesses in a
byte-access lane, 6 static out-of-object accesses in a premise lane).

| status | firings |
|---|---|
| proved | 2072 |
| unexpressible | 14 |
| counterexample, inconclusive, failed, vacuous, skipped | 0 |

- 86 proved firings rest on a premise (59 A-SEP, 27 LAYOUT); each premise
  is satisfiable.
- 107 labels appear only in proved firings (attributed over `rules`). Four labels fire only in forms the
  export cannot express: `bv.zext.num`, `bv.sext.num`, `cmp.neq` (no node
  for zext, sext or disequality) and `wide.row-aligned` (its ALIGN premise
  needs `bvand`).
- Per proved firing: median 0.17 s, maximum 6.0 s; 1203 needed the SAT
  solver; the rest closed without a SAT call (by simp or `bv_decide`'s
  preprocessing). The run took 16 minutes, one Lean process at a time,
  mostly in per-file Lean start-up and in the controls and premise checks.
- All 285 negative controls were refuted.

No firing was refuted. Rewrites that fire only under a premise the program
breaks cannot appear: the exporter refuses a premise lane for a program
with a static out-of-object access.

## The stride lanes

R-STRIDE (`row.smap-abort-stride`, `cmp.stride`) fires only in lanes that
turn it on. There are three, one per way of setting the premises and the
access width:

| lane | `sea-vc` command | premises | accesses |
|---|---|---|---|
| `seam-stride` | `--seam --seam-stride` | on | bytes |
| `seam-inb0-stride` | `--seam --seam-premises=0 --seam-stride` | off | bytes |
| `seam-wide-stride` | `--seam --seam-wide --seam-stride` | on | wide |

They and the export nodes `slt`, `sle`, `sext` and `zext`, which the
`PTR-INDEX` premise needs, are in public sea-mlir main (bd59228). The lanes
are not in the default set; run them with

```sh
just replay-a --build ../sea-mlir-conf/build-release \
  --lane seam-stride --lane seam-inb0-stride --lane seam-wide-stride
```

The exporter at bd59228 also prints `ne`, the other
compares, division, remainder, the bitwise operators, the shifts and the
multiplication overflow predicates (`umul_no_overflow`, `smul_no_overflow`,
`smul_no_underflow`), and the importer maps every node to its own `Term`
constructor. The programs now include the three scalar fixtures of the
pointer lane (`scalar-ops`, `bool-ops`, `mul-overflow`), 34 in all.

Over every program (8-bit addresses) the three lanes give 1325 firings,
all proved, none refuted, including `cmp.neq` in `probe-bv` and the
masked address of `wide.row-aligned` (premise `ALIGN`) in `probe-wide`,
which the earlier exporter could not express. All 209 negative controls
were refuted. Median 0.18 s per proof, maximum 6.1 s.
The four default lanes with the same exporter give 2158 firings, all
proved, and 309 refuted controls. Median 0.22 s per proof, maximum 6.0 s.
Among them are 28 firings (7 per lane, from `mul-overflow`: `bool.and`,
`bool.ite-neg-cond`, `bv.ite-merge`, `cmp.bvnum`, `ite.bool`) over the
native multiplication overflow predicates; `bv_decide` proves them through
their double-width bit-vector forms (`bvUMulNoOverflow_eq`,
`bvSMulNoOverflow_eq_slt`, `bvSMulNoUnderflow_eq_slt`).
Refusals are the lanes' contract: the byte lanes refuse a wide access
(`vc.wide-access`), and the premise lanes refuse a program with a static
out-of-object access (`gap-wrap`, `index-absorb`, `stride-entry`).

R-STRIDE fires in `ite-same-flags`, `ptr-via-memory`,
`stride-guarded-premise` and `stride-layout-premise`, the same firing in
each lane, all proved. It rests on the premises `LAYOUT` and `PTR-INDEX`
(bounds stated at 26 bits; each satisfiable). `index-absorb`,
`stride-entry` and `stride-wrap-pos` have no R-STRIDE firing; their other
firings are proved (`index-absorb` and `stride-entry` in `seam-inb0-stride`
only, `stride-wrap-pos` in `seam-wide-stride` only).

## Evidence

`evidence/replay-a.json` is the summary of one run of the default lanes at
sea-mlir v0.8.0 (067e18ac), `evidence/replay-a-stride-lanes.json` of the
three stride lanes and `evidence/replay-a-native-ops.json` of a second
run of the default lanes, both at v0.8.0. The bd59228 and v0.6.1 figures
above are records of earlier runs; their summaries are not kept. Each
summary has the sea-mlir revision, the exporter's hash, the Lean
toolchain's commit (`lean`), the hashes of the programs and the prelude,
and the Lean development by content:
`lean_sources_sha256` and `seam_lean_version`, as in the conformance
manifests ([conformance/README.md](../conformance/README.md)), never a
seam-lean commit id. The generated Lean is not committed.
