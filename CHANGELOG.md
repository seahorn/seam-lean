# Changelog

## 0.9.0

- The model is pinned to sea-mlir v0.9.0 (23fcb30b), which moves LLVM to
  3ef8b8cd3ba3 and z3 to 5.5.0 and changes no rule code. The committed
  evidence (pointer suite, solver lanes, Replay A) is recorded again at
  this pin, with the same counts as at 0.8.0. The theorem-map counts are
  unchanged: 216 labels (137 parity-equal, 51 awaiting replay, 28 with a
  gap), 57 excluded and 15 known gaps.

## 0.8.0

- The model is pinned to sea-mlir v0.8.0 (282d7a07). The committed
  conformance evidence (pointer suite, solver lanes, Replay A) is recorded
  again at this pin. The firing, label, premise and control counts are
  the same as at v0.7.1. One firing no longer lists `bv.ac.mul` among its
  rules, so that label's count drops from 96 to 92 in the default lanes
  and from 64 to 61 in the stride lanes; the firing's terms are unchanged.
- `add.cancel-neg` (a summand and its negation `0 - x` drop from a flat
  sum; `Target.addList_cancel_neg`) and `ptrindex.cancel-neg` (an index
  pair of the same stride whose scales are `x` and `0 - x` drops;
  `IndexNormalization.index_cancel_neg` and `index_cancel_neg_rev`) are
  proved. The scalar step creates a provenance reading, a known gap with
  its control; the stride condition has its control
  `cancelNeg_stride_needed`.
- The pair-keyed shadow rules (`shadow.key-apart`, `shadow.key-eq`,
  `shadow.key-in`, `shadow.key-in-low`, `shadow.key-in-residue`,
  `shadow.key-copy`, `shadow.key-index`) are known gaps, a new class of
  `exclusions.json` that the trust ledger counts on its own: rewrites with
  no Lean model. seam-lean has no pair-keyed shadow model; it is planned
  together with the exporter's shadow nodes. `vc.box-set`, an error that
  stops the run, is excluded.
- The rules of the SeaM term `mgen`, which sea-vc `--seam` builds for a
  `sea.box.set` since sea-mlir #225 (`row.mgen-hit`, `row.mgen-skip`,
  `row.mgen-skip-unaligned`, `row.mgen`, `row.mgen-split`,
  `mem.gen-const`, and the decisions `mem.gen-aligned-shape` and
  `mem.gen-unaligned`), are known gaps: seam-lean has no model of `mgen`,
  and sea-seam-export refuses it. `mgen.t.`, the name of the term's index
  constant, is excluded.
- The four `vc.ackermann-*-pairs` labels are mapped, awaiting replay.
- The theorem map covers 216 C++ rewrite labels: 137 judged equal to the
  C++ firing condition, 51 awaiting replay of the real rule, 28 with a
  known gap; 57 labels are excluded (they rewrite nothing) and 15 are
  known gaps with no Lean model.
- `just` recipes that take arguments pass each one through quoted, so an
  argument with spaces or parentheses (a Replay A `--note`, say) survives.

## 0.7.1

The first public release of seam-lean: a Lean model of SeaM, the memory
rewriter of [sea-mlir](https://github.com/seahorn/sea-mlir), with proofs
that its rewrite rules are sound, and the harnesses that compare the model
with sea-mlir. It is a research prototype; names and statements may change
between 0.x releases. The version is that of the sea-mlir release the
model is pinned to.

### What is in it

- **The library** (`SeaM/`): the semantics of SeaM terms over byte
  memories with modular addresses: wide accesses, ranges (set, copy,
  havoc, fill), StoreMaps, opaque pointers and one-level companions, and
  the solver target `Target.eval`. The rewrite rules are proved sound with
  respect to lowering: rewriting a term and then lowering it gives the same
  value as lowering it directly, whenever the rule premises hold.
- **The object reading** (`SeaM/Object/`): a second semantics that gives
  each object its own memory, so the object-separation rules hold with no
  premise about the accesses, and the `bridge` theorem that relates it to the flat reading.
- **The solver boundary** (`SeaM/Boundary/`, `SeaM/Passes/`,
  `SeaM/Target/`): Ackermann reduction, fold-top-eqs, wide expansion and
  the scalar and bit-vector rules on the target, and models of passes such
  as memory widening.
- **InitialWords** (`SeaM/InitialWords/`): separate encoding and
  model-replay contracts.
- **Examples and controls** (`SeaMTest/`): boundary examples and negative
  controls that show which premises a rule needs.
- **The audit** (`audit/`, `scripts/AxiomGate.lean`): the audit tiers and
  their surfaces, and an axiom gate that admits only `propext`,
  `Classical.choice` and `Quot.sound`.
- **Conformance** (`conformance/`): the pointer suite compares Lean
  evaluation of exported SeaM terms with `sea-run`; the solver lane
  compares `Target.eval` with sea-mlir's `Expr`-to-z3 path and with z3;
  the coverage gate checks which constructors the cases reach.
- **Parity** (`validation/closure/`): a map from each C++ rewrite label to
  the Lean theorems that cover it, a classification of every sea-mlir
  source file and unlabelled decision site, and the trust ledger
  generated from them.
- **Replay A and fuzzing** (`m3/`, `validation/fuzz/`): each exported rule
  firing proved in Lean with `bv_decide`, and differential fuzzing of
  `sea-vc --seam`.
- **The manual** (`docs/verso/`): a Verso manual of the semantics, the
  rules, the soundness theorem, the correspondence with the C++ and the
  trust ledger, published on GitHub Pages at
  <https://seahorn.github.io/seam-lean/>.

### Which sea-mlir it follows

- The model is pinned to sea-mlir v0.7.1 (ed05bc4); `conformance/pin.json`
  records the commit. The committed conformance evidence was recorded at it.
- The theorem map covers 210 C++ rewrite labels: 136 judged equal to the
  C++ firing condition, 47 awaiting replay of the real rule, 27 with a
  known gap.
