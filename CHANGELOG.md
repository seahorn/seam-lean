# Changelog

## Unreleased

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
