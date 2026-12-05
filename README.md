<p align="center">
  <img src="docs/assets/banner.svg" alt="seam-lean: the SeaM rewriter, proved in Lean" width="640">
</p>

<p align="center">
  <b>A Lean model of SeaM, the memory rewriter of sea-mlir, with proofs that its rewrite rules are sound.</b><br>
  Flat and object semantics · rewrite soundness · conformance with sea-mlir
</p>

<p align="center">
  <a href="https://seahorn.github.io/seam-lean/"><img src="https://img.shields.io/badge/docs-seahorn.github.io%2Fseam--lean-blue" alt="Documentation"></a>
  <a href="https://github.com/seahorn/seam-lean/actions/workflows/ci.yml"><img src="https://github.com/seahorn/seam-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-green" alt="License: Apache-2.0 WITH LLVM-exception"></a>
  <a href="https://github.com/seahorn/sea-mlir"><img src="https://img.shields.io/badge/proofs%20for-sea--mlir-lightgrey" alt="sea-mlir"></a>
</p>

---

[sea-mlir](https://github.com/seahorn/sea-mlir) checks programs by
turning them into solver formulas. Memory makes those formulas hard: a
load must be compared with every store before it. SeaM rewrites a memory
formula before the solver sees it. It drops stores that cannot reach a
load and resolves the loads it can decide. Each rule claims that a
rewrite keeps the formula's meaning, often only under premises about the
program, such as "this access stays inside its object".

seam-lean states the meaning of SeaM terms in Lean and proves the rules.
The main theorem says that rewriting a term and then lowering it to
bit-vectors gives the same value as lowering it directly, whenever the
rule premises hold.

seam-lean is a model of specified operations and rule shapes. It is not
a proof of the C++ implementation or of the whole verification pipeline.

## What it is for

- **Reading the semantics.** The manual defines byte memories, wide
  accesses, ranges, StoreMaps and pointers, and explains each rule family
  through its equations and premises.
- **Trusting the rewriter.** Each C++ rewrite label maps to Lean
  theorems or to an exclusion with its reason. The manual's trust ledger
  sorts every part of the soundness claim by the evidence behind it: a
  kernel-checked proof, a statement a person reads, a conformance test, a
  review of the C++ guard, or a stated assumption.
- **Following sea-mlir as it changes.** `just coverage` compares the
  theorem map with a sea-mlir checkout. It lists the rewrite labels that
  no theorem covers and the parity judgments whose C++ source changed
  since they were made.

## A taste

SeaM terms have two readings. The flat reading has one memory indexed by
address, as the solver sees it. There, a store to one object can reach
another, so skipping a store needs premises: each access stays inside its
object, and the objects do not overlap.

```lean
-- SeaM/Pointer/Rules.lean
theorem Term.row_skip_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size 1 ∧
                rangeCond B.base (q.eval ρ).addr B.size 1)
      (.select (.store m p v) q) (.select m q)
```

The object reading gives each object its own memory. A read through `q`
skips a store through `p` whenever the two pointers come from different
objects, with no premise about the program's accesses:

```lean
-- SeaM/Object/Bridge.lean
theorem row_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.select (.store m p v) q) = evalO B own ρ (.select m q)
```

The theorem `bridge` in the same file shows that the two readings agree
when every access stays inside its object.

## Where to read next

- [The manual](https://seahorn.github.io/seam-lean/): the semantics, the
  syntax, the rewrite rules, the soundness theorem, the correspondence with the C++ and the
  trust ledger, with statements and examples checked by Lean. Its source
  is in [docs/verso](docs/verso).
- [docs/Details.md](docs/Details.md): the layout of the repository, the
  sea-mlir pin and what changed between pins, and every check.
- [docs/Validation.md](docs/Validation.md): what each kind of evidence
  establishes, and the known gaps.
- [docs/Release.md](docs/Release.md): the gates a release passes.

## Build and check

Lean 4.35.0, no other dependencies:

```sh
lake build
```

With [just](https://github.com/casey/just):

```sh
just check   # build, axiom gate, audit surfaces, unit tests,
             # conformance coverage, manual
```

The manual build needs a Verso checkout next to this one; see
[docs/verso/README.md](docs/verso/README.md).

## Status

A research prototype; names and statements may change between 0.x
releases. seam-lean 0.7.1 follows sea-mlir v0.7.1.
<!-- TODO(v0.8.0-tag): pin.json is provisional; update at the v0.8.0 tag. -->
`conformance/pin.json` records the exact commit; on main it is the
provisional sea-mlir ad732ed, ahead of v0.8.0.

## Authors

seam-lean was developed with an AI coding agent: **Claude** (Claude Code,
by Anthropic) wrote most of the proofs, code, tests and documentation,
under the direction of [Arie Gurfinkel](https://ece.uwaterloo.ca/~agurfink/)
(University of Waterloo), who designed seam-lean and leads the project.
See [AUTHORS](AUTHORS).

This work is supported by Anthropic through the Claude Team plan for
scientists, which provides access to Claude. Anthropic does not endorse
this project. Claude is a trademark of Anthropic.

## License

Apache License v2.0 with LLVM Exceptions
(SPDX `Apache-2.0 WITH LLVM-exception`); see [LICENSE](LICENSE) and
[AUTHORS](AUTHORS).
