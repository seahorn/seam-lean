# Implementation connection

The proofs establish meanings and equations for SeaM terms. To use them as
assurance for the implementation, we need two further connections: production
must construct terms with those meanings, and each applied rewrite must
satisfy its premises. Executable conformance addresses the first connection;
rule correspondence addresses the second.

## Executable conformance

The tests run a concrete program through the interpreter and export the
terms built by production OpSem. Lean evaluates those exported terms and
compiles them using the formalized translation. The harness compares every
executed scalar/address result and each load's memory probe. Memory probes
matter: a correct final scalar could otherwise hide an incorrect memory term.

Raw lanes disable rewriting so that semantic comparisons do not depend on a
simplifier repairing or hiding a discrepancy. Separate lanes and earlier
experiments exercise selected rewrites. These are distinct evidence classes.

The current suite and its lanes are described in
`conformance/README.md`. A pre-release experiment also
ran companion batches (companion roots and stores, companion copies and
companion CFG joins).
That experiment is not shipped, and its results are not evidence for this
release: the companion sources and targets await conformance evidence
(`conformance/coverage.json`, lane `companion`).

## What these checks establish

Conformance can expose a wrong byte order, a wraparound error, an updated
source used in place of a snapshot, or a bad binding when that mistake affects
an observation. Valid-syntax corruption controls verify
that the harness detects selected disagreements after Lean runs successfully.
Malformed-input controls require the intended rejection message, so an
unrelated failure cannot count as success.

The comparisons are finite execution evidence. They rely on the interpreter,
export/import adapters and compiled Lean evaluator. They do not prove every
semantic case or produce a kernel proof of C++ behavior.

## Rules and premises

The coverage inventory maps production rule families to logical equations.
Some equations apply directly to pointer terms; others use byte expansion,
range readers or StoreMap expansion. Those mathematical translations have
preservation theorems. Their C++ recognizers, data structures and scheduling
algorithms remain outside the proofs.

| Fact needed by a rule | What the model supplies | What remains external |
|---|---|---|
| Equal addresses or disjoint spans | Conditional rewrite equations and decision schemas | Extracting the right terms and deciding the premises |
| Different objects | Separation under non-wrapping placement and full-access bounds | Frontend layout facts, registry validity and A-INB instrumentation |
| Alignment or no-wrap index promise | Equations under explicit promises | Establishing the promise and using its correct path scope |
| Copy or havoc source | Snapshot and shared-memory semantics | Exporting the intended source version and sharing |
| Companion reconstruction | Exact guard and address-preserving compilation | Historical metadata correctness and nested keyed dependencies |

A successful conformance run does not discharge these premises universally.
[PointerConcatWitness](../SeaMTest/Pointer/ConcatWitness.lean) proves the
concat resolution step for the recorded witness shape; no current batch checks
exported firings against it. There is no general
firing-proof importer. Likewise, proving that a normal form would
justify a decision does not prove the completeness of the production
normalizer. The equations decide address equality under their stated
premises; no completeness result is claimed.

## Audit boundary

The pointer source, one-level companion source, their evaluators, observation
function and compilation statements form the logical boundary to read first.
The Syntax and Definitions references expose them. The rule reference groups
the equations by the facts they use, with full sources available beside the
manual. The older byte-memory core remains the foundation of the lowering.
The next chapter, the trust ledger, sorts every part of the soundness claim
by the evidence behind it: kernel proofs, reading, conformance tests, rule
parity and named assumptions.

Excluded extensions are arbitrary nested companion loads, identity-keyed
metadata storage, metadata-preserving reconstruction, final keyed-array
elimination and verification of C++ expression DAGs or caches. InitialWords
has its own encoding/replay contracts and remains a separate supplement.
