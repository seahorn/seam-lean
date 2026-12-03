# One-level companion loads

The keyed-memory compiler previously stopped at the address of a cell. A
companion load needs to use that cell as a pointer operand: compare its address
with the loaded data bits, then return either the cell or a raw pointer. This
layer supplies that missing connection without changing the existing Term AST.

## Consumer syntax

`CompanionExpr` embeds existing Boolean, BV and pointer terms, adds a keyed
read, and builds equality, ITE, to-bits and from-bits expressions around them.
Its `read` constructor takes a `KeyedExpr` and an existing scalar pointer key.
All operands inside that memory also use existing scalar terms. Consequently,
a companion read cannot supply another read's key or a keyed store's value.
Several reads can still appear in one Boolean expression and share root arrays.

The follow-up [pointer consumers](PointerCompanionConsumers.md) adds ptrEq
and diff over these loaded pointers, with guarded substitution and explicit
object-separation premises. There is still no unitOverlap, index or data-memory
access through a CompanionExpr pointer. Returned records cannot yet supply the
next access address, and no historical provenance is established.

The separate wrapper keeps the established scalar and memory languages intact.
It is a deliberately small consumer language, not a new general-purpose scalar
AST. Scalar data-memory loads may be embedded as BV terms, so the data bits and
the companion read are interpreted in the same source environment.

## Compilation

`CompanionTarget` embeds scalar targets and compiled keyed reads, with equality
and ITE to connect them. Pointer records erase to addresses; conversion to and
from bits therefore disappears at this boundary. `compile_correct` proves that
compilation preserves the observation of every expression under related scalar
environments and erased keyed roots.

`sat_iff` supplies both model directions for every Boolean query in this
language. All reads share one keyed environment on each side. Lifting target
roots back to raw pointers establishes the reverse direction for address-level
queries; it makes no promise to reconstruct metadata constraints.

## The three modes

`guard m key bits` compares the companion cell's address to the data bits.
`guard_iff` identifies its meaning with address agreement.

`exactLoad` returns the cell when the guard passes and a raw pointer otherwise.
`exact_address` proves its address always equals the data bits; `exact_compiled`
connects this result to the target. `exact_record` proves the stronger source
fact: when the guard passes, the result is the entire keyed
cell record, including metadata. It does not establish that the record is the
historically last pointer stored, or that its metadata is valid for a later
object decision. Those require their own premises.

Assume mode is the bare `read`. `assume_compiled` replaces its address with the
data bits only under explicit address agreement. Check mode's failed-guard
query is now expressible in this syntax. The examples prove that its meaning
is `path ∧ cell.addr ≠ bits`, then apply `sat_iff`. This models the query's
meaning, not production's path instrumentation or guarantee discharge.

Production checks `sides ∧ OR_i(path_i ∧ NOT guard_i)` over all split loads,
with program assertions dropped. The one-load example is the single-disjunct
case with sides folded into path. Nested ITEs express the general finite
Boolean combination, and `sat_iff` covers it with one shared keyed environment.
A fresh, unconstrained root cell can give a spurious satisfying violation;
a SAT answer alone does not establish an execution-level A-PTRINT violation.
At 0870370 production reports a SAT check as not discharged.
Only an UNSAT discharge carries the claimed assurance without further root
constraints or validation of the counterexample.

`exactLoad_is_companion_term` and `guard_is_PtrIntAgreement` explicitly bridge
the wrapper to the earlier scalar laws under equality between the scalar
candidate's evaluated record and the keyed cell. `modes_agree_iff_guard` states
that exact and assume results are the same record exactly when the guard passes;
the compiled conclusions therefore agree under that same address premise.

Production reference: sea-mlir 0870370,
`OpSem.cpp:1357-1381`, `OpSem.h:135-141`; query assembly is
`VCGen.cpp:222-227` and `OpSem.cpp:645-649`. The new
syntax connects the same exact/assume/check forms previously described in
PointerCompanion.md. It does not verify the companion producer or any rule
that infers provenance from the result.

## Checks and boundaries

```sh
lake build SeaMTest.Pointer.Companion.Load
```

The 17 declarations are audited with standard Lean axioms only; both modules
have complete empty Lean diagnostics. Examples distinguish stale exact/assume
results, check a rejected guard, preserve a matching cell's metadata, and use
two reads of one shared root in a compiled query.

Root arrays remain in the target. Serialization, executable conformance,
Ackermann elimination and arbitrary dependencies through companion reads are
not supplied by this increment. The wrapper has no connection to the existing
export importer yet; its compiler theorem is entirely logical.
