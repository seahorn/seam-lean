# Semantic design

The goal is to justify rewriting by preservation of source meaning and then
compose that result with a separately proved compiler:

    premises → evalTarget (compile before) = evalTarget (compile after)

The source and target interpreters are separate definitions. The proofs are
about finite typed trees. They do not establish C++ recognition, traversal,
sharing, memoization, serializer correctness or solver correctness.

## Memory and widths

`Address n = BitVec n`, `Byte = BitVec 8`, and `Memory n = Address n → Byte`.
Addresses wrap modulo 2^n. `Width n` carries a positive natural byte count
at most 2^n. Natural widths must not be truncated to address-sized bitvectors:
a full-circle width would become zero.

`readWide` packs consecutive bytes little endian. `writeWide` updates by
circular membership, using unsigned distance from the start. The compiler
emits consecutive byte stores; `storeBytes_eq_writeWide` proves agreement.
This independent update definition is part of the review surface.

Range operations use an n-bit **length**, so zero means empty and a length
cannot represent the full address space. `rangeCopy` reads an explicit source
snapshot, including when source and destination overlap. `rangeHavoc` reads
one explicit shared memory, not a fresh choice for each read.

## Syntax and compilation

| Language | Purpose | Meaning / translation |
| --- | --- | --- |
| `Expr` | Core scalar/byte/wide terms, including alignment metadata | `Expr.eval`, `compile` |
| `Target` | Separate scalar and array target, without wide operations | `Target.eval` |
| `RangeExpr` | Core leaves plus recursively nested range operations | `RangeExpr.eval`, `RangeExpr.lower` |
| `MapExpr`, `MapEntries` | Range operations and StoreMaps in every operand position | `MapExpr.eval`, `MapEntries.lookup`, `MapExpr.expand` |

`MapExpr.expand` produces `RangeExpr`, which is then lowered to scalar
observations. A lowered range memory is a meta-level read builder, not a
serialized lambda or array term. `compileObservation` rejects memory roots;
there is no memory-equality constructor in the range/map languages.

The multiple languages expose translation boundaries, rather than competing
models of the same source. Core leaves reuse `Expr.eval`; range and map
interpreters use the same byte-memory primitives. `MapExpr.eval` gives maps
direct newest-match semantics, independent of their expansion.

## StoreMaps

Entries are newest first. Raw integer offsets normalize modulo 2^n for lookup
and duplicate detection. Expansion keeps the first occurrence of each modular
key, reverses survivors, then emits oldest-first stores. Entry values retain
their original environment and memory snapshots when the backing changes.

Descriptor-level rules cover construction, insertion, no-op, hit/miss/skip,
abort endpoints and commuting. Recursive expansion covers maps in operands,
including memory-dependent addresses and entry values. The pass identities
relate survivor-first expansion and sequential map-then-wide expansion to the
modeled fused expansion; they do not prove equivalence of C++ execution traces.

## Rewrite premises

`RuleStep`, `RangeRule` and `SMapRule` specify concrete endpoints and conditions.
Their derivation judgments provide finite composition and appropriate operand
contexts. They do not include a rule that simply assumes the desired equality.
Guarded branch reasoning restricts a premise to the selected branch; ordinary
contexts retain their premises.

A-INB-dependent rules require bounds on the original accesses, including the
full width of a wide read after it is split. Object separation uses explicit
valid layout and disjointness hypotheses. `Obj.fits` excludes segments wrapping
the address space. Production assumption discharge is outside these proofs.

Alignment metadata does not change ordinary term evaluation. Rules consuming
alignment need its truth as a premise. Copying to a different read address
cannot transfer the destination's promise. InitialWords has a distinct
asymmetry: its direct-read UNSAT direction needs no alignment; replay from an
arbitrary word model does. See [InitialWords](InitialWords.md).

## Representation limits

The model covers byte memories and a selected bitvector operator set, not all
Expr operators, pointer sorts, shadow interpretation, binders or non-byte cells.
`Positive` checks positive sorts; it is not a complete SMT-LIB well-formedness
or extraction-bounds checker. `byteIn` has a strict-width contract and supports
boundary counterexamples; `byteInProduction`/`byteInFixed` cover the admitted
full-circle case. These declarations must not be treated as interchangeable.

The mathematical `Target` uses arrays. Production can subsequently eliminate
arrays and UF through Ackermannization to obtain pure BV. That elimination
and its composition are not yet proved here. The present priority is human
audit of the logical foundations: semantic structure and conformance evidence,
syntax, rewrite rules and the composition theorem. Further implementation
formalization and a SymM-based decision procedure are parked until that audit.
