# Keyed-memory syntax and compilation

Companions store whole pointer cells. A write changes one address key, even
when its value occupies several bytes in ordinary memory. The semantic laws in
[PointerCompanion.md](PointerCompanion.md) describe this distinction. This layer
adds a source language and proves that compiling its reads preserves addresses.

## Syntax and semantics

`KeyedExpr n` describes a memory whose keys have `n` bits and whose cells hold
pointer values. Its scalar operands use the existing `Term` language.

| Constructor | Meaning |
|---|---|
| `var name` | A root array supplied by the environment |
| `const v` | The same pointer value at every key |
| `store m key value` | Replace one whole cell |
| `copy dst src d s len` | Copy a circular range from a source snapshot |
| `ite c t e` | Choose one memory according to a Boolean condition |

`KeyedExpr.eval` interprets these constructors using `KeyedMemory`. Scalar
variables and root arrays have separate environments, `ρ` and `κ`. Copy reads
the supplied source expression, so overlapping source and destination ranges
do not turn it into a sequence of in-place writes.

This is a separate layer: a scalar operand cannot itself load from a
`KeyedExpr`. It expresses compositions of memory updates with existing scalar
operands, but not arbitrary dependencies through companion loads.

## Compilation

`compileRead m key` removes memory updates from a read. A store becomes an ITE
that compares the two keys. A copy becomes an ITE that tests range membership
and reads either the translated source key or the unchanged destination.
A memory join becomes a scalar ITE with the original condition.

The target, `KeyedReadTarget`, has just three forms: an existing scalar target,
a read from a named root array, and an ITE. Root arrays still exist in this
target. This increment does not perform Ackermann elimination or provide a
complete QF_BV query compiler.

The central theorem is `KeyedExpr.compileRead_correct`:

```text
evalTarget (compileRead m key) σ (eraseKeyedEnv κ)
  = address (evalSource m ρ κ (evalScalar key σ))
```

The scalar environments must be related by the existing `EnvRel`. Erasing a
root array replaces each pointer cell by its address. The theorem holds for
every memory expression, key, root array and related pair of environments.
`read_correct` specializes the key to a compiled source pointer expression.

`read_sat_iff` also supplies the reverse model direction for a read-equals-bits
query. Any target root array can be lifted to a source array by putting its
addresses in raw pointers with no metadata. This preserves observed addresses;
it does not recover metadata. The theorem includes no external frontend or
A-PTRINT assumptions and does not claim to transfer such assumptions.

Finally, `rewrite_read` connects source rewrite equivalence to compilation:
if two source memories give the same address at every key under a predicate,
their compiled reads agree under that same predicate. The theorem keeps the
predicate explicit; compilation does not establish it.

`read_violation_sat_iff` carries a scalar path condition and a failed address
check in both model directions. This is the one-load shape of check mode's
discharge query. The earlier bare equality can be satisfied just by choosing
a root cell; it is a compilation schema, not an assurance result by itself.
Here `g` and `bits` are old scalar Terms, so this theorem cannot express a
path condition depending on an earlier companion load. Such later-load
contexts need shared keyed reads, as now provided by the separate
CompanionExpr Boolean-query theorem in PointerCompanionLoad.md.

## Production correspondence

At sea-mlir 0870370, `companionOf` creates fresh roots, stores pointer cells and
copies cells for unit-sized memmoves; `joinCompanions` joins memories with ITEs.
Integer stores, memset, havoc and non-unit memmoves keep the companion unchanged.
They need no constructor here. `const` is a useful logical constructor but has
no production companion counterpart: even constant byte memory gets a fresh
companion root. Copy length is in bytes; each byte address keys one whole cell.

This fragment supplies the memory side of a companion load. Production feeds
`select(comp, q)` into `companionLoad` as a scalar pointer operand, which this
separate layer cannot express. The follow-up [one-level consumer](PointerCompanionLoad.md) now connects the
same exact/assume/check forms to this read compiler using a separate scalar
wrapper. `KeyedExpr` itself retains its scalar-only operands.
The compiled cell address matters in assume mode and in check mode's discharge.
In exact mode the load's address is the data bits regardless of the companion.
Decided hits/skips that use provenance need their own premises; they do not
follow from the premise-free compilation theorem.

## Audit and limits

Read `SeaM/Pointer/Keyed/Syntax.lean` for the two ASTs, their interpreters and the
compiler. `SeaMTest/Pointer/Keyed/Syntax.lean` checks store hits, independent adjacent
cells, snapshot copy against a forward in-place alternative, a wrapping range,
conditional stores and metadata loss during model lifting. Universal self-copy
identity is transported through `rewrite_read`, its first concrete use.

```sh
lake build SeaMTest.Pointer.Keyed.Syntax
```

The audit covers all 22 new theorem declarations. Both modules have complete,
empty Lean diagnostics. This layer has no serialization or executable
conformance tests yet. It does not model identity-keyed metadata shadows or
prove that the production companion producer implements these constructors.
