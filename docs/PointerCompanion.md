# Pointer companions

A companion supplies a candidate pointer for a load whose data bytes are known.
Exact reconstruction returns the candidate only when its address agrees with
those bits; otherwise it decodes the bits. That guard makes the result address-
exact even for fresh or stale companion cells. It says nothing about metadata.

`Term.companion_exact` states this as observational equivalence and transports
through the existing scalar compiler. Assume mode instead returns the candidate
under `PtrIntAgreement`: equality between its address and the loaded bits.
`companion_guard_iff` identifies that premise with the Boolean checked by check
mode. This is the address-level consequence needed for A-PTRINT, not a proof
that the candidate is historically the last stored pointer or has correct
provenance metadata. The counterexample with equal addresses and different
records makes that boundary explicit.

## Whole cells

`KeyedMemory n α` is a separate semantic domain: one whole α-valued cell per
address key. Its store changes one key; copy uses the existing circular range
membership and an explicit source snapshot; join chooses the matching branch.
Adjacent keys do not overlap, even if α is a multi-byte value or a pointer record.
Copy moves every whole cell whose key lies in the destination range, even
when only part of the corresponding data pointer was copied. Exact mode still
checks the resulting data bits against the candidate address; assume mode needs
A-PTRINT, whose address consequence check mode tests. This is not a claim that
a partial copy preserves metadata.
This is not the existing byte-memory sort and is not an identity-keyed metadata
shadow. Its keys are addresses.

The map lemmas show that observing cell values commutes with store, copy and
join. In particular, mapping pointer values to their addresses yields the same
address-valued cell operations. This is a semantic erasure law. The follow-up
[keyed syntax layer](PointerKeyedSyntax.md) adds a separate AST and compiles its
reads into scalar ITEs and root-array reads. Serialization and executable
conformance for this domain remain absent. Compilation examples in this
companion module concern the existing typed reconstruction expressions, with
arbitrary candidate pointers.

## Mirrored access bounds

A companion access exempt from a fresh A-INB check needs a matching data access
at the same address under the same path predicate. `companion_mirror_bound`
derives the one-unit bound from any positive-width data-access bound in a fitted
object, using the existing fallback-byte theorem. `companion_mirror_on_path`
keeps the path predicate explicit. Neither theorem infers that an actual producer
emitted the matching access, nor relates different path predicates. Ranges with
identical destination and length reuse the same range premise; no new range
instrumentation theorem is claimed here.

## Production correspondence and validation

Reference: sea-mlir 0870370, OpSem.cpp `companionOf`, `companionLoad`,
`joinCompanions`, `settleKeyed`, PtrSort.md S6 and the companion mirror design.
The guard explains why retaining a stale cell after integer stores, memset or
havoc is address-safe in exact mode. It does not prove the OpSem producer walk,
SSA joins, copy detection, metadata recovery, assumption reporting or discharge.

```sh
lake build SeaMTest.Pointer.Keyed.Memory
```

All 17 declarations are audited, both modules have complete empty Lean diagnostics,
and hashes verify. Examples cover exact and conditional compiled reconstruction,
stale cells, metadata disagreement despite a passing guard, adjacent 16-bit cells,
and snapshot copy. No production firing or conformance run is claimed.
