# Access through a reconstructed pointer

A companion candidate helps reasoning only if its pointer can be used. The
one-level wrapper now supports index, unitOverlap, byte select and byte store,
as well as a memory operand from the existing Term language. A loaded pointer
can therefore select a byte, receive an indexed displacement, or address a
write whose result is read again.

Keyed memories and their read keys still use the old scalar Term language.
A companion read cannot feed another keyed read or update. Production has
no such restriction: OpSem.cpp:1307 and :1370 at 0870370 use the actual
store/read address as the companion key. Thus p->next->next and stores
through a loaded p are excluded when the loaded pointer feeds a keyed
operation. Loaded-pointer data reads cannot become index operands either
(for example p[q->len]). Data-memory terms
can compose inside the wrapper; this does not create recursive companion
memory dependencies. Index operands also remain old Indices, with signed
strides, c, K and the existing flag. Evaluation records no new flag promise.

## Compilation boundary

CompanionTarget gains addition and data-memory read/write, plus memoryReader.
The latter embeds the existing RangeExpr lowering's meta-level read builder.
It denotes the byte at address a by applying that builder to the literal a
and evaluating the resulting Target term. RangeExpr.lower_correct already
proves this relation at every index, so the memory compiler case is an
extensional consequence of that theorem and pointer erasure correctness.
memoryReader_symbolic makes the missing substitution step explicit for old
Target addresses: production applies the reader to a symbolic term, whereas
the adapter applies it to that term’s evaluated literal. lower_correct proves
these agree for readers produced by compile. An arbitrary Lean function
accepted by memoryReader need not respect this equality.

This is a logical target, not serialized solver input. Its memoryReader and
store constructors have extensional memory semantics; RangeLowered instead
uses read builders without target memory terms. If the address contains a
keyed read, there is no old Target term for that address: substituting its
array/Ackermann image into the reader remains an external connection.
Keyed-root elimination remains deferred.

The extended compile_correct theorem covers every new constructor. sat_iff
still transfers Boolean queries in both model directions with shared keyed
roots. In particular, queries involving reads after writes through loaded
pointers now have that theorem. No historical provenance is recovered by
lifting a target model.

## Guard scope and access equations

index_exact_address and select_index_exact_compiled state that an exact-mode
access uses the data bits plus the modular index displacement even if the
companion cell is stale. index_exactLoad_ite and select_index_exact_ite retain
the guard as a branch condition. A passing guard permits substitution of the
whole candidate record; index_exact_cell, select_exact_cell and
store_exact_cell require that guard explicitly.

select_exact_is_bits and store_exact_is_bits need no guard. They follow from
exact-mode address equality and do not justify unconditionally substituting
the companion cell. consumer_compiled transports observed consumer equations
through the compiler; pointer observations remain addresses, not metadata.

unitOverlap is explicit syntax with the same one-byte semantics as ptrEq.
row_unit proves read-over-write with that alias test left visible, and
row_unit_compiled transports it. row_objects and its compiled version permit
a skip only with registry disjointness and one-byte range conditions on the
actual two addresses. These may be indexed loaded pointers; bounds on their
unindexed bases alone do not satisfy the theorem. The rule is an access
comparison and does not strengthen arbitrary program pointer comparison.

## Examples

The stale fixture's candidate has address 7 but the data bits are 9. Indexing
by one must read address 10 (value 42), not address 8 (value 0). The compiled
example checks the same result. Writing 99 through that pointer updates 10;
unconditional candidate substitution would leave 10 at 42. Another example
checks that a passing guard preserves the candidate metadata through indexing.
A nontrivial read-after-write query supplies a satisfying source environment
and transfers it to the compiled target.

These are Lean examples and universal equations. They are not executable
conformance runs against production. An exporter/importer for this wrapper
still does not exist.

## Closure boundary

This implements the one-level index, byte access and unit-overlap fragment.
Wide accesses through the wrapper, general-width overlap,
metadata-sensitive reconstruction, and the adequacy of these byte equations
for production's wider operations remain open questions. This fragment does not
claim the whole production consumer language is modeled. General nesting of
companion reads remains excluded from this milestone unless its scope changes.

The default build includes the access rules and examples. The access audit
has 24 declarations; the existing load and comparison-consumer audits are
rerun because their language and compiler were extended.

## Correspondence clarifications

The production ROW skip applies on the guarded candidate leaf with a
recognized base. The raw fromBits fallback has no view and no such firing.
row_objects at the exact address is a sound conditional theorem, not a claim
that production fires on that fallback. See SeaMRules.hh:35–41 and
:2372–2378 at 0870370. Same-object undecided-overlap census bookkeeping is
not modeled.

Wide constructors and reassembly are implemented; see
[PointerCompanionWide.md](PointerCompanionWide.md) and
[PointerCompanionReassembly.md](PointerCompanionReassembly.md).
