# Conditional pruning and index normalization

These equations complete the two logical families left unmapped by the rule inventory.
They use the existing pointer semantics and production inventory pin
`0870370`. The leaf recognizers, constant representation and firing choices
remain external; no C++ traversal or data structure is verified here.

## Conditional pruning

`PointerPruneRules` separates two meanings of a removed leaf. A positive-width
access to a zero-size object violates bounds. A range at such an object can
satisfy bounds when its length is zero. `Obj.not_inBounds_size_zero` and
`prodRangeLeaf_size_zero` connect those facts to the existing object predicates.

The small `prune` function traverses the conditional spine and removes leaves
selected by an abstract `dead` recognizer. `aggregate` evaluates the original
branch guards and their bounds premises. `prune_dichotomy` proves that either
the removed-leaf premise holds or the surviving pointer has the same address.
This supplies access equations (`select_prune`, `store_prune`), range equations
(`mset_prune`, `mhavoc_prune`, `mcopy_prune`) and all-removed no-op equations.
A copy uses separate premises for its source and destination. Even when only
the source is removed entirely, the result is the destination memory.

The range equations also admit length zero directly: production recognizes a
literal zero length without requiring an address-bound premise. The all-dead
access case has an unsatisfiable premise; it does not justify silently
removing an assertion reporting an invalid access. Production's static
fallback can decline that rewrite.

The model expands the conditional spine visible in `Term`. A registry base
abstracted as a pointer variable is a leaf even if its production expression
contains a conditional. This representation choice and correctness of `dead`
and `leafP` remain correspondence obligations.

## Index normalization

`PointerIndexNormalization.index_fold` moves one literal index into the
constant offset. Its integer reading `z` must satisfy `ofInt n z = v`.
Both signed and unsigned readings satisfy that address equation. When
production keeps the flag, `indexPromise_fold` is a second obligation: it
preserves the promise using that flag's particular integer reading.

The Lean constant has type `Int`. Production stores an n-bit constant, so
its representability check ensures that the stored signed/unsigned reading
agrees with the integer used in the promise. If that check fails, production
drops the flag and reduces the constant modulo the address space. Address
preservation follows from `index_fold`, `index_constant_mod` and the existing
`Term.index_flags_equal`; dropping a possible premise asserts no new fact.

`index_merge` concatenates inner and outer lists and adds constants.
`index_base_num` handles a bit-vector base plus a literal; `index_base_num_node`
handles its constant-only pointer-index representation. Normalizing the
remaining base sum is a separate scalar certificate, as for `offset.flat`.
`index_trivial` removes an empty index whose total offset is zero modulo the
address space. Production restricts merge/base-number/trivial rules to
unflagged nodes. The address equations hold more generally, but do not
establish a new merged promise.

## Coverage and checks

`validation/closure/theorem-map.json` lists supporting theorem names for every
one of the 108 equation-family labels. The generated census also contains
20 instrumentation labels, nine premise schemas, four address-only labels
and one exclusion. It adds the nine dynamically assembled memop-row counters
to the original 133 quoted labels.

Missing or stale label mappings fail generation. `ProductionMappingAudit.lean`
asks Lean to resolve the 188 distinct referenced theorems and report their
axioms. This checks that references exist, not that a C++ firing satisfies
the theorem: semantic correspondence remains a review task. The mapping's
`obligation` fields expose the extra composition/premise boundary where needed.

The proofs are split into two named modules with narrow imports and no unused
simplifier arguments.
