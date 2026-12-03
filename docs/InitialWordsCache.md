# Symbolic word-read cache

This slice corresponds to the pair-key `word()` at the production pin
**cfe9cc3cf932049df6a536c194bd568138aad8ed**, the same pin as the decoder
formulas. The public root 0870370 already has the pair key; earlier,
unpublished revisions had an index-only cache.

## Definitions and contracts

[SeaM/InitialWords/Cache.lean](../SeaM/InitialWords/Cache.lean) models symbolic selects,
not cached bitvector values. `WordSelect` contains a target array name and a
translated-index token. Evaluation uses a fixed interpretation of those tokens
and target array names. A cache key pairs source-array and index identities.

`State.memo` is a finite association list; `recorded` is a flat list of
(array,index) registrations, abstracting production's per-array index vectors.
`Valid` says every cached payload is the select for its key under the frozen
chosen-name map, and that its key is recorded. An arbitrary valid initial state
may contain extra registrations or duplicate consistent entries; no exact
ordering, minimality or uniqueness theorem is claimed.

`access` reuses hits without changing state. On a miss it creates the expected
symbolic select, stores it and records the key. `access_correct` proves the
returned identity, invariant preservation and registration of the requested
key. `access_hit` states unchanged state on reuse. `run_empty_contract` derives
correct symbolic results, invariant and registration coverage for an arbitrary
request sequence starting empty; it does not assume a correct populated cache.

`access_eval` evaluates the returned select at its own chosen array and index.
`install` extends a family of independent source word arrays to target names.
`install_chosen` requires an injective naming map: collision-free names are
necessary to represent arbitrary independent source arrays in the encode/UNSAT
direction. Replay needs no injectivity: `access_replay` uses the per-key tables
`arrays ∘ chosen` induced by any target model. `access_per_array`
then yields the same read as the per-key table in the query model.

`access_query_direct` connects the primitive to `Query.direct` when the index
token denotes `j.target`. This is an explicit correspondence premise about a
translated operand, not a proof that C++ emits that token or expression.

## Source map at cfe9cc3

| Production | Lean | Remaining obligation |
| --- | --- | --- |
| InitialWords.hh:373-381, `word` | `access`, `access_correct`, `access_hit` | Map/container and Expr construction refinement |
| :374-377, pair key and selected array | `expected`, `WordSelect`, `access_per_array` | Source identity corresponds to the same frozen chosen binding |
| :378, m_indices update only on miss | `recorded`, `run_records`, `run_empty_contract` | Per-array vector projection/order and model adapter consumption |
| :379, m_keep retention | No lifetime model | Tokens remain live, stable and non-recycled throughout the query |
| :491-494, cache/index/memo/retention storage | Association-list state | C++ containers and outer rewrite memo remain unverified |
| :123-127,195-200, frozen chosen map | Fixed `chosen` parameter | Requests outside the selected domain throw via m_chosen.at(a); target-name freshness remains unproved |

The total naming map covers all modeled source IDs. Production's map is partial;
requests are restricted to its selected domain. Global injectivity is a stronger
convenient assumption than injection on that domain. Freshness against existing
ambient target constants is a separate UNSAT-direction obligation. Production
constructs names from the source name plus a word-width suffix; only debug
builds check that the word arrays are distinct and not already query constants
(`InitialWords.hh:204-224`); release builds have no injectivity or
ambient-freshness check. This is not discharged by
the later unique-name check if hash-consing has already merged constants. `install` is a mathematical
model extension, not a production model-construction algorithm.

Prepending registrations abstracts vector order; coverage is what the theorem
establishes. Index tokens denote translated symbolic terms, not concrete numeric
addresses or source AST nodes. Different tokens may evaluate to the same address.
The meaning environment and naming map remain fixed throughout each run.
The [partial emitter](InitialWordsEmit.md) now defines indices by evaluation
of a token-to-term table with stable extension. Whole-query composition must
preserve this consistency too.
Independent per-call equalities alone could be mutually inconsistent and make
a purported composition theorem vacuous.

## Controls and remaining composition

[SeaMTest/InitialWords/Cache.lean](../SeaMTest/InitialWords/Cache.lean) includes
an actual index-only lookup mutation. It returns another array's select, misses
the second array's registration and changes the evaluated result. Positive
controls cover pair-key separation, same-array reuse and metadata coverage;
negative controls cover changing the frozen naming map and colliding names.
`collision_breaks_install` directly refutes installation for colliding names.
`index_only_contract_false` and `index_only_bridge_false` refute the universal
cache and evaluation contracts for the index-only operation from a valid state.

The connection covers the word-read primitive and a direct query read. The
partial emitter threads cache state through its concatenation and slice
under a fresh-token reference strategy. The [reuse layer](InitialWordsReuse.md)
and [masked emitter](InitialWordsMaskedEmit.md) compose shared-token reads and
muxes. Recursive query translation, production interning, census and name
freshness remain open.
The cross-array sharing of pure masked-base terms in m_parts remains distinct
from the array-dependent word-read cache; it need not use an array key.
