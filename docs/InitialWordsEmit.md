# Stable index terms and partial-read emission

This layer connects the word-read cache to the partial decoder construction.
Decoder formulas and pair-key cache behavior correspond to production cfe9cc3.
It does not yet implement recursive C++ query translation.

## Token meanings come from terms

[SeaM/InitialWords/Emit.lean](../SeaM/InitialWords/Emit.lean) defines `IndexTerm` with
already-translated query operands, natural-offset subtraction, and modular
address offsets. A `Table` maps allocated tokens to those terms. Its finite
allocated prefix is bounded by `next`; unused entries have a default term.
`Table.meaning` evaluates the stored term in one environment, giving one
consistent interpretation for every token in a run. There are no independent
per-read hypotheses assigning potentially conflicting values to a token.

`Table.add` allocates at `next`. `Table.Extends` requires an increasing bound
and unchanged terms for all previously allocated tokens. Its transitivity and
meaning-preservation lemmas allow old emitted expressions to be evaluated
under the final table. Local state validity alone cannot replace extension:
overwriting an old token can preserve local bounds while changing an old read.

`State.Valid` combines the accepted cache invariant with live-token bounds for
both memo entries and all replay registrations. Thus extra registrations
allowed by the cache abstraction cannot refer to unallocated tokens.

## Emitted construction and contracts

`emitWord` allocates the translated index term and invokes the pair-key cache.
Under the live-token invariant this new token is absent from the cache, so
these calls are misses (`emitWord_miss`). This layer is therefore insensitive
to dropping the key's array component: `second_array_own_values` does not
exercise production's cross-array sharing bug. The negative controls for that
bug are `Cache.Examples.index_only_*` in the separate cache layer. Fresh allocation is a deliberate reference strategy;
production interning/maximal sharing and a refinement relating reused ENode
identities to these terms are not proved. Cache-hit correctness remains in the
separate cache model. The [reuse layer](InitialWordsReuse.md) additionally
composes emitted blocks and partial reads with valid shared-token schedules.

`Block` is a typed concatenation spine of symbolic `WordSelect` references.
`emitBlock` threads the table/cache state through increasing word offsets,
putting the latest word on the high side. `emitBlock_eval` equates its evaluated
result with `concatWords`. `Block.eval_stable` protects the already-emitted
spine when another word is added. `emitBlock_recorded` covers every emitted
word under its own source array's replay registrations.

`emitPartial` emits the block at j-o with count (o+r-1)/w+1, then packages a
constant slice. The result is syntax (`SliceExpr` plus state), not an already
evaluated bitvector. Its principal contracts are:

- `emitPartial_shape`: cache/state validity, table extension, live output
  references and replay-index registration.
- `emitPartial_eval`: evaluation equals the partial decoder in the arbitrary
  target model, using per-key tables pulled back along the chosen-name map.
- `emitPartial_per_array`: under injective names, installation of independent
  word arrays gives the per-source-array decoder result.
- `emitPartial_encode`: compose that extension with byte-memory encoding and
  `Query.encode_correct` for the operand; no alignment or remainder premise.
- `emitPartial_query`: agreement with `Query.sliced.target` without name
  injectivity.
- `emitPartial_replay`: source read on the reconstructed memory, under the
  query usage and replay premises, including the remainder condition.
  `replay_needs_remainder` refutes this conclusion without that condition.

## Scope and source correspondence

The production correspondences are `words`/`bytes` and the partial path at
InitialWords.hh:384-428, and `word` at 373-382 (cfe9cc3). The reference
builder models the semantic construction order, not exact Expr AST identity,
hash-consing, C++ pointer lifetime or host arithmetic overflow.

`IndexTerm.query` evaluates an already-translated Query operand. Such an operand
may contain reads and conditions, but this layer does not recursively emit
those subqueries through its cache. The reuse layer supplies shared-token composition but not an interning algorithm.
Fresh target-name obligations also remain
external. [Masked mux emission](InitialWordsMaskedEmit.md) builds on the reuse
layer; whole-query cache threading remains open.
One address width and word width are fixed per build run.

The controls check wrapping output, concrete table meanings, two-array
registration, preservation of earlier results, phantom registration rejection,
and token overwrite that preserves local validity but violates extension and
changes results. A general arbitrary-offset control includes an operand with
a memory-dependent condition. These test the reference emitter; they do not
execute or certify production interning.
