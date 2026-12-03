# Common emission interface for word-encoded reads

[SeaM/InitialWords/ReadEmit.lean](../SeaM/InitialWords/ReadEmit.lean) integrates the
direct word-read path with the accepted partial and masked emitters. It does
not select a path. `Request` records an already selected `direct`, `sliced`
or `masked` read, with the result width indexed in its type. The source-array
identity is supplied separately. Raw reads are outside this interface.

## Semantics and contracts

`Request.query` maps each request to the accepted scalar query semantics.
`Expr` wraps a cached word select, partial slice expression, or masked mux.
Its evaluation, live-token condition and registration condition dispatch to
those established representations. These are the principal new definitions;
existing semantic definitions and proof bodies are unchanged.

`emitRead` handles direct reads through `Reuse.emitWord` with `.query j` and
token `tokens 0`. Partial and masked requests call their accepted emitters.
`Request.ScheduleValid` correspondingly requires either one valid interning
decision or the appropriate valid block schedule. Operands remain already
translated queries, including any nested reads in their addresses.

- `emitRead_shape` establishes state validity, table extension, live output
  tokens and registration of all emitted outer-read word selects.
- `emitRead_eval` identifies the emitted result with `Request.query.target`
  for arbitrary target arrays and environments.
- `Expr.eval_stable` keeps an earlier result valid under table extension.
- `emitRead_records_mono` preserves every prior registration. This is a
  membership property, not an order or multiplicity theorem.
- `emitRead_encode` and `emitRead_replay` carry the existing query conditions
  through the common interface. Encoding uses injective names and
  `VerdictValid`; replay uses `Uses` and `ReplayValid`, without injective names.
- `emitRead_pair` composes any two request paths and widths, evaluating both
  results under the final table. The second schedule is checked against the
  first call's resulting state. It does not assume two independent, potentially
  inconsistent token interpretations.

Direct encoding needs no alignment: `encode` represents a word read at every
index. Direct replay on arbitrary target word tables requires true alignment
through `Query.ReplayValid`. Partial replay adds its remainder condition, while
masked encode and replay retain their canonical-base relation. No path choice
or alignment annotation is silently treated as a proof of these premises.

## Source correspondence

Production cfe9cc3 `InitialWords.hh:408-417` has two direct branches, selected
by proved alignment or an alignment annotation; both return `word(a,j)` for
r=w. The common direct case models this emitted operation, not either selection
predicate. Pair-key caching is at the same pin; `Reuse.emitWord` supplies that
contract. Partial and masked formulas
retain the correspondences in their respective documents.

The direct/partial example models a possible node-sharing pattern: let
jP=4*x+1 and jD=jP-1, with the subtraction represented by adding 15 at width 4.
The direct read uses the jD node; the partial read at jP uses offset 1, so its
base is that same node, and its q=0 word offset folds away. Unlike the earlier
constant-S masked composition example, this uses the shapes of both production
paths. The Lean controls prove alignment/remainder facts and semantic reuse;
they do not execute C++ or prove its path selector or hash-consing machinery.

## Controls and limits

[SeaMTest/InitialWords/ReadEmit.lean](../SeaMTest/InitialWords/ReadEmit.lean)
checks direct-to-partial cache hits and values under all 16 four-bit variable
values. A general instance of `emitRead_pair` covers arbitrary target models.
A second array gets its own direct select; repeated requests preserve memo and
metadata, while index-only lookup produces the wrong value.

`unaligned_encode` holds for arbitrary byte memories at address 1;
`unaligned_replay_fails` supplies a concrete arbitrary word table that refutes
replay without alignment. `direct_replay` proves replay for arbitrary word
tables at the symbolic aligned address. `masked_dispatch_agrees` checks exact
agreement between the common masked branch and the accepted masked emitter.

This completes a common interface for selected word-encoded read paths, not
recursive whole-query emission. Nested operand reads are not emitted through
this cache or covered by its registration theorem. Path selection, raw-read
handling, canonical-key analysis and the registration consumer remain outside
this layer. The C++ refinement map, name freshness, host arithmetic and Expr
lifetime boundaries in [InitialWordsReuse.md](InitialWordsReuse.md) still apply.
The next composition task is to replace translated query leaves with recursive
emitted scalar terms while preserving these state and direction contracts.

For annotation-selected direct reads, replay alignment is a trusted front-end
annotation premise, counted by production `alignedByAnnotation`; `--words-check`
is the optional paranoid validation. State fixes one index width n and word
width p; multiple index widths in one query are not represented here.

The jP-1 sharing example requires that the direct query literally contains that
index node. Controls also cover common zero-offset sharing, and the typical
direct-at-p/partial-at-p+1 shape with distinct tokens for equal-valued indices.
`Expr.live_mono` and `Expr.recorded_mono` expose the monotonicity needed by
recursive emission. Production is a memoized post-order rewrite: nested index
reads precede their parent, and analysis/cache keys use translated operands.
The recursive stage must preserve this order and address shared DAG nodes.
