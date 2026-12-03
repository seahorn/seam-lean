# Partial emission with token reuse

[SeaM/InitialWords/Reuse.lean](../SeaM/InitialWords/Reuse.lean) extends the
[fresh-token emitter](InitialWordsEmit.md) with an explicit token schedule.
It reuses its `IndexTerm`, `Table`, `State`, `Block` and `SliceExpr` definitions.
The source pin is production cfe9cc3 for decoder formulas and pair-key
caching. No C++ interning algorithm is modeled.

## Contract and proof route

`Interns t j tok` permits either allocation at `t.next`, or reuse of a token
strictly below `t.next` whose stored term has the same meaning as `j` in every environment (all
scalar bindings, raw memories and word arrays). `intern_correct` proves stable
extension, liveness and this uniform meaning equality. Reuse does not
change the table. Syntax equality is sufficient but not required. Equality of evaluated
addresses in just one model is not a substitute.

`emitWord` sends `(array, token)` to the accepted cache. `emitWord_correct`
preserves state validity and per-array registration on both hits and misses.
`emitWord_eval` derives the requested value from the stored term.
`emitWord_hit` states that a valid reuse on a pair-key hit preserves the entire
state. The lookup hits exactly when that array/token pair is present in the memo.
Informally, by inspection of `Cache.access`, in runs from the empty state
that means the pair was previously requested; this history characterization
is not a separate theorem here.
Reusing an index for another array does not itself imply a hit.

`ScheduleValid` checks token choices in the successive states of an emitted
block. It requires an allocated token and uniform semantic identity for each reuse.
It imposes no restriction on the memory values of the query being checked. The caller supplies a sequence of token choices;
this layer does not search a table to produce that sequence. The theorems are
conditional on the sequence satisfying this explicit contract. The examples
prove valid sequences from the empty state through cross-array reuse and hits,
so these cases do not rely on an assumed compatible initial cache.

The block and partial-read theorems mirror the fresh reference construction:

- `emitBlock_shape`, `emitBlock_recorded`, `emitPartial_shape`: validity,
  stable extension, live output tokens and per-array metadata coverage.
- `emitBlock_eval`, `emitPartial_eval`: emitted syntax equals the accepted
  concat/slice decoder, including mixed hit/allocation sequences.
- `emitPartial_encode`: source byte-memory agreement under injective names,
  valid query operand, valid state and schedule; no remainder/alignment premise.
- `emitPartial_replay`: source read in reconstructed memory under query usage
  and replay validity, including the remainder condition; no name injectivity.

`emitBlock_fresh` proves that the schedule `tokens k = s.table.next + k`
is valid and produces exactly the accepted fresh builder's output and state.
`emitPartial_fresh` lifts that equality to partial reads. The fresh module's
proofs remain unchanged; the new layer is a conservative extension.

## Controls and limits

[SeaMTest/InitialWords/Reuse.lean](../SeaMTest/InitialWords/Reuse.lean) checks
three reads: array 0 allocates tokens 0 and 1; array 1 reuses those tokens but
gets its own cache entries; another array-1 read hits both entries. The old
result stays stable, registrations are per-array, and hits add no metadata.
`reused_encode` instantiates the general theorem on this trace for arbitrary
memory and scalar environments. Another block hits token 0 then allocates 1.

The index-only mutation changes only lookup, with the same concat/slice and
shared-token schedule. It returns the first array's bytes for the second array
and loses its registrations. Unlike the fresh emitter's two-array control,
this composed control is sensitive to the production bug's sharing pattern.
Invalid-token and unequal-meaning controls delimit the interning premise.
The second array varies with its index. A wrong-term reuse control returns
a different word; a separate control agrees in one environment but refutes
uniform identity in another. A zero-folding control proves valid reuse
across different syntax and a resulting partial-read hit.

## C++ refinement obligation

At production cfe9cc3, `InitialWords.hh:373-382` keys `m_wordReads` by source
array ENode and index ENode. On a miss it appends to `m_indices[a]` and pins
`idx` in `m_keep`; `:489-494` declares these structures. The always-on `plus`
helper (`:346-352`) folds offsets congruent to zero, even when the optional
SeaM simplifier is disabled. This can make different model syntax denote the
same production index node; the uniform semantic contract allows that reuse.

A concrete refinement argument must supply:

1. An injective map φ from pinned index ENodes encountered by `word` to
   allocated tokens, assigning the next token on first encounter and reusing
   it thereafter. Each stored term must have the ENode's meaning in every
   environment, under a meaning-preserving Expr-to-model translation.
2. Key correspondence: `(a,e)` is in `m_wordReads` iff `(a,φ(e))` is in the
   model memo, with the corresponding select value. Membership of e in
   `m_indices[a]` corresponds to `(a,φ(e))` in `recorded`. Source-array
   identities and the chosen-name map must correspond too.
3. Stable meaning and lifetime of pinned key expressions throughout the run.
   `m_keep` retains index Expr references on misses; the factory unique table
   (`ExprCore.hh:386-400`, one set over all operators; removal at `:413-422`)
   supports the identity argument.
   These source observations support, but do not constitute a Lean proof of,
   the Expr implementation and its translation.

This is one-directional: same token requires the same meaning. Distinct tokens
may have equal meanings; maximal sharing is not required. The model accepts
more sharing than C++ need perform. It does not prove an algorithm that decides
uniform semantic identity, nor does production need such a decision procedure:
pointer identity and the translation argument must justify its actual reuses.

ENode implementation/lifetime, hashing, containers and host arithmetic remain
outside the Lean proof. Query operands are still already translated leaves.
The [masked emitter](InitialWordsMaskedEmit.md) now composes partial and masked
reads on this cache, with explicit mixed-path controls. The [common read interface](InitialWordsReadEmit.md) integrates the aligned/
direct path too. Recursive whole-query emission remains to be composed. Target-name injectivity and ambient freshness remain external
obligations. Controls execute the Lean reference model, not C++.
