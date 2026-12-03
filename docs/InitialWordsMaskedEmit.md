# Cached masked-read emission

[SeaM/InitialWords/MaskedEmit.lean](../SeaM/InitialWords/MaskedEmit.lean) connects an
emitted masked-read expression to the accepted masked decoder. It uses the
[shared-token builder](InitialWordsReuse.md) for word reads and the same cache
state as partial emission. Decoder formulas and pair-key caching are pinned to
production cfe9cc3.

## Definitions and audit route

`IndexTerm` gains `band j mask`, evaluated by bitwise AND; its existing
constructors and evaluation equations are unchanged. `wordBase S c` builds
`(S & (2^n-2^p)) + (c.toNat / 2^p)*2^p`. `wordCount` is the production
span plus one. `Reuse.emitBlock` emits the word selects and concatenation,
threading the table/cache according to a valid token schedule.

`SliceMux` contains constant byte slices and equality-tested ITEs. Every leaf
refers to the same emitted block; the low offset is `extract(0,p,S)`.
`buildMux` builds tests in ascending order and uses the last offset as the
default. Its evaluation is proved equal to `chooseSlice`, the accepted
semantics of the reverse construction loop. `Expr` stores this mux, the block
and the translated low-offset operand. `emitMasked` returns syntax and state,
not an already evaluated read.

Principal contracts:

- `emitMasked_shape`: valid state, stable table extension, live output tokens
  and registration of every word under its source array.
- `emitMasked_bounds`: every emitted mux arm lies inside the concatenation
  when r is positive, not only the branch selected in a particular environment. This is a model
  bound; its correspondence to C++ extract well-formedness is still external.
- `emitMasked_eval`: emitted expression evaluation equals `maskedDecode` in
  any target model, with per-source word arrays pulled back through chosen names.
- `Expr.eval_stable`: later table extension preserves an earlier masked result.
- `emitMasked_query`: target equality with `Query.masked`.
- `emitMasked_encode`: installed encoded byte memories yield the original
  source read. Requires injective names, valid state/schedule and the query's
  `VerdictValid`, including S+c=j and validity of translated S. No alignment
  or partial-read remainder premise is added.
- `emitMasked_replay`: original source read in reconstructed memory under
  `Uses` and `ReplayValid`, including canonical S+c=j. Name injectivity is
  unnecessary in this direction.

The semantic bridges use p≤n and positive r, as in the accepted query layer.
The emitter itself has wider mathematical inputs; that is not a claim that
production accepts p=0 or zero-byte reads.

## Source correspondence

At `InitialWords.hh` in cfe9cc3:

| C++ | Model |
| --- | --- |
| 438-443: symbolic term, BAND base, low-bit extract | translated S, `IndexTerm.band`, `Expr.lowSource` low-p extraction |
| 452-458: normalized c, quotient, remainder and span | `Address n` c, `wordBase`, `wordCount`, mux cp |
| 461-464: word loop, last word most significant | `Reuse.emitBlock` and accepted `Block` |
| 466-469: default last slice, reverse EQ/ITE construction | `buildMux`, `SliceMux` |

The model uses nested offsets, B+qlo*w followed by +q*w; C++ uses
B+(qlo+q)*w. `word_address` proves equality in every environment. This is a
semantic construction correspondence, not exact Expr node identity. The
uniform meaning contract for token reuse is essential here.

The C++ `m_parts` lookup is still not modeled. On a hit, S is the *first*
query's `s0 = j1-c1`, while the current read supplies c2 and j2. The obligation
is therefore `(j1-c1)+c2=j2`, across queries. It rests on LinearForms exactness
and equality of the atom/coefficient key at the same width, not on pointer
identity. At cfe9cc3, `LinearForms.hh:35-40` states the exactness claim and
`:72-73` constructs the symbolic key. These claims still need a refinement
argument/proof: equal keys and exact forms yield `j1-c1=j2-c2`. Hash-consed
word-index identity does not discharge this canonical-base obligation.
Callers supply S, c and the token schedule; both the canonical relation in
VerdictValid/ReplayValid and schedule validity must be justified.
No theorem proves the C++ canonical-key analysis, its memoized base/offset
pair selection, GMP/host arithmetic, or Expr interning/lifetime. The concrete
refinement-map obligation in [InitialWordsReuse.md](InitialWordsReuse.md) still
applies, now including translation of BAND. Target-name freshness remains
external.

## Controls and remaining composition

[SeaMTest/InitialWords/MaskedEmit.lean](../SeaMTest/InitialWords/MaskedEmit.lean)
proves valid schedules from the accepted empty-state partial trace. The masked
read reuses two tokens and allocates a third; another array shares those index
tokens but gets its own selects and registrations; a repeat hits all three.
Old partial and masked values survive. `mixed_encode` specializes the general
proof to arbitrary byte memories for the partial-to-masked trace. This is a
model-composition control, not a production execution trace: its constant S
would select the partial path in C++. Uniform semantic token identity permits
more sharing than the current Expr constructors. Do not infer actual
partial/masked ENode sharing from this example.

The production-shaped sharing control instead reads j1=x+5 followed by j2=x+9,
retaining the first symbolic term S=(x+5)-5. It proves both canonical relations,
valid schedules and reuse of overlapping word indices, then instantiates the
encode theorem for arbitrary memories. All 16 four-bit environments give the
expected second read. Mutations reuse c1, use the historical erroneous c2-c1,
or extract the low offset from j2 rather than S; each changes the value.
`symbolic_replay` instantiates replay for arbitrary target word tables, not
just tables produced by encoding byte memory.

A single symbolic-offset expression is checked under all 16 four-bit addresses,
covering all mux arms with nonzero constant quotient and remainder. A full-circle
word example with a multiword read reuses one token for all three word requests.
Mutation controls detect the wrong default slice, omitted constant remainder,
omitted quotient, omitted mask and index-only caching (value and metadata).
These execute the Lean model, not C++.

Partial and masked calls can now compose on a valid shared cache, with mixed
traces checked explicitly. The [common read interface](InitialWordsReadEmit.md) now integrates direct,
partial and masked paths with shared contracts. Whole-query recursive emission
and automated schedule extraction from C++ remain future work. Query operands are already translated leaves; nested operand
reads are not recursively emitted through this cache. The model does not yet
prove the complete production translator or its replay-registration consumer.
