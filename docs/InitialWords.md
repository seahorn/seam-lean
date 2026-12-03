# InitialWords encoding and replay

Production pin: **cfe9cc3cf932049df6a536c194bd568138aad8ed**; `InitialWords.hh` is
the same at 0997b89. An earlier pin, before the public sea-mlir root 0870370,
had the same decoder formulas, census and replay decoding. The changes since
then are the word-read cache key (now source
array and index, see below), a debug-build check that word arrays are
distinct and fresh, `WordsModel::defaultCell` (a provenance label for replay
output, not a value), statistics reporting, and the boundary erasing pointer
indices to bit-vectors before the analysis (`SeaMRules.hh:6810,6823`).

## Contracts

`SeaM/InitialWords/Basic.lean` defines word arrays, an encoder using the existing
little-endian `readWide`, and a decoder selecting byte `a % w` from the word
at `a - a % w`. It reuses the byte extraction and packing semantics.

* `decode_encode`: every byte memory has an exact word representation, for
  every positive word size. No alignment or A-INB premise is needed here.
* `observation_encode` and `family_observation_encode`: arbitrary predicates
  over one or any family of byte memories preserve existential satisfiability
  when the memories are replaced by decoded word arrays. Other query inputs
  can be captured in the predicate. This is a semantic substitution theorem,
  not a theorem that the C++ syntax translator performs that substitution.
* `encode_read` and `words_unsat_sound`: packing at every index establishes
  the UNSAT direction for mixed direct/decoded semantic reads without any
  alignment premise. `words_sat_replay` establishes the reverse direction
  when direct-read indices are aligned. These are semantic contracts, not
  yet a proof of the optimized masked/partial C++ formulas.
* `aligned_read` (replay direction): a width-w read from a decoded memory equals the directly
  selected word when the address is aligned and w divides the address-space
  size. The proof admits w = 2^n and does not silently assume a strict bound.
* `promised_read`: specializes this to w=2^p, p≤n and a true 2^q alignment
  promise with 2^p≤2^q. The verifier checks power-of-two metadata, not its truth.
* `decode_eq_iff`: two word arrays decode to equal byte memories exactly when
  they agree at aligned block bases. A full-array bijection would be false.

The decoder is direct byte semantics; it does not call the optimized production
read translator. The alignment theorem relates an independently evaluated
byte-memory read to a direct word-array selection.

## Pinned C++ correspondence

All line numbers refer to the production pin above.

| Production | Lean contract | Remaining correspondence obligation |
| --- | --- | --- |
| `include/sea/Expr/InitialWords.hh:638-651`, `WordsModel::cell` | `base`, `decode`, `decode_encode` | Relate solver evaluation / numeric extraction to the total word-array interpretation. Missing solver values and their zero fallback are not modeled. |
| Same file, `decode`, lines 408-412 (proved aligned) | `aligned_read` | Prove linear-form/trailing-zero analysis establishes alignment under the layout equations asserted by the query. |
| Same file, lines 413-417 (trusted annotation) | `promised_read` | UNSAT direction: no alignment premise (A_w := encode A). Replay direction: true alignment is required and not discharged here. |
| `lib/Dialect/Sea/SeaOps.cpp:606-620` | Powers-of-two premise of `promised_read` | Verifier enforces power-of-two alignment on loads; this is distinct from proving address divisibility. |
| `InitialWords.hh:418-428` (partial aligned symbolic part) | `decode` is the semantic target | UNSAT: `partialDecodeAt_encode` needs no remainder/alignment/divisibility premise. Replay: `partial_symbolic_correct` uses LinearForms alignment under layout. |
| Same file, lines 429-471 (masked symbolic part) | `decode` is the semantic target | `maskedDecode_correct` proves mask, quotient/remainder routing, concatenation, slice and ITE choice for normalized constants. UNSAT needs canonical-key correctness (j = s0 + c), not alignment. Host/GMP implementation remains unproved. |
| `InitialWords.hh:231-249`, bottom-up translate | `Query.target` recursively evaluates translated operands | Prove emitted scalar terms match the target evaluator for the original source query; this is not a proved translation function. |
| Same file, `word`, 369-382 | Per-key `words key` selection | Requires array identity as well as index identity. The pin keys the cache by (array, index); an earlier, unpublished revision keyed it by index alone and violated this. |
| Query-wide fresh array substitution | `family_observation_encode`, `Query.Uses` | Still prove census eligibility, frozen choices and per-array identity/caching preserve the substitution; include translate rejecting leftover chosen arrays (251-266) and solverTermWords rejecting width terms (SeaMRules.hh:6809-6840, check at 6590-6593). |
| Same file, `asArray`, lines 654-685 | No theorem in this model | Sparse model materialization and completion remain outside this model. |

The basic roundtrip intentionally works for all positive widths. The stronger
aligned shortcut needs divisibility; production obtains it from power-of-two
width and its address-width eligibility check (InitialWords.hh:180-182). We do not infer divisibility
from mere numeric boundedness. Mode::Auto selection changes which arrays are
encoded, not the semantic argument for the selected set. The experimental
`--seam-words` option is off by default (sea-vc.cpp:349-361).

The direct-read UNSAT argument matches packing at every index in
InitialWords.hh:22-25 and the words-check comment at sea-vc.cpp:7608-7611.
A false alignment annotation may produce a spurious SAT requiring replay
rejection, but does not invalidate this UNSAT direction. This does not remove
the outstanding obligation to prove the optimized decoder formulas.

## Partial and masked decoder contracts

`SeaM/InitialWords/Decode.lean` models concatenation with the highest word most
significant and slices using `extractLsb'`. `partialDecodeAt` uses the emitted
base j-o and count (o+r-1)/w+1. `partial_symbolic_correct` proves its meaning
when j=S+c and S is aligned; `aligned_symbolic_remainder` supplies the offset
bridge. The alignment analysis is a replay-direction obligation only.
`partialDecodeAt_encode` proves the UNSAT direction for every numeral o
under encode, without alignment, remainder or divisibility premises.

`maskedDecode` uses BAND with 2^n-2^p, a low-p extract, the normalized constant's
quotient/remainder, the production span formula, and a chain of constant
extracts selected by equality with low-bit numerals. `maskedDecode_correct`
proves equality to a read from decoded memory at S+c for every word model,
p≤n and positive read width r. It permits full-circle words and arbitrarily
many wraps. `maskedDecode_encode` supplies the original-byte-memory direction.
`maskedDecode_int` specializes to BitVec.ofInt; it is not a GMP proof.

The definitions are semantically production-shaped, not exact AST replicas:
concatWords has an empty seed, where C++ starts with its first word, and a
whole-vector slice is an extract where C++ can return the input. The arithmetic
uses unbounded naturals rather than host uint64_t. Lean admits p=0; the
production call site instantiates w=8 (sea-vc.cpp:7589-7593), hence p=3. The
constructor documents, but does not check, power-of-two w≥2. Eligibility
checks p≤n (InitialWords.hh:180-182). Source-array identity
is an explicit argument, not a verified cache key.

`masked_arm_bounds` proves that every mux slice lies within the concatenation;
Lean's zero-fill extraction behavior does not hide an out-of-range unused arm.
The positive-r hypotheses match production and simplify the proofs; at r=0
the semantic equalities are trivially between zero-width vectors.

The bridge from raw constants is BitVec.ofInt / toNat_ofInt, corresponding
mathematically to floor remainder modulo 2^n. For the partial path, reducing
modulo 2^n before modulo w is valid when w divides 2^n. The current statements
operate on normalized constants; GMP implementation correctness is not proved.

## Recursive query composition

`SeaM/InitialWords/Query.lean` defines a scalar query skeleton with literal/variable,
addition, equality and ITE constructors, plus explicit raw, direct, partial
(`sliced`) and masked reads. Reads can occur inside addresses, conditions and
canonical bases. Read widths may differ; array keys remain explicit. There is
no memory-sort constructor or hidden memory read inside a scalar variable.
The `Env` type is reused, but only its scalar bindings are accessed.

`Query.source` reads byte memories at the original address. `Query.target`
evaluates the chosen decoder formulas over word arrays and retains raw reads
over unchosen memories. A masked source ignores the proposed canonical base;
the target uses it. Their agreement is an explicit obligation, not built into
the source semantics.

- `Query.encode_correct` proves equality under the per-array encoding when
  `VerdictValid` holds. This condition requires j=S+c at each masked node,
  recursively, and does not require direct alignment or partial remainders.
- `Query.unsat_sound` lifts this to a Boolean query and explicit background B.
  B remains a predicate over the unchanged scalar/raw environment in the
  target theorem. Its translation is not proved. Put transformed memory
  constraints into the query, or prove their preservation separately.
- `Query.replay_correct` reconstructs one byte memory per key, using decoded
  words for chosen arrays and raw memories for others. `Uses chosen` requires
  a fixed query-wide choice; a key cannot occur as both raw and word-encoded.
  `ReplayValid` adds direct alignment and partial remainders, and retains the
  canonical-base condition. These conditions are evaluated in the reconstructed
  source environment, including memory-dependent addresses.
- `Query.sat_replay` transfers query truth. Any external background assumptions
  must also be checked on the replayed memory; the theorem does not assert them.

Both validity predicates require both ITE branches, a sufficient, deliberately
conservative condition. At masked nodes, the target evaluates S but discards j.
Validity and Uses therefore recurse into S only; j still enters the canonical
equality through its source value. No proof about j's discarded decoder choices
is required. `Uses` is unnecessary for
the encode/UNSAT direction: allowing raw and word copies to vary independently
can over-approximate a source memory. It is necessary for this replay policy.

The per-key target table is structural: `shared_table_breaks` exhibits the
wrong result from serving every key with one array's table. Rekeying the AST
would change the source query too, so these theorems cannot justify that
translation either. Conversely, a canonical base S can be shared across arrays
(as in production m_parts): it does not choose which word table is read.
The [symbolic cache model](InitialWordsCache.md) retains the source array
explicitly and proves pair-key identity and registration coverage, with a
direct-read query bridge. The [partial emitter](InitialWordsEmit.md) supplies consistent token meanings
and cache-threaded concatenation/slicing; production interning and full query
translation correspondence remain outstanding.

This is semantic query composition, not a pass from `MapExpr`/`RangeExpr`, a
complete production Expr language, or a serializer. Decoder choices are input
to the model. It does not prove the census selects consistently, that fresh
array names are distinct, or that the C++ cache preserves key identity.

## Outstanding obligations

Linear-form decomposition under asserted layouts, canonical symbolic-key reuse,
raw GMP constant normalization, host arithmetic limits, query census/freshness,
C++ cache refinement, sparse replay completion and Ackermannization remain outside the proof.
Recursive query composition makes the required selection and canonical-base
conditions explicit; their establishment by C++ is not proved.

**Implementation failure at an earlier, unpublished revision:** the word-read
cache used only index identity and could merge reads from distinct source
arrays. A production binary built at that revision reported wrong UNSAT on a two-array
reproducer; words-check rejected the encoding.
This is independent of the correctness of each per-array decoding formula.
The source fix (the (array, index) key and the `@cross_array` regression in
`test/VC/seam/initial-words.mlir`) is in the public root 0870370 and in the
current pin. Production test
success is reported with the fix and not rerun as part of this proof.

See [validation](Validation.md).

The [masked emitter](InitialWordsMaskedEmit.md) builds cached word blocks and
explicit EQ/ITE slice syntax, proves all-arm bounds and connects the output to
`Query.masked` in both directions. Its shared-token state composes with partial
reads; it does not yet emit whole recursive queries.

The [common read interface](InitialWordsReadEmit.md) integrates direct, partial
and masked requests under shared validity, evaluation, encode/replay and
state-composition contracts. It assumes path selection and translated operands.
