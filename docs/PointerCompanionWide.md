# Wide accesses through companion pointers

A loaded pointer may address a word or a byte sequence. CompanionExpr now
has wselect/wstore with Width and alignment, and concat/extract/cast over
wrapper values. The latter can feed fromBits, so split reads can be
reassembled without pretending their bytes were old scalar Term operands.

Evaluation uses the existing readWide/writeWide definitions. Compilation
expands a read into little-endian byte selects and concat, and a write into
increasing-offset byte stores and extracts. CompanionTarget gains only
concat/extract/cast: it has no wide-access primitive. readBytes_eval and
writeBytes_eval connect the expansions to memory semantics;
storeBytes_eq_writeWide uses Width.bounded, including equality with the
whole address space. Alignment is retained by source syntax and ignored by
evaluation and expansion. It is not inferred to hold from an annotation.

The extended compile_correct and sat_iff apply to the whole wrapper.
Their target remains the logical companion layer described in
PointerCompanionAccess.md; this does not implement substitution of keyed
reads into the final scalar Target or Ackermann elimination.

## Consumer equations

wselect_exact_is_bits and wstore_exact_is_bits are unconditional address
statements. Candidate substitution in wselect_exact_cell/wstore_exact_cell
requires the exact-mode guard. wselect_index_exact_compiled includes the
modular indexed displacement and transports the result through compilation.

wide_skip_objects uses each access’s own width and bounds at the evaluated
address. wide_row_congruent reuses the circular memory theorem with a
width dividing the address space and congruent starts. wide_row_aligned
requires both actual alignment facts and divisibility of the annotations.
The unit-overlap test in their conclusion is justified by those premises;
it is not a general wide-overlap predicate. consumer_compiled transports
each observed equation to compiled endpoints without a new rule.

wide_byte_in states the direct circular byte-read result over a wide store,
with a natural-number length. It covers the full-circle case. It does not
claim that casting that length to an address-sized literal is sound:
the existing full-circle counterexample explains why production has a
separate branch. The existing byte-in proofs cover the guarded lowering.

## Validation and boundary

Examples cover stale candidate addresses, split versus wide reading,
extract/concat reconstruction, wrapping writes, a full-circle write, and
the backward satisfiability direction. These are Lean checks and proofs,
not production conformance runs. Finite raw correspondence evidence is
future work. Ranges and store-map entries through loaded pointers
remain coverage questions.

## Production mode and endpoint details

At 0870370, within one byte memory, split-mode companion reconstruction and
wide mode are mutually exclusive. Wide mode leaves the pointer-sized access
whole and produces PTR_FROM_BITS(wselect ...), without a companion guard or
view. Wide access through a companion-loaded pointer is a logical supported
shape, potentially across layouts; it is not a single-byte-memory production
instance at this pin.

wide_hit, wide_sub and wide_skip_circular now instantiate the remaining
same-address, contained-read and circular-distance cases. These need no
power-of-two width premise. Production alignment promises are at least two;
one denotes no promise. Lean Aligned a 0 instead forces a to zero, so zero
must not be interpreted as a production alignment promise.

Production selects W-BYTE-IN only for width at least two, the wideByteIn
option, and single views into one object. These are selection heuristics,
not premises of the byte equation. A width-one compiled read in our byte
expansion has a zero-width concat tail; production and Expr.readBytes use a
bare select. A firing certificate must bridge that unit at its endpoint.
