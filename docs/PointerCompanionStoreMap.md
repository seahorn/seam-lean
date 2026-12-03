# Store-map consumers

storeMap is a syntax macro over the existing companion byte-store language.
It takes a memory, a pointer base and a newest-first list of integer offsets
and byte expressions. It expands the older entries first, leaving the newest
write outermost. Entry values may read other maps, but keyed operations
retain the existing old-Term operand restriction.

lookupEntries gives an independent first-match meaning. It compares the
query-minus-base address with each offset reduced modulo the address width.
storeMap_eval proves that the byte-store expansion has that meaning at
every address; storeMap_compiled transports it through the existing compiler.
No source or target constructor, evaluator case or compiler case was added.

The entry hit and skip equations use actual address equality or inequality.
The guard equation keeps unitOverlap of the indexed base and the read
address. No object-separation premise is inferred. These equations describe
the ordered-entry semantics used by rowStoreMap; they do not verify its
container, canonicalization or iteration algorithms. Raw-offset
duplicates are allowed in the logical list, with newest matching entry
winning even when distinct integers normalize to one modular address.

The implementation deliberately uses ordinary byte stores. It does not
claim to reproduce production's compact reader term. The existing logical
companion compiler handles the expansion, including loaded addresses;
final keyed-root elimination remains outside this theorem.

Examples cover modular aliases (-1 and 255 at eight bits), a later hit, a
fallback to the original memory, reordering that changes the result, and a
nested map read used as an entry value. One hit is proved through the
general rule; a compiled nested observation and backward sat_iff check the
compiler connection. No production conformance suite was run.

This supplies the store-map consumer equation and its corollaries. Finite
correspondence work and an auditable presentation remain.

## Production shape and pruning

At 0870370, STORE_MAP bases are registered object bases. Loaded pointers
reach rowStoreMap as read addresses or entry values; the macro's arbitrary
base is a generalization, not a claim about a current producer.
Production only takes the direct lookup path at numeral offsets; our
lookup is total over all keys.

collect removes older entries whose modular keys have already been seen.
lookup_collect and storeMap_collect prove that this pruning preserves
lookup and memory. This is the logical invariant required by production's
pruned chain, not a proof of its side-map implementation. Surviving distinct
keys can be written in any order; the macro keeps its newest-first convention.

The main laws describe reads. New/insert are cons expansion by definition.
storeMap_noop proves that inserting a value already found at that key changes
nothing. A-INB-dependent map commutation remains outside this wrapper
increment. ofEntries and storeMap_of_term_smap connect the macro to the old
Term.smap model. At zero offset production can use the base directly; on a
promised index it carries the displacement in K. A certificate matcher must
bridge these value-equivalent spellings.
