# Unit alias queries and typed memory rules

This second pointer increment builds on the pointer foundation in
`SeaM/Pointer/`. It adds an explicit alias query
and source-level rule proofs, with compilation connected through
`Term.ObsEquiv.compiled`. Production reference: sea-mlir `0870370`, including
the decision inventory below. This is a logical proof update, not new C++
conformance evidence.

## Two questions with the same unit-width answer

`Term.ptrEq p q` represents a program pointer comparison.
`Term.unitOverlap p q` represents the current production alias query
`IS_OVERLAP(p, 1, q, 1)`. They remain different constructors even though they
have the same Boolean value. Both erase to an address equality. Their roles
control which facts may decide them: production can use access-specific A-INB
and ARM facts for a ROW alias query, but not for an arbitrary program pointer
comparison. Our object-skip theorems therefore apply to accesses with bounds;
they do not turn object metadata into an unconditional ptrEq decision.

The independent geometric definition is:

```
AccessOverlap p w q r := ∃ x, Span (addr p) w x ∧ Span (addr q) r x
```

`unit_overlap_iff` proves that two unit footprints intersect exactly when their
addresses are equal. `Term.unitOverlap_correct` connects the Boolean constructor
to this predicate. `mark_unit_alias` justifies replacing a program-equality-shaped
ROW guard with the explicit alias marker. This is a value theorem, not a proof
of the production traversal that chooses which equality leaves to mark.

The constructor covers the literal widths emitted by today's alias builders.
Two builders use that unit marker in a wide ROW rule. Those rules additionally
need equal access widths and congruent starts (or true alignment promises);
the unit marker by itself is not a general wide-overlap test.
General-width overlap is deliberately not lowered here. A full-circle span
intersects every nonempty span, but truncating its natural width into an n-bit
BULT bound turns that bound into zero. The examples retain that case as a
negative control for a future general lowering. Width zero and arbitrary
wide alias terms are not silently assigned unit semantics.

## Read over write

`Term.row` proves the typed equation:

```
select(store(m, p, v), q)
  = ite(unitOverlap(p, q), v, select(m, q))
```

It is unconditional and valid for memory-dependent pointers. Separate hit and
skip theorems require, respectively, equal or unequal addresses. They do not
require equality or inequality of pointer records: distinct metadata does not
make two bytes disjoint.

These theorems prove `Term.ObsEquiv` directly against the independent evaluator.
`Term.row_compiled` then applies the common compilation transport. It does not
assume an erased rewrite derivation or assume the desired equivalence. The
example `concrete_compiled_row` constructs both actual target expressions and
proves their equality for every source environment.

## Rewriting inside a query

`SeaM/Pointer/Congruence.lean` supplies congruence lemmas for every Term constructor,
with reflexivity for leaves. StoreMap entries and pointer-index lists have their
own observation relations and cons/nil congruence. `ObsEquiv.trans` conjoins the
premises of consecutive steps; `weaken` lets a caller establish them from a
shared premise. These are compositional proofs, not a second derivation AST.
The exporter need not serialize proof objects for semantic conformance tests.
If later rule-trace validation needs an explicit derivation format, it can be
added above these lemmas.

`nested_compiled_row` demonstrates the full route: rewrite a ROW under fromBits,
under another load, under equality, and then compile the Boolean roots. Context
closure proves that every constructor’s observable result depends on a pointer
subterm only through its address. It is the compositional proof that observation
is metadata-blind, not a claim that pointer records themselves are equal. It
does not preserve metadata-based predicates
that an external decision procedure might inspect.

## Wide read over write

`wide_row_congruent` proves the equality-guarded wide ROW when the common width
is positive, bounded, divides the address space, and the starting addresses
have equal residues modulo that width. `wide_row_aligned` derives congruence
from true address-alignment promises; each annotation must be a multiple of the
access width. It does not infer a promise from the annotation's presence.
Both keep the actual marker at unit widths `(1,1)`.

The production-facing theorem is `wide_row_diff_dvd`. Its premise is
`w ∣ (addr(p) - addr(q)).toNat`, the modular-difference fact computed by
`congruentStarts`. The bridge `congruent_of_diff_dvd` derives equal residues
when `w ∣ 2^n`, then applies `wide_row_congruent`. It does not prove the
linear-form recognizer correct. A wrapping example checks the bridge; a
counterexample at width 3 in an 8-bit address space shows why the divisibility
of the address space matters.

At the reference revision, W-ROW-ALIGNED tests `promisedAlign >= w`.
The dialect verifier requires power-of-two annotations (`SeaOps.cpp:278,
332`), so this implies the divisibility required by Lean; `aligned_pow2_of_le`
is the corresponding alignment bridge. A non-power-of-two annotation supplied
directly to Expr would not justify that inference. Production
(`SeaMRules.hh:2030–2047`) checks nonzero annotations and divisibility explicitly in
W-ROW-ALIGNED. This hardening does not change the Lean rule or establish the
truth of the trusted alignment promises.

These are semantic rule schemas, not proofs that `congruentStarts` or the
front end discovers valid premises. The negative example
`wide_row_needs_congruence` writes 0x2211 at zero and reads two bytes at one:
the real read returns 0x22, whereas a rewrite guarded only by start-address
equality returns zero.

## Object separation

`Term.row_skip_objects` covers the byte ROW; `Term.wide_skip_objects` reuses the existing footprint separation theorem. Its
explicit inputs are two placed `Obj` records and `RegistryDisjoint A B`. Its
source premise contains both complete range conditions:

```
rangeCond A.base (addr p) A.size writerWidth
∧ rangeCond B.base (addr q) B.size readerWidth
```

The result skips the write when reading through `q`. Each access keeps its own
width, including accesses introduced from a wide context. No theorem reads
`Pointer.Value.base` or metadata as an object identity.

The conditions above refer directly to placed addresses. When production uses
a symbolic object-base term instead, its layout equation is still needed to
connect that term to the supplied Obj. This theorem does not prove registry
construction, object discovery, or emission of A-INB/layout conditions. Alignment
metadata is retained in syntax but unused by this rule.

## Decision coverage

The hit/skip equations take address (in)equality as a premise. Proving those
equations does not prove the procedure that decides that premise. At production
reference `0870370`, `decidePairUncached` has the following branches:

| Production decision | Recorded premise | Typed coverage |
| --- | --- | --- |
| cmp.refl | PremNone | Equal-address content is covered by ptrEq_layout with equal values. sameAddr uses identity, canon and erased-form equality (cmp.refl-erase is bookkeeping, not a firing); recognizers and boundary BV rewrites are not proved here. |
| cmp.bvnum | PremNone | No dedicated decision theorem or recognizer proof. |
| cmp.bool | PremNone | No dedicated Boolean decision theorem; not a pointer-pair rule. |
| cmp.same-base | PremNone | ptrEq_common_address under explicit address equations; recognizer not proved. |
| cmp.diff-base | PremAInb | row_skip_objects and wide_skip_objects under explicit registry and bounds; base discovery and emitted conditions not proved. |
| cmp.size0-vacuous | PremAInb | Positive-width rangeCond for size zero is impossible; no separate decider proof. |
| shadow.distinct-base | PremLayout | Not modeled as a typed shadow-memory rule. |
| cmp.layout | PremLayout | ptrEq_layout under both placement equations; see PointerDecisions.md. |
| cmp.cancel | PremNone | eq_of_common_summand, eq_cancel_numeral and ptrEq_constant_difference; recognizers not proved. |
| cmp.congruence | PremNone | ptrEq_linear_apart under a linear-difference equation and numerical divisibility conditions; distinct from wide_row_congruent. |
| arm.skip | PremNone within an object, PremAInb across objects | ARM inference not proved; known disjointness can feed the semantic skip rules. |
| W-ROW-CONGRUENT | PremNone | wide_row_diff_dvd bridges modular divisibility to wide_row_congruent; linear-form extraction not proved. |
| W-ROW-ALIGNED | PremAlign | wide_row_aligned under true alignment promises and width divisibility. |
| wideRelation: cmp.same-base | PremNone | Circular memory equations exist; no view/offset recognizer proof. |
| wideRelation: cmp.diff-base | PremAInb | wide_skip_objects with both complete access bounds and registry disjointness; base discovery not proved. |

The zero-size ARM case also records PremAInb. Wide ROW congruence is an exact
semantic schema under its congruence fact; production's trusted-alignment path
records PremAlign. Current typed theorems do not prove generation of either
kind of evidence. Source: SeaMRules.hh decidePairUncached/armDisjoint and
W-ROW-CONGRUENT/W-ROW-ALIGNED at the reference revision.

## Validation and review scope

```sh
lake build SeaMTest.Pointer.Rules
```

Examples check equal addresses with different metadata, modular wraparound,
rejection of a false alias hit, the one-address space, and a full-circle span
that would fail a truncated-width comparison. The foundation examples also
check the guarded companion's address equation and a concrete compiled load.

The logical rules cover the constructor lemmas, the nested compiled example,
byte object-skip and wide ROW rules, the modular-difference bridge and
production-facing theorem, and observational symmetry. Executable pointer
conformance is tracked separately in `validation/README.md`.
General overlap, promises,
R-STRIDE, keyed companion memories, metadata recovery and InitialWords remain
outside this increment.

The next exact-equation increment is documented in [Exact pointer equations](PointerExactRules.md). It adds address-preserving pointer resolution and subtraction schemas; the remaining gaps are listed there.

Other sameAddr consumers (ROW exact hits, mem.in-exact, ite.same and wow.collapse)
also inherit the erased-form fallback obligation: address-faithful erasure plus
sound boundary BV rewrites. Their logical equality premises do not prove that
implementation path. The scope of a separate BvRules rewrite theory is still open.
