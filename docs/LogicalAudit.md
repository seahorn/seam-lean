# SeaM

A memory formula can force the solver to compare each load with a long chain
of preceding stores. Many of those stores cannot affect the load: they write
to another object or to different bytes of the same object. SeaM preserves
objects, access widths and groups of related writes so that a rewriter can
discard irrelevant stores and resolve loads before they reach the solver.

This development follows the memory theory and Store-Map construction in
Xiang Zhou's 2022 thesis, *Expressive and Efficient Memory Representation for
Bounded Model Checking of C Programs* (Chapters 4 and 6). We interpret its
memory operations over bytes, extend the treatment to mixed widths and modular
addresses and opaque pointers, and prove the rewrite rules in Lean. The main theorem connects
these rules to lowering: rewriting a term before lowering preserves its value.

SeaM terms have two readings. The flat reading has one memory indexed by
address, as the solver sees it. In this reading a write to one object can
reach another, so each rule that separates objects needs premises about the
program's accesses, and those premises are discharged outside the rewriter.
The object reading gives each object its own memory, independent of the
others, so where the layout places objects no longer decides which writes a
read sees. A write through a pointer to one object never reaches another, so
the separation rules become plain equalities. On a disjoint layout, the two
readings agree in every execution in which each access stays inside its
object. The C++ rewriter implements the flat reading today; the object
reading is the foundation for a planned pipeline that rewrites under it.

## Semantics

Fix an address width `n`. An address is an `n`-bit vector, a byte is an 8-bit
vector, and a memory is a function from addresses to bytes. A store produces a
new memory; the old memory remains available to other terms.

For a byte store, the defining equation is:

```text
read(write(m, a, v), b) = if a = b then v else read(m, b)
```

This equation is the starting point for the rewrite rules. The challenge is
to decide which branch matters without expanding every read into a long
chain of conditionals.

### Pointers and observations

A pointer carries a base, a displacement and optional metadata. Its address
is the modular sum of base and displacement. Two pointer records can have
the same address without being the same record. Data memory observes only
the address: pointer equality and subtraction compare addresses, and a byte
access uses the address as its key.

This distinction is deliberate. Converting bits to a pointer gives those bits
an address, but does not recover an object's identity or historical metadata.
The compiler's observation function preserves scalar values and memories,
and maps a pointer to its address. The soundness theorem uses that observation;
it does not assert equality of pointer records after compilation.

### Wide accesses

A wide read packs consecutive bytes in little-endian order. A four-byte
write of `v` at `a` puts bits 0–7 at `a`, bits 8–15 at `a+1`, and so on.
Reading two bytes at `a+1` then returns bits 8–23 of `v`.

Addresses wrap modulo `2^n`. Access widths are positive natural numbers,
bounded by `2^n`, so an access may cover the whole address space but never
visit a byte twice. Keeping the width as a natural matters: an `n`-bit vector
would represent the full-space width as zero.

### Ranges and snapshots

Set, copy and havoc update a range of bytes. An address belongs to a range
when its unsigned modular distance from the start is less than the length.
Here the length is an `n`-bit vector: zero means empty.

Copy reads from an explicit source memory snapshot. Even when source and
destination overlap, earlier copied bytes do not change later source reads.
Havoc also takes an explicit memory, whose bytes supply the new values.
Consequently, two reads of the same havoc byte agree.

### Objects and alignment

A read and a write in different objects are disjoint if each stays within
its object and the objects occupy disjoint, non-wrapping ranges. Each access
must fit in full: bounding its first byte is insufficient. The
object-separation rules carry these bounds and layout facts as hypotheses.
The object reading below replaces the per-access bounds with one condition
on the execution; the objects must still be disjoint.

Alignment is metadata on an access. It does not change which bytes the access
reads or writes. A rule that exploits alignment requires that metadata to be
true of the address.

### Flat and object memory

The memory described so far is flat: one function from addresses to bytes.
It is the solver's view, and the C++ rewriter's rules are stated against it.
Its cost lies in the rules. Whether a write to one object can change a read
from another depends on the execution (an environment `ρ`), so every rule
that separates objects needs premises: accesses stay in bounds, objects do
not overlap, addresses do not wrap. These premises concern the program, not
the term, so the rewriter cannot check them from the term alone.

The object reading (`evalO`) keeps the syntax and changes the memory. A
memory maps an object and an address to a byte; addresses that belong to no
object form one more region, the gap. A pointer carries a provenance
(`provO`): the object of the registered base it was built from. An ite of
pointers into two different objects has none. An access uses the cell of its
pointer's object at its address, even when the address lies outside that
object, so an out-of-bounds write stays in its own object and never reaches
a neighbour. A pointer made from an integer or from loaded bytes has no
provenance. Its access goes to the object that owns the address, as in flat
memory.

In this reading separation is part of the memory. A read skips a store to
another object with no premise (`row_skip_O`). Read-over-write is an
equality (`row_O`), where "the same cell" means the same object and the
same address.

The bridge connects the two readings. Suppose every access an execution
reaches lies inside the object of its provenance (`Agree`), and each object
owns its own addresses (`OwnsViews`). Then the object meaning of a term
equals its flat meaning (`bridge`). The per-rule premises of the flat
reading thus become one condition on the execution and one on the layout.
The flat theorem `Term.row_skip_objects`, for example, follows from
`row_skip_O` and the bridge.

Not every flat equality survives. `ptr.load-resolve` replaces
`from_bits(to_bits(p))` by `p`. Both sides have the same address, so the
flat reading accepts the step. In the object reading the left side has no
provenance and the right side has the provenance of `p`, so an access
through it can move to another object. Suppose `p` is `a + 4` and lands in a
neighbouring object `b`. A store of 7 through the bits of `p` reaches `b`,
and a read of `b` returns 7. After the resolve, the store belongs to `a`,
the read skips it, and the result changes. Such a step is sound only when
`p` lies inside its object, and only where `p` is itself the address of a
byte access. Under pointer arithmetic the gained object would carry to an
address that nothing keeps inside that object.

### Pointer companions

A companion is a separate memory of whole pointer values, keyed by address.
It records pointer stores and mirrors copies and conditional memory joins.
An integer write can change the bytes without updating the companion. A
pointer reconstructed from those bytes must therefore check its candidate:

```text
candidate = companion[key]
result = if address(candidate) = loaded_bits
         then candidate
         else fromBits(loaded_bits)
```

Both arms have the address represented by the bytes. A passing guard preserves
the candidate record; it does not prove that the record has the right historical
metadata. Copy reads the old source companion, just as byte copy reads the old
source memory.

The current syntax permits a companion-loaded pointer to drive data-memory
operations. It does not permit that pointer to become the key or stored value
of another keyed operation. This one-level boundary is a restriction of the
formalized fragment, not a restriction inferred from address equality.

### Evaluation

An expression is syntax; its value depends on an environment `ρ`, which supplies
values for variables. `Expr.eval` follows the expression tree and performs each
operation. A memory-valued expression evaluates to a function from addresses to
bytes, so evaluating a load amounts to applying that function:

```lean
example {n : Nat} (ρ : Env n) (m : Expr n .memory) (a : Expr n (.bv n)) :
    (Expr.select m a).eval ρ = (m.eval ρ) (a.eval ρ) := rfl
```

Wide reads use `readWide` to pack those bytes. Alignment annotations do not
change the value:

```lean
example {n : Nat} (ρ : Env n) (w : Width n) (m : Expr n .memory)
    (a : Expr n (.bv n)) (al : Nat) :
    (Expr.awselect w m a al).eval ρ = readWide (m.eval ρ) (a.eval ρ) w.bytes := rfl
```

`Pointer.Term.eval` evaluates the pointer source, while `CompanionExpr.eval`
also takes a keyed-memory environment. After pointer erasure,
`MapExpr.eval` gives the byte-memory source the same kind of meaning;
`RangeExpr.eval` and `Target.eval` interpret the intermediate and target
languages. These byte-memory layers share `Env`; pointer terms use
`Pointer.Environment`, related to it by address observation. The Definitions
chapter includes the core evaluator; the linked Lean sources give the remaining
cases. The Implementation chapter explains which of these semantic choices
have been exercised by conformance tests.

## Syntax

SeaM expressions combine scalar computations with memory operations. The
pointer source is `Pointer.Term n s`: `n` is the address width in bits, and
`s` is the result sort. Its sorts include Boolean, bitvector, pointer and byte
memory. A load can supply a store's address or value, and a conditional can
choose between memories.

```lean
#check Pointer.Term 64 .ptr
#check Pointer.Term 64 (.bv 32)
#check Pointer.Term 64 .memory
```

A pointer and a 64-bit integer are distinct syntax even when they have the
same address bits. Pointer indexing, conversion and one-byte alias queries
are explicit constructors. Wide accesses carry a natural-number width and an
alignment annotation; range operations and StoreMaps are also native terms.

`KeyedExpr` describes whole-pointer companion updates. `CompanionExpr` adds
reads of that layer and their consumers. These are separate ASTs so that the
one-level restriction is visible in their types. Their full constructors,
and those of the byte-memory layers below, appear in the Syntax reference.

### Byte-memory layers

Erasing pointer observations produces `MapExpr`. This language has wide
accesses, ranges and StoreMaps, but its addresses are bitvectors. Its core
fragment has the declaration:

```text
SeaM.Expr (n : Nat) : Ty → Type
```

`n` is the **address width in bits**. The remaining argument is the expression's
result sort: Boolean, bitvector of a given width, or memory. Address width and
value width are independent:

```lean
#check Expr 64 (.bv 32)  -- a 32-bit value in a 64-bit address space
#check Expr 64 .memory   -- memory indexed by 64-bit addresses
#check Expr 64 .bool     -- a Boolean expression in that same setting
```

A byte load ties the memory and address together:

```signature
SeaM.Expr.select {n : Nat} (m : Expr n .memory)
    (a : Expr n (.bv n)) : Expr n (.bv 8)
```

The address must have `n` bits; the result has 8 bits. Arithmetic expressions
also carry `n`, because their operands may contain loads. This prevents mixing
memories and addresses from different address spaces. `MapExpr`, `RangeExpr`
and `Target` use the same address-width/result-sort distinction.

### Memory terms

The byte-memory operations are reads and writes, set/copy/havoc, and StoreMaps.
A StoreMap groups byte writes relative to a common base:

```text
smap(m, base, [(offset₀, value₀), (offset₁, value₁), …])
```

Entries are newest first. Offsets are interpreted modulo the address space;
when two offsets denote the same byte, the first entry wins. A missing entry
leaves the byte in the backing memory `m` unchanged. Entry values are ordinary
expressions and may themselves contain loads or maps.

### Lowering

Lowering replaces the richer memory terms with byte reads, byte writes and
conditionals. It proceeds through an intermediate language:

```text
MapExpr ── expand ── RangeExpr ── compileObservation ── Target
```

The first step, `expand`, replaces maps with store chains and native wide
operations with byte operations. Its result, `RangeExpr`, still contains
set/copy/havoc. The second step lowers reads of these range operations to
byte-level conditionals in `Target`.

Both languages can also embed the core fragment `Expr` through `.core`.
Those embedded terms retain their wide operations until the core compiler
lowers them to `Target`. This is why `RangeExpr` is only partially lowered.
For a wide read over a range-built memory, `RangeRead.term` constructs a pack
of byte reads; `RangeExpr` needs no native wide-read constructor.

The final result is a Boolean or bitvector expression. Memories contribute
through the bytes that expression reads; they are not returned as final
observations. The syntax reference gives the complete declarations.

## Rewriting

Write `R_w(m,a)` for a read of `w` bytes and `W_w(m,a,v)` for a write.
Rewriting tries to answer the read from the most recent relevant write.

### Pointer and scalar equations

Pointer rewrites preserve the observed address, or prove a fact that lets a
memory rule choose a branch. Index flattening preserves the modular offset;
common-base subtraction cancels a shared contribution; one-byte overlap is
address equality. Full-width separation instead requires a statement about
both spans. A one-byte alias fact cannot justify skipping an entire wide access.

Bounds, layout, no-wrap promises and interval facts remain hypotheses.
The development proves what follows from them, not that a frontend or
analysis discovered them correctly. Scalar normalization has its own
bitvector equations for comparisons, extensions, bitwise operators,
concatenation, linear combinations and low-zero facts.

The Pointer rule reference groups these families and links their complete
Lean source modules. The byte-memory judgments below supply the underlying
hit, skip, overlap and map equations. The representation changes do not add
new semantic premises; optimizations based on bounds or alignment do.

### Hit, skip and overlap

At the same address and width, the answer is immediate:

```text
R_w(W_w(m,a,v), a)  →  v
```

A smaller read wholly inside the write extracts the corresponding bytes.
For example, `R_2(W_4(m,a,v), a+1)` returns bits 8–23 of `v`.
A disjoint read skips the write and reads `m`. Partial overlap needs both the
new value and the old memory; byte-level conditionals give the general answer.

The overlap test must respect circular addresses. Let `δ(a,b)` be the unsigned
value of `b-a`. A write of `w` bytes at `a` and read of `r` bytes at `b` are
separated when both `w ≤ δ(a,b)` and `r ≤ δ(b,a)`. Checking only the forward
distance would miss overlap through the end of the address space.

### Using structure

For equal-width accesses aligned to a common power-of-two width, partial
overlap is impossible. They either start at the same address or are disjoint:

```text
R_w(W_w(m,a,v), b)  →  if a = b then v else R_w(m,b)
```

Disjoint objects provide another way to skip a write. Here the justification
is the whole-access bounds and object-layout hypotheses from the semantics.
The rewrite needs a proof of separation, not a particular procedure for
finding it.

### Reading a range operation

A read wholly inside a set range repeats the set byte. A read inside a copy
range reads the source snapshot at the translated address. A read inside
havoc reads the corresponding bytes of the shared havoc memory. A disjoint
read uses the old destination memory.

For partial or unknown overlap, split the read into bytes. Each byte either
hits the range, misses it, or keeps a conditional membership test. Packing
those bytes reconstructs the result. This makes mixed decisions sound even
when only some addresses can be resolved.

### Reading a StoreMap

A map lookup returns the newest entry at the requested offset. If the offset
is absent, it reads the backing memory. When address equality is undecided,
the lookup keeps a conditional and continues with older entries.

The map must preserve write order. Removing duplicate offsets keeps the first
entry; expanding the survivors into stores applies them oldest first. Stored
values retain their original memory dependencies throughout. For example,
moving a store beneath a map must not change the snapshot read by a value
already in that map.

### From rules to derivations

Each rule relates two terms under a condition `P` on the environment.
`Derivation` combines rules into finite sequences and applies them inside
expressions. Conditions can be strengthened; rewriting inside one branch of
an ITE may use that branch's guard.

The rule reference gives the complete core, range and map judgments and their
premises. Range and map rules are written on expanded expressions: wide reads
appear as byte packs and maps as store chains. Expansion correctness connects
these forms to the source terms used above.

## Soundness

### Translation

Evaluation produces a value. Compilation produces another expression, whose
value should be the same. For the core language, `compile` preserves scalar
operations and replaces wide accesses with byte accesses. For example:

```lean
example {n : Nat} (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) :
    compile (Expr.wselect w m a) =
      Target.readBytes (compile m) (compile a) w.bytes := rfl
```

`Target.readBytes` concatenates byte loads in little-endian order;
`Target.writeBytes` extracts bytes and stores them at successive addresses.
`compile_correct` proves that this construction agrees with evaluation for
every environment, including accesses that wrap around the address space.

The byte-memory language takes two steps. `MapExpr.expand` replaces StoreMaps
with store chains and native wide operations with byte packs or byte stores.
`RangeExpr.lower` then resolves each byte read through range updates with
conditionals. Its memory result is a Lean function that builds a target byte
expression for a supplied address. This is why `compileObservation` returns
only Boolean or bitvector observations: it returns `none` for a whole memory.
Core terms embedded in either language use `compile` directly.

The Definitions chapter shows the translation functions and their byte helpers.
The theorem reference gives their preservation statements.

### Preservation

There are two facts to prove. Compilation preserves the meaning of a term,
and every rewrite derivation preserves meaning whenever its premises hold.
Together they give the desired commuting diagram:

```text
             rewrite
       t  ─────────────→  u
       │                  │
 lower │                  │ lower
       ↓                  ↓
   compile t     =     compile u
                  meaning
```

The core theorem is short because it composes those two results:

```lean
theorem compiled_rewrite_sound {n : Nat} {s : Ty} {P : Condition n} {t u : Expr n s}
    (d : Derivation n P t u) (ρ : Env n) (hP : P ρ) :
    (compile t).eval ρ = (compile u).eval ρ := by
  rw [compile_correct, compile_correct]
  exact derivation_sound d ρ hP
```

`d` is the derivation; `hP` says its premises hold in environment `ρ`.
The first proof line replaces both compiled meanings with source meanings.
The second applies the soundness of the derivation.

For the byte-memory source language, `MapExpr.rewrite_compiled` has the same
conclusion. It uses a derivation on expanded terms and requires both scalar
observations to compile successfully. `MapExpr.expand_correct` supplies the
connection between the source and those expanded terms.

### Pointer and companion compilation

`Pointer.Term.erase` maps a pointer to its observed address and preserves
byte-memory operations. `Term.compile_correct` composes that erasure with
the byte-memory compiler: a successfully compiled observation has the same
value as the source observation. `Term.rewrite_compiled` transports the
existing memory derivations across this boundary.

Companions use a second target layer. `KeyedExpr.compileRead` turns keyed
updates into conditionals over reads of root arrays. `CompanionExpr.compile`
then compiles their scalar and data-memory consumers. Its theorem preserves
the same observation function under related scalar and keyed environments.
The companion target still contains keyed-root reads, so this theorem stops
before the solver boundary. That boundary is modelled separately in
`SeaM/Boundary/`, one step per module.

* Width expansion. `compileBoundary_correct` shows that the C++ byte-address
  builder gives every term the meaning `compile` gives it, and
  `staged_correct` shows the same for the staged expansion that keeps reads
  over array constants (`WideExpand.lean`).
* Read sharing. `Linear.shared_eq` shows that two indices with equal linear
  forms are equal in every environment (`LinearForms.lean`). Then
  `merge_lowSat_iff` and `merge_equisat` show that giving two reads with
  equal indices one constant preserves satisfiability (`Ackermann.lean`).
* Ackermann lowering, unsat. `Ackermann.unsat_sound` shows that if the
  lowered query is unsatisfiable, so is the original. It has no premise about
  which pairs of reads the tests dropped.
* Ackermann lowering, sat. `Ackermann.equisat` gives equisatisfiability when
  every pair of reads is constrained, never equal, or dropped by an exact
  test (the `Covered` hypothesis). `sat_of_checked` and `sat_of_firstChecked`
  model the C++ probe: a lowered model that passes it, with `Covered` for the
  pairs the probe checks, is a model of the original query.
* The `analyze` precondition. For a `Target` query whose lowered arrays pass
  `analyze`, `AckermannAnalyze.orig_iff_origSat` ties satisfiability of the
  query to the abstract statement, and `equisat_target` and
  `unsat_sound_target` restate `equisat` and `unsat_sound` for it.
* Inlined const-array definitions. `ConstArrayDefs.lowers_unsat_sound` shows
  that unsat of the inlined query is sound, provided each inlining step has a
  fresh tail constant (`TailFresh`). A sat answer is covered only by the
  exclusivity check (`lowers_holds_orig`), not by this theorem.

Two parts remain unformalized. The syntactic replacement of selects by
constants (`rewriteDag`) is not modelled: the Ackermann results take the
lowered query's meaning as given. Nor is the C++ pair loop proved complete:
nothing shows that every unconstrained pair goes through a proved test. The
sat results assume it as the `Covered` hypothesis; `unsat_sound` does not
need it. No theorem composes the companion
step with these boundary steps.

For this layer, the commuting argument is equally small:

```lean
example {n : Nat} {s : Pointer.PTy} (e f : Pointer.CompanionExpr n s)
    (ρ : Pointer.Environment n) (κ : Pointer.KeyedEnv n)
    (h : Pointer.observe s (e.eval ρ κ) = Pointer.observe s (f.eval ρ κ)) :
    e.compile.eval (Pointer.eraseEnv ρ) (Pointer.eraseKeyedEnv κ) =
      f.compile.eval (Pointer.eraseEnv ρ) (Pointer.eraseKeyedEnv κ) := by
  rw [e.compile_correct ρ _ (Pointer.eraseEnv_related ρ) κ,
      f.compile_correct ρ _ (Pointer.eraseEnv_related ρ) κ]
  exact h
```

Here `h` is the rewrite's semantic conclusion after its premises have been
discharged. Pointer equations are not all constructors of the older
`SMapDerivation` judgment. The theorem reference exposes the actual boundaries
rather than suggesting one universal syntax or one rewriter implementation.

### Object steps

A rewrite under the object reading must preserve the bridge's condition, not
only the value, because a later step may rely on `Agree` of the term it
rewrites. `Trail` collects the steps that do: each keeps `Agree` and the
observed value in every execution where its premise holds (`trail_sound`).
Validity in each reading separately is not enough. In the example of the
Semantics chapter, the resolve is a flat equality and the skip is an object
equality, and the start agrees; yet the start reads 7 and the end reads 0
(`tags_agree_not_sound`). The trail rejects the resolve because its premise,
`p` inside its object, fails.

The solver needs the unsat form, `trail_unsat`. On a disjoint layout,
suppose the end of a trail is false in every execution that meets the
trail's premises. Then the start is false in every such execution where it
agrees. `agree_vc` supplies that agreement for a verification condition with
one guard per block: where the condition is true and every recorded access
stays inside its object, the condition agrees. What remains is a property of
the program, not of any rewrite: every executed access stays inside its
object (A-INB). The C++ checks it with a separate job (`sea-vc --check-inb`).
The Lean does not yet show that the C++ emits conditions of this shape.

## Discussion

Zhou's thesis introduces the memory theory in Chapter 4 and Store-Map in
Chapter 6. Its word-level read-over-write rules expose the same choices used
here: return the stored value, skip the write, or retain a conditional.
Object structure helps decide those choices before lowering to a solver.

This formalization develops their justification in a concrete byte model.
Reads and writes have independent widths, overlap can be partial, and address
arithmetic is modular. Object separation is derived under explicit layout and
whole-access bounds hypotheses. These choices make boundary cases such as a
full-address-space access part of the statement rather than an implicit
convention. The resulting compilation and rewrite theorems are checked in Lean.

The formalization does not cover all of the thesis. In particular, it proves
rules under address facts without proving the Address Range Map analysis that
can discover those facts. The distinction matters: correctness of a rewrite
rule and correctness of a procedure that decides its premises are separate
results.

InitialWords is a further change of representation, with separate encoding
and model-replay contracts. Encoding supports the UNSAT direction; replay
needs its own conditions for direct aligned reads. Those contracts are given
in the InitialWords supplement, rather than being included in the rewrite
equality theorem.

## Implementation

The theory now gives a criterion for implementation correctness: the program
encoding must have the stated meaning, and each transformation must meet the
hypotheses of its rule. The implementation chapter develops this connection
through executable conformance tests and a versioned rule-correspondence
inventory. Its evidence and remaining gaps are recorded separately in
[ImplementationConnection.md](ImplementationConnection.md).
