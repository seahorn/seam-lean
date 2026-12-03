# Rule equations

A memory rewrite answers a local question: which write supplies the bytes
of this read? The simplest answer is a single byte store. Wider accesses,
ranges and StoreMaps preserve that answer while avoiding a long chain of
byte comparisons. Pointer companions add a second question: can the loaded
address reuse a stored pointer record?

This chapter follows those questions. Each section gives the equation, the
facts that permit it, and the reason those facts suffice. Linked Lean
statements give the exact types and quantifiers; selected statements are
also displayed below. We move from address geometry and alignment to object
bounds, range membership and integer strides, then to pointer records and
bit reassembly. Each step explains what lets a read keep or skip a write.

## Notation

Fix an address width `n` and let `N = 2^n`. Addresses and their addition and
subtraction are modulo `N`. Write `a(p)` for the address of pointer `p` and
`δ(p,q) = (a(q) - a(p)).toNat` for the forward distance from `p` to `q`.
Distances and access widths in the equations below are natural numbers.

Within this chapter, `Term`, `KeyedExpr` and `CompanionExpr` mean the types
in `SeaM.Pointer`. The following names abbreviate source types in prose:

| Short name | Lean type at the fixed width |
|---|---|
| `Ptr` | `Term n .ptr` |
| `Byte` | `Term n (.bv 8)` |
| `Bits k` | `Term n (.bv k)` |
| `Mem` | `Term n .memory` |
| `Comp s` | `CompanionExpr n s` |
| `Keyed` | `KeyedExpr n` |

These are presentation abbreviations, not new declarations. `Ptr` is a
pointer term; `a(p)` is its evaluated address. We keep keyed memory distinct
from byte memory because a keyed cell contains a whole pointer record.

Write `P ⊢ e ≈ f` for `Term.ObsEquiv P e f`: in every environment satisfying
`P`, the two terms have equal observations. For a pointer the observation
is its address; for a memory it is the entire byte function. We omit `P`
when the equation is unconditional. Equations using evaluated values are
ordinary equalities. For companion terms, `≈` likewise means equal
observations for every source and keyed environment `ρ, κ`; keyed equations
use equality of the complete records. Scalar target equations use
`Target.Equiv`, equality of evaluations in every target environment.
Alignment annotations are omitted from notation when
they do not affect the equation.

## Address equality and one-byte reads

A byte store changes one address. A read therefore needs just one test:

```text
read(store(m, p, v), q)
  ≈ if a(p) = a(q) then v else read(m, q)
```

The typed term for this test is `unitOverlap p q`. Its meaning is intersection
of two one-byte footprints, which is exactly address equality. The alias
marker changes the role of the question without changing its Boolean value.
It does not compare pointer records or assert that their bases match.

When the addresses are equal, the equation reduces to `v`. When they differ,
it reduces to the old read. Nothing about metadata is needed: a pointer
reconstructed from bits can hit a write made through a pointer with metadata.
The statements are [`Term.row`](../SeaM/Pointer/Rules.lean#Term.row), [`Term.row_hit`](../SeaM/Pointer/Rules.lean#Term.row_hit), [`Term.row_skip`](../SeaM/Pointer/Rules.lean#Term.row_skip).

Address arithmetic supplies some of these decisions. A common summand can
be cancelled from an equality modulo `N`; a constant nonzero difference
proves inequality. This does not justify cancelling from an unsigned
inequality across overflow. For example, in eight bits `0 < 1`, but adding
255 to both sides produces `255 < 0`, which is false. The decision equations
are in [Pointer.Decide.Equality](../SeaM/Pointer/Decide/Equality.lean); interval and
parent-bound arguments have their additional hypotheses in
[Pointer.Decide.Intervals](../SeaM/Pointer/Decide/Intervals.lean) and
[PointerParentBounds](../SeaM/Pointer/Decide/ParentBounds.lean).

<!-- lean-declarations: Pointer.Term.row -->

```lean
example : (0 : BitVec 8) < 1 ∧
    ¬ ((0 : BitVec 8) + 255 < (1 : BitVec 8) + 255) := by decide
```

## Wide reads: containment, separation and fallback

Let `write_w` write `w` bytes and `read_r` read `r` bytes, in little-endian
order. The widths satisfy `0 < w,r ≤ N`. A read wholly inside the write
extracts the corresponding bits:

```text
δ(p,q) + r ≤ w  ⊢
  read_r(write_w(m, p, v), q) ≈ extract(v, 8·δ(p,q), 8·r)
```

The same pointer and width give `wide_hit`. For two different pointer
terms with equal starts, `wide_sub` gives the same result at `δ = 0` and
`r = w`. For a skip,
both circular directions matter:

```text
w ≤ δ(p,q)  and  r ≤ δ(q,p)  ⊢
  read_r(write_w(m, p, v), q) ≈ read_r(m, q)
```

The first inequality puts the read start beyond the write. The second keeps
the read from wrapping back into it. Different starts alone are insufficient:
a four-byte write at 10 overlaps a four-byte read at 12. Even when starts
are far apart in one direction, wrapping can make their spans intersect.
See [`wide_hit`](../SeaM/Pointer/Companion/Wide.lean#wide_hit), [`wide_sub`](../SeaM/Pointer/Companion/Wide.lean#wide_sub), [`wide_skip_circular`](../SeaM/Pointer/Companion/Wide.lean#wide_skip_circular).

Partial overlap has a precise fallback. For each byte address `q`, use

```text
read(write_w(m, p, v), q)
  ≈ if δ(p,q) < w then byte(v, δ(p,q)) else read(m, q)
```

and assemble the read's bytes in little-endian order. This equation also
covers a write of `N` bytes. Its width stays a natural number: converting
`N` to an `n`-bit length would turn it into zero and reverse the answer.
The direct equation is [`wide_byte_in`](../SeaM/Pointer/Companion/Wide.lean#wide_byte_in).
The byte-core term builders in [WideOps](../SeaM/Core/WideOps.lean) express byte
selection with constant extracts and conditionals.

<!-- lean-declarations: Pointer.CompanionExpr.wide_sub Pointer.CompanionExpr.wide_skip_circular -->

```lean
example : ¬ Separate (10 : BitVec 8) 4 (12 : BitVec 8) 4 := by
  unfold Separate; decide
example : ¬ Separate (254 : BitVec 8) 4 (0 : BitVec 8) 4 := by
  unfold Separate; decide
example : BitVec.ofNat 8 256 = 0 := by decide
```

## When alignment removes partial overlap

Equal-width accesses need no partial-overlap case when their starts have
the same residue modulo the width and that width divides `N`:

```text
w divides N  and  a(p) mod w = a(q) mod w  ⊢
  read_w(write_w(m, p, v), q)
    ≈ if a(p) = a(q) then v else read_w(m, q)
```

These premises partition the address circle into disjoint `w`-byte cells.
The accesses either name the same cell or different cells. They also explain
why a one-byte alias marker is sufficient here: the geometry has already
ruled out partial overlap. Without the divisibility premise, wrapping can
break that partition.

Alignment promises establish the common residue when both promised
alignments are multiples of `w`. The promises must hold for the evaluated
addresses; merely attaching an annotation proves nothing. A second form
uses divisibility of the modular difference between starts.
[`Term.wide_row_congruent`](../SeaM/Pointer/Rules.lean#Term.wide_row_congruent), [`Term.wide_row_diff_dvd`](../SeaM/Pointer/Rules.lean#Term.wide_row_diff_dvd), [`Term.wide_row_aligned`](../SeaM/Pointer/Rules.lean#Term.wide_row_aligned)
state these alternatives. Companion terms have congruent and aligned
versions with the corresponding premises.

<!-- lean-declarations: Pointer.Term.wide_row_congruent -->

```lean
example : (0 : BitVec 3).toNat % 3 = (6 : BitVec 3).toNat % 3 := by decide
example : ¬ Separate (0 : BitVec 3) 3 (6 : BitVec 3) 3 := by
  unfold Separate; decide
```

## When objects establish separation

Objects provide another way to justify the wide skip. Suppose `A` and `B`
occupy disjoint, nonwrapping intervals. If the entire write fits in `A` and
the entire read fits in `B`, their spans cannot meet:

```text
valid disjoint placement(A,B)
write of w bytes in A; read of r bytes in B  ⊢
  read_r(write_w(m, p, v), q) ≈ read_r(m, q)
```

Each access retains its own width. Checking only its start would permit an
access to cross the object's end into the other object. Allowing an object's
placement to wrap would invalidate the ordinary interval argument too.
`RegistryDisjoint` and the two `rangeCond` premises express these facts in
[`Term.wide_skip_objects`](../SeaM/Pointer/Rules.lean#Term.wide_skip_objects).

This rule uses explicit objects. A pointer's `base` field is an address,
not an object identifier; distinct fields do not establish disjoint objects.
The Implementation chapter explains how production supplies placement and
bounds and how those conditions are checked.

<!-- lean-declarations: Pointer.Term.wide_skip_objects -->

## Removing impossible branches

An access through a conditional pointer must satisfy the bounds of the
selected branch. A positive-width access cannot fit in a zero-size object.
Under that access's bounds premise, such a branch cannot be selected, so
removing it preserves the address and therefore the read or write.
[`prune_address`](../SeaM/Pointer/Prune.lean#prune_address) states this
using the guarded premise of the **original** pointer. Assuming the bounds
of the pruned pointer instead would lose the justification for removing it.

A range needs a different argument: a zero-length operation is allowed even
at a zero-size object. Its guarded premise therefore says “length zero” at
a removed branch. Either the surviving address agrees with the original,
or the operation changes nothing. If every branch is removed, the premise
forces length zero. A copy then returns the destination memory even when
it is the source address whose branches were removed.
[`mcopy_prune`](../SeaM/Pointer/Prune.lean#mcopy_prune) keeps the source
and destination premises separate;
[`mcopy_noop_src`](../SeaM/Pointer/Prune.lean#mcopy_noop_src) covers the
all-removed source. The leaf recognizer remains external to these equations.

## Sets, copies and havoc

A range operation changes a contiguous circular interval. Its length `l`
is an `n`-bit value, so zero denotes an empty range and a full-circle
range of `N` bytes is not expressible. Define membership by
`inside(d,l,q) := δ(d,q) < l.toNat`. The three read equations are:

```text
read(set(m, d, l, v), q)
  ≈ if inside(d,l,q) then v else read(m,q)

read(copy(md, ms, d, s, l), q)
  ≈ if inside(d,l,q) then ms[a(s) + (a(q)-a(d))] else read(md,q)

read(havoc(m, h, d, l), q)
  ≈ if inside(d,l,q) then read(h,q) else read(m,q)
```

A copy reads `ms`, the supplied source snapshot. Overlapping source and
destination ranges do not turn it into a sequence of reads from the updated
destination. Havoc reads one supplied memory `h`; repeated reads of an
address see the same byte. It does not generate a fresh byte per read.

For a wide read, complete containment gives a repeated-byte value for set,
a translated source read for copy, or a read from `h` for havoc. Complete
separation gives the old destination read. A partially intersecting read
uses the byte equations above. [CompanionExpr's range equations](../SeaM/Pointer/Companion/Ranges.lean)
state the hit and skip conditions with `RangeContains` and `RangeDisjoint`.
[MemOps.Wide](../SeaM/MemOps/Wide.lean) supplies the byte-core fallback and
its translation. The proof checks membership byte by byte, then packs the
results in the same order on both sides.

## StoreMaps and grouping

A StoreMap is a compact list of byte writes relative to one base. Entries
are newest first. Reading the head entry is another byte read-over-write:

```text
read(smap(m,b,(k,v)::es), q)
  ≈ if a(q)-a(b) = k mod N then v else read(smap(m,b,es),q)
```

Lookup compares modular offsets, not raw integers. At eight bits, offsets
0 and 256 name the same cell. If both occur, the first entry wins. Pruning
therefore keeps the first occurrence of each modular key. The key argument
in [`storeMap_collect`](../SeaM/Pointer/Companion/StoreMap.lean#storeMap_collect)
is that pruning preserves first-match lookup, and hence every memory read.
The same file gives the read equation and the no-op rule for inserting the
value already stored at that key.

Several comparisons can share a branch when they return the same byte:

```text
if c1 then v else if c2 then v else z
  ≈ if (c1 or c2) then v else z
```

The guards may overlap. What matters is that every retained guard represents
the right address comparison and every skipped write is disjoint under the
premise. A different-valued write cannot disappear just because later writes
share a value. [`GroupedRead.sound`](../SeaM/Pointer/Grouping.lean#GroupedRead.sound) separates
those memory facts from the Boolean grouping equation; `smap_same_group`
applies it to a run of equal-valued entries.

```lean
example : BitVec.ofInt 8 256 = BitVec.ofInt 8 0 := by decide
```

## Index promises and stride separation

An index forms an address from a base and a linear combination of indices.
Suppose its integer offset is `c + k + S`, where `S` is the sum of the
stride products. A StoreMap entry at offset `o` cannot match when

```text
g divides S  and  g does not divide (o-c-k).
```

That is an integer argument. To use it for modular addresses, the rule must
also prevent reduction modulo `N` from creating an equality. One version
requires both integer addresses to lie in `[0,N)`. Other versions use the
specific signed or unsigned index promises and bounds on the entry offset.
[`Term.smap_stride_skip`](../SeaM/Pointer/Index/Stride.lean#Term.smap_stride_skip), [`Term.smap_stride_skip_p2`](../SeaM/Pointer/Index/Stride.lean#Term.smap_stride_skip_p2), [`Term.smap_stride_skip_p2_nuw`](../SeaM/Pointer/Index/Stride.lean#Term.smap_stride_skip_p2_nuw), [`Term.smap_stride_skip_promised`](../SeaM/Pointer/Index/Stride.lean#Term.smap_stride_skip_promised) expose
these alternatives separately.

The distinction matters even for small constants. Modulo 256, an integer
offset of 258 equals 2. Although 3 divides 258 and does not divide 2, the
two addresses coincide. A stride argument without the required bounds would
incorrectly skip the entry. `IndexPromise` supplies facts about the integer
calculation; an index flag alone does not change the evaluated address.
[Index chains](../SeaM/Pointer/Index/Chains.lean) and
[stride spans](../SeaM/Pointer/Index/StrideSpans.lean) extend the argument to nested
indices and whole accesses, with their own exactness and span premises.

<!-- lean-declarations: Pointer.Term.smap_stride_skip -->

```lean
example : BitVec.ofInt 8 258 = BitVec.ofInt 8 2 := by decide
example : (3 : Int) ∣ 258 ∧ ¬ (3 : Int) ∣ 2 := by decide
```

## Normalizing an index

Moving a constant index into the constant offset preserves the address:

```text
index(b, pre ++ [(v,s)] ++ post, c, k)
  ≈ index(b, pre ++ post, c + s·z, k),  where z mod N = v.
```

Signed and unsigned readings of `v` both satisfy the address equation.
Retaining a flag requires more: the old `IndexPromise` must imply the new
one using that flag's integer reading. The sum is unchanged and the
remaining product bounds are a subset of the original bounds.
[`index_fold`](../SeaM/Pointer/Index/Normalization.lean#index_fold) and
[`indexPromise_fold`](../SeaM/Pointer/Index/Normalization.lean#indexPromise_fold)
state these two obligations separately. A dropped flag supplies no promise
to later rules; it changes no address.

Nested unflagged indices merge by concatenating their index lists, inner
first, and adding their constant offsets. An empty index with zero total
offset reduces to its base. These are address equations, not permission to
invent a no-wrap promise for the merged node. See
[`index_merge`](../SeaM/Pointer/Index/Normalization.lean#index_merge) and
[`index_trivial_obs`](../SeaM/Pointer/Index/Normalization.lean#index_trivial_obs).

## Whole-pointer companions

A companion maps address keys to whole pointer records. Its store and copy
rules resemble byte memory's, but the returned value is a pointer:

```text
kread(kstore(K,p,v),q) = if a(p)=a(q) then v else kread(K,q)
kread(kcopy(Kd,Ks,d,s,l),q)
  = if inside(d,l,q) then Ks[a(s)+(a(q)-a(d))] else kread(Kd,q)
```

Copies again read the source snapshot. A zero-length copy changes nothing;
a store at an already stored key absorbs the older store; joining a memory
with itself changes nothing. [KeyedMemory and KeyedExpr rules](../SeaM/Pointer/Keyed/Rules.lean)
connect these equations to compiled reads.

A data-memory load, however, gives address bits. The companion's candidate
may be stale, so exact reconstruction checks it:

```text
candidate = kread(K,key)
exactLoad(K,key,bits)
  = if a(candidate)=bits then candidate else fromBits(bits)
```

Both branches have address `bits`. If the guard holds, the result is the
candidate record; without it, only address agreement is guaranteed.
[`exact_address`](../SeaM/Pointer/Companion/Load.lean#exact_address), [`exact_record`](../SeaM/Pointer/Companion/Load.lean#exact_record) state
these two conclusions. A passing guard does not establish the record's
historical metadata. Replacing the conditional by the candidate requires
the guard as a premise.

This address guarantee is enough to use an exact load as the pointer for a
byte read, wide write or range copy. The consumer rules substitute its
address without making a metadata claim. `KeyedExpr.store` and
`KeyedExpr.copy` take `Term` keys and values, so a keyed load cannot be
nested inside a key. The consumer rules above cover an exact load feeding
a memory operation.

<!-- lean-declarations: Pointer.CompanionExpr.exact_record -->

## Reassembly and scalar simplification

A pointer split into bytes can be recovered at the level of addresses by
reassembling adjacent slices in the right order. If a concat tree covers
exactly bits `[0,n)` of `toBits(p)`, then

```text
fromBits(reassembled bits) ≈ p.
```

`SliceAssembly` records the interval represented by each subtree. A join
places the high slice above the low slice and requires their boundaries to
meet. Induction on that certificate proves the represented slice, regardless
of the tree's shape. [`SliceAssembly.resolve`](../SeaM/Pointer/Reassembly.lean#SliceAssembly.resolve)
then gives address equality. It does not recover the original record's
metadata. Conditional resolution proves the same fact in each branch under
that branch's condition.

<!-- lean-declarations: Pointer.SliceAssembly.resolve -->

## Scalar rules and width conditions

Scalar rules simplify the comparisons and bit slices left by memory
rewriting. Boolean folding, for example, removes duplicate conjuncts and
recognizes a contradiction:

```text
c and c and rest = c and rest
c and (not c) and rest = false
```

These are list forms of pure Boolean functions.
[TargetBooleanFolds](../SeaM/Target/BooleanFolds.lean) gives the list forms,
including permutation and removal of neutral elements.

Slice rules need more care. Write `slice(x,s,l)` for `l` bits starting at
bit `s`, counted from the low end. If `lo` has width `k`, then

```text
s+l ≤ k  ⊢ slice(concat(hi,lo),s,l) ≈ slice(lo,s,l)
k ≤ s    ⊢ slice(concat(hi,lo),s,l) ≈ slice(hi,s-k,l)
```

A slice crossing the boundary takes the bits of `lo` from `s` to its top
and places the lowest `l-(k-s)` bits of `hi` above them. Nested slices can merge their offsets
when the outer slice fits inside the inner one. Without that containment,
merging can replace zero padding with bits that the inner slice discarded.
[PointerSliceRules](../SeaM/Pointer/Scalar/Slice.lean) states these cases and
includes a counterexample to unconditional nested-slice merging. Casts in
the Lean equations reconcile equal width expressions; they do not change bits.

Low-zero facts provide a useful bridge from scalar arithmetic to alias
decisions. `LowZero k x` means that the lowest `k` bits of `x` vanish, with
`k` bounded by the value's bit width `b`. If `x` has `i` low zeros and `y`
has `j`, then

```text
x+y has at least min(i,j) low zeros
x*y has at least min(b,i+j) low zeros.
```

The bounds make the claim valid even when arithmetic wraps. Powers of two
up to `2^b` divide the modulus, so modular reduction preserves the required
divisibility. If another value is not divisible by the same power of two,
it cannot equal `x`. [LowZero](../SeaM/Target/LowZero.lean) proves these facts
about values; it does not certify a recognizer that computes the counts.

The source index also lists constant folding, extensions, additive forms
and bitwise equations. Their exact statements retain the operand widths
and signedness. The important audit distinction is between an unconditional
bit-vector identity and a simplification that needs a bound or divisibility
fact; modular equality alone does not justify an integer inequality.

## Where the premises come from

The equations are conditional on mathematical facts. This table connects
those facts to the implementation without making the theorem responsible
for verifying a recognizer. The Implementation chapter describes the checks
and trust boundary in more detail.

| Family | Premise | Supplied by |
|---|---|---|
| Byte equality and scalar identities | Equality, disequality, or the stated width conditions | Unconditional algebra proves the identity; a firing must establish any additional condition. |
| Wide hit, sub and skip; range operations | Complete span containment or separation, with each access's own width | Address/range reasoning must justify the stated geometry; different starts alone do not suffice. |
| Alignment | Divisibility and alignment of evaluated addresses | Trusted front-end annotations carried on the access; attaching metadata is not a proof. |
| Objects | Nonwrapping disjoint placement and complete-access bounds | Segment admission/placement and the access's A-INB condition. |
| Interval decisions | Bounds for each evaluated address | A separate obligation; an ARM report alone does not establish it. |
| StoreMap pruning and grouping | First modular-key match and valid retained/skipped comparisons | First-match list algebra, plus the premises of each address decision. |
| Stride | Index promises and the entry's integer bounds | The access's own A-INB and layout interval in `smap_stride_skip_own_layout`; flags alone imply no promise. |
| Exact companion load | The candidate address equals the loaded bits | `--ptr-companion=check` tests the guard; assume mode assumes it. Neither establishes historical metadata. |
| Conditional pruning | Original guarded access/range bounds | A-INB of the original pointer; removed range branches allow length zero. |
| Index folding | Modular address equality; promise implication if a flag is kept | Constant arithmetic with the flag's signed/unsigned reading and faithful storage of the folded constant. |
| Reassembly | Slices cover the required interval in order | A `SliceAssembly` certificate; recognizer correctness remains external. |

The production-facing stride endpoint is
[`Term.smap_stride_skip_own_layout`](../SeaM/Pointer/Decide/ParentBounds.lean#Term.smap_stride_skip_own_layout).
Its premises concern the executed access, not an arbitrary parent node.

## From local equations to compiled queries

A local equation becomes useful when it can replace a subterm and survive
translation. The congruence lemmas show that address observations suffice
for the modeled pointer consumers. They do not grant arbitrary access to
pointer metadata. [`Term.ObsEquiv.compiled`](../SeaM/Pointer/Syntax.lean#Term.ObsEquiv.compiled) then
transports an equation to any successfully compiled endpoints under related
source and target environments:

```text
P ⊢ e ≈ f; ρ ~ σ; P ρ; e compiles to te; f compiles to tf
  ⇒ eval(te, σ) = eval(tf, σ).
```

The proof rewrites each compiled evaluation to the source observation,
then uses the equation. This is the same short commuting argument as in
the Soundness chapter. Its substantial dependencies are the semantics,
translation correctness and the individual rule premises.

Companion equations take a parallel route. The wide containment/skip,
range and StoreMap equations above are evaluated equalities of
`CompanionExpr`, rather than `Term.ObsEquiv` judgments.
[`CompanionExpr.compile_correct`](../SeaM/Pointer/Companion/Load.lean#CompanionExpr.compile_correct)
identifies each compiled evaluation with its source observation under
`EnvRel ρ σ`, using `eraseKeyedEnv κ` for the target keyed environment.
Rewriting both endpoints by this theorem transports the equation. For
`Term` equations, [`Term.rewrite_compiled`](../SeaM/Pointer/Syntax.lean#Term.rewrite_compiled)
packages the corresponding commuting argument. Neither route requires
pointer records with equal addresses to have equal metadata.

<!-- lean-declarations: Pointer.Term.ObsEquiv.compiled Pointer.CompanionExpr.compile_correct -->

For Boolean queries, `Term.sat_iff_compiled` also lifts a target environment
back to a source environment. For keyed reads, `KeyedExpr.read_sat_iff`
and `read_violation_sat_iff` provide the corresponding connections in
[PointerKeyedSyntax](../SeaM/Pointer/Keyed/Syntax.lean). External premises must
be encoded in the query or justified separately. These results do not
prove that a normalizer decides every true address equality, or that the
final SMT encoding eliminates all retained memory roots correctly.

The following reference chapters expose the exact ASTs, byte-rule judgments,
compilation statements and definitions. They support this argument rather
than continue it with new assumptions. InitialWords is a separate
byte-to-word memory result with its own contracts.
