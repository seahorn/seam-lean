-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.View

/-! # The object semantics of pointer terms

`Term.eval` reads SeaM flat: one memory indexed by address. This file adds a
second reading of the same syntax, the *object semantics* `evalO`, beside it.
Nothing here changes `Term.eval` or any theorem about it.

* **Cells.** An object memory (`MemoryO`) is indexed by a key and a full
  `n`-bit address: `MemoryO n = Key → Address n → Byte`, where a key is an
  object (`some k`, a registry index) or the gap (`none`). Addresses are
  circular `n`-bit words, not integer offsets.
* **Pointers.** An object pointer is a flat pointer value together with its
  provenance: the provenance `provO` of the leaf the evaluation selects (the
  ite conditions that select the leaf are read in the object semantics).
  `provO` is the base of a registered base variable, carried through node
  chains and through an ite whose branches agree. A `fromInt` or a
  `fromBits` has no provenance (the owner rule decides its accesses), as in
  the C++ (SeaMRules.hh at sea-mlir a8ea692), where `view` of a pointer
  constructor is none: `from_int` and `from_bits` are not observation
  markers (ExprOpPtr.hh:275-281), so `viewSum` does not see through them
  (:1425-1434), and `viewNode` (which `viewOnce` tries after `viewSum`,
  :1297-1302) reads only a node chain over a base or an ite (:1371-1381).
  `View.view` reads a conversion through; `provO` is that reading without
  it. At sea-mlir 2563aae `Rules::prov` (SeaMRules.hh:1358-1443) computes
  this provenance in the C++ (an ite of leaves with different provenances
  is Mixed, a constructor or a plain sum has no object), and an object
  decision reads a view base only when it is `prov`'s object (`provAgrees`,
  :1454-1465). A resolved `from_bits` is no longer a `from_bits`: the C++ rewrites
  `from_bits(to_bits(p))` to `p` (`ptr.load-resolve`), and the result has
  `p`'s provenance (`loadResolve`, :4571-4577; :4864-4869 at 2563aae). So `ptr.load-resolve` is
  not an O equality: `from_bits(to_bits(p))` has no provenance, `p` has
  `provO p`. It is a rule with a side condition (`keyO_loadResolve` and its
  corollaries in `SeaM.Object.Bridge`): if `p` has provenance `k`, then
  `own` maps `p`'s address to `k`. Under it the two terms use the same cell
  as the address of a byte access (select, store) or a cell compare
  operand; a wide, range or store-map access needs the side condition on its
  whole footprint (not stated). In a flat execution the
  side condition follows from `Agree` and `InObject` of `p` and `OwnsViews`
  (`loadResolve_cell_of_inObject`).
* **Byte accesses.** A `select` / `store` through a pointer with provenance
  `k` uses the cell `(some k, A)` at its address `A`, whatever `A` is (an
  address outside object `k` is still a cell of `k`). An access through a
  pointer with no provenance uses the cell `(own A, A)`, where `own` is the
  owner map of the layout: the object that contains `A`, or the gap. `own` is
  a parameter; `OwnsViews` and `canonicalOwner` say which maps are owner maps
  of a layout.
* **The cell compare.** `unitOverlap(p, q)` (ROW's compare, the C++
  `IS_OVERLAP(p, 1, q, 1)`) is the compare of the cells the two byte
  accesses would use: the same key (`keyO`) and the same address. So
  `Term.row` is an equality of the object semantics (`row_O`).
* **Everything else off memory** (scalars, Booleans, addresses, `to_int`,
  `ptrEq`, `diff`) is read as in `Term.eval`, on the flat pointer value.
* **Wide accesses, range operations and store-maps.** These access many
  bytes through one pointer. Each byte at address `X` uses the cell
  `(keyAt own p X, X)`: the provenance `k` of the access pointer `p` for
  every byte of the access, or, when `p` has none, the owner `own X` of that
  byte's own address. So a `w`-byte access through provenance `k` at `A`
  uses the cells `(some k, A + i)`, `i < w`, also where `A + i` leaves
  object `k`, as a byte access does at its one address. The provenance is a
  property of the access, not of its bytes: the C++ decides a wide or range
  access by the view of its address over the whole span (`wide.skip`,
  `row.mfill-skip-disjoint`, the store-map entry decisions), so keying every
  byte by it makes the cross-object rules on these accesses equalities of
  the object semantics with no premise (`SeaM.Object.Rules`). Keying the
  bytes outside object `k` by their owner instead would make them depend
  on the access staying inside `k`, which is `Agree`'s job. The footprints,
  matching `Term.eval` byte for byte:
  - `wselect w m a` reads byte `i` from `a + i`, `i < w` (`readWideO`);
    `wstore w m a v` writes byte `i` of `v` there;
  - `mset m d len v`, `mhavoc m h d len` write the circular range
    `inRange d len`; `mhavoc` takes the byte of `h` at the written cell;
  - `mcopy md ms d src len` writes `X` in `inRange d len` with the byte of
    `ms` at address `src + (X - d)`, read through `src`'s provenance;
  - `mfill m d data` writes byte `j` of `data` at distance `j < data.length`
    from `d`;
  - `smap m b es` writes the value of the entry with offset `X - b` at `X`,
    through `b`'s provenance.
  The writes are `patchO`: the written cells change, every other cell of
  every key keeps its byte.

An O model (`EnvO`) is a flat environment for the non-memory variables
together with an object memory for each memory variable. A flat environment
induces the O model whose memories agree with the flat memory at every key
(`EnvO.lift`). -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

/-- A cell key: an object (registry index) or the gap (`none`). -/
abbrev Key := Option Nat

/-- An object memory: a byte for every key and every `n`-bit address. -/
abbrev MemoryO (n : Nat) := Key → Address n → Byte

/-- The provenance of an object pointer: an object (registry index), or none. -/
abbrev Prov := Option Nat

/-- The values of the object semantics: a pointer carries its provenance, a
memory is an object memory, the other sorts are as in `PTy.Value`. -/
abbrev _root_.SeaM.Pointer.PTy.ValueO (n : Nat) : PTy → Type
  | .bool => Bool
  | .bv bits => BitVec bits
  | .ptr => Pointer.Value n × Prov
  | .memory => MemoryO n

/-- An O model: the flat environment `env` gives the non-memory variables
(its memory slots are not read), and `mem` gives the object memories. -/
structure EnvO (n : Nat) where
  env : Environment n
  mem : Nat → MemoryO n

/-- The O model a flat environment induces: every key of a memory variable
holds the flat memory. -/
def EnvO.lift {n : Nat} (ρ : Environment n) : EnvO n :=
  ⟨ρ, fun name _ => ρ .memory name⟩

/-- The provenance of a pointer term in the object semantics, read from its
leaf: a registered base variable names its object; a node keeps its base's
provenance; an ite has the provenance of its branches when they agree; a
pointer built from an integer or from bits (`fromInt`, `fromBits`) has none.
`evalO` gives a pointer the `provO` of the leaf it selects. -/
def provO {n : Nat} (B : Bases) : Term n .ptr → Prov
  | .var _ name => B name
  | .ite _ t e => if provO B t = provO B e then provO B t else none
  | .index b _ _ _ _ => provO B b
  | .fromInt _ => none
  | .fromBits _ => none

/-- The cell key of a byte access through an object pointer: its provenance,
or the owner of its address when it has none. -/
def keyO {n : Nat} (own : Address n → Key) (p : Pointer.Value n × Prov) : Key :=
  match p.2 with
  | some k => some k
  | none => own p.1.addr

/-- Write one byte at key `K` and address `A`. -/
def storeO {n : Nat} (M : MemoryO n) (K : Key) (A : Address n) (b : Byte) : MemoryO n :=
  fun k => if k = K then storeByte (M k) A b else M k

/-- The cell key of the byte at address `X` of an access through an object
pointer: its provenance for every byte of the access, or the owner of the
byte's own address when it has none. `keyO` is its value at the pointer's
address (`keyO_eq_keyAt`). -/
def keyAt {n : Nat} (own : Address n → Key) (p : Pointer.Value n × Prov) (X : Address n) : Key :=
  match p.2 with
  | some k => some k
  | none => own X

/-- Write the byte `f X`, where it is `some`, at the cell `(key X, X)`; every
other cell keeps `M`. The writes of a wide store, a range operation and a
store-map, with `key` the `keyAt` of the access pointer. -/
def patchO {n : Nat} (M : MemoryO n) (key : Address n → Key) (f : Address n → Option Byte) :
    MemoryO n :=
  fun K X => match f X with
    | some b => if K = key X then b else M K X
    | none => M K X

/-- Read `w` bytes from `A` upwards (circular), byte `k` at the cell
`(key (A + k), A + k)`: `readWide` with keyed cells. -/
def readWideO {n : Nat} (M : MemoryO n) (key : Address n → Key) (A : Address n) (w : Nat) :
    BitVec (8 * w) :=
  packLE (fun k => M (key (offset A k)) (offset A k)) w

/-- The diagonal of an object memory: the flat memory of owner cells. -/
def diag {n : Nat} (own : Address n → Key) (M : MemoryO n) : Memory n :=
  fun A => M (own A) A

mutual
/-- **The object semantics** of a pointer term (see the module header). -/
def evalO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) :
    {s : PTy} → Term n s → s.ValueO n
  | _, .var s name => match s with
      | .bool => ρ.env .bool name
      | .bv bits => ρ.env (.bv bits) name
      | .ptr => (ρ.env .ptr name, B name)
      | .memory => ρ.mem name
  | _, .bool b => b
  | _, .bv v => v
  | _, .ite c t e => if evalO B own ρ c then evalO B own ρ t else evalO B own ρ e
  | _, .eq a b => (evalO B own ρ a) == (evalO B own ρ b)
  | _, .ult a b => decide (((evalO B own ρ a)).toNat < ((evalO B own ρ b)).toNat)
  | _, .add a b => (evalO B own ρ a) + (evalO B own ρ b)
  | _, .sub a b => (evalO B own ρ a) - (evalO B own ρ b)
  | _, .mul a b => (evalO B own ρ a) * (evalO B own ρ b)
  | _, .udiv a b => BitVec.smtUDiv ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .sdiv a b => BitVec.smtSDiv ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .urem a b => BitVec.umod ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .srem a b => BitVec.srem ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .bvAnd a b => (evalO B own ρ a) &&& (evalO B own ρ b)
  | _, .bvOr a b => (evalO B own ρ a) ||| (evalO B own ρ b)
  | _, .bvXor a b => (evalO B own ρ a) ^^^ (evalO B own ρ b)
  | _, .shl a b => bvShl ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .lshr a b => (evalO B own ρ a) >>> (evalO B own ρ b)
  | _, .ashr a b => BitVec.sshiftRight' ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .sext _ v => ((evalO B own ρ v)).signExtend _
  | _, .zext _ v => ((evalO B own ρ v)).setWidth _
  | _, .ne a b => !((evalO B own ρ a) == (evalO B own ρ b))
  | _, .ule a b => decide (((evalO B own ρ a)).toNat ≤ ((evalO B own ρ b)).toNat)
  | _, .ugt a b => decide (((evalO B own ρ a)).toNat > ((evalO B own ρ b)).toNat)
  | _, .uge a b => decide (((evalO B own ρ a)).toNat ≥ ((evalO B own ρ b)).toNat)
  | _, .slt a b => decide (((evalO B own ρ a)).toInt < ((evalO B own ρ b)).toInt)
  | _, .sle a b => decide (((evalO B own ρ a)).toInt ≤ ((evalO B own ρ b)).toInt)
  | _, .sgt a b => decide (((evalO B own ρ a)).toInt > ((evalO B own ρ b)).toInt)
  | _, .sge a b => decide (((evalO B own ρ a)).toInt ≥ ((evalO B own ρ b)).toInt)
  | _, .umulNoOverflow a b => bvUMulNoOverflow ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .smulNoOverflow a b => bvSMulNoOverflow ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .smulNoUnderflow a b => bvSMulNoUnderflow ((evalO B own ρ a)) ((evalO B own ρ b))
  | _, .boolNot a => !((evalO B own ρ a))
  | _, .boolAnd a b => (evalO B own ρ a) && (evalO B own ρ b)
  | _, .boolOr a b => (evalO B own ρ a) || (evalO B own ρ b)
  | _, .boolImpl a b => !((evalO B own ρ a)) || (evalO B own ρ b)
  | _, .boolEq a b => (evalO B own ρ a) == (evalO B own ρ b)
  | _, .boolNe a b => !((evalO B own ρ a) == (evalO B own ρ b))
  | _, .extract start len v => ((evalO B own ρ v)).extractLsb' start len
  | _, .concat a b => (evalO B own ρ a) ++ (evalO B own ρ b)
  | _, .cast h v => ((evalO B own ρ v)).cast h
  | _, .addr p => (evalO B own ρ p).1.addr
  | _, .toInt p => (evalO B own ρ p).1.addr
  | _, .toBits p => (evalO B own ρ p).1.addr
  | _, .fromInt v => (fromRaw (evalO B own ρ v), none)
  | _, .fromBits v => (fromRaw (evalO B own ρ v), none)
  | _, .ptrEq p q => Pointer.ptrEq (evalO B own ρ p).1 (evalO B own ρ q).1
  | _, .unitOverlap p q => keyO own (evalO B own ρ p) == keyO own (evalO B own ρ q) &&
      Pointer.ptrEq (evalO B own ρ p).1 (evalO B own ρ q).1
  | _, .diff p q => (evalO B own ρ p).1.addr - (evalO B own ρ q).1.addr
  | _, .index b xs c k _ =>
      ((evalO B own ρ b).1.add (evalIdxO B own ρ xs + BitVec.ofInt n c + BitVec.ofInt n k),
        (evalO B own ρ b).2)
  | _, .offset xs c k => evalIdxO B own ρ xs + BitVec.ofInt n c + BitVec.ofInt n k
  | _, .constMem v => fun _ _ => evalO B own ρ v
  | _, .select m a => evalO B own ρ m (keyO own (evalO B own ρ a)) (evalO B own ρ a).1.addr
  | _, .store m a v =>
      storeO (evalO B own ρ m) (keyO own (evalO B own ρ a)) (evalO B own ρ a).1.addr
        (evalO B own ρ v)
  | _, .mset m d l v => patchO (evalO B own ρ m) (keyAt own (evalO B own ρ d))
      (fun X => if inRange (evalO B own ρ d).1.addr (evalO B own ρ l) X then
        some (evalO B own ρ v) else none)
  | _, .mcopy md ms d src l => patchO (evalO B own ρ md) (keyAt own (evalO B own ρ d))
      (fun X => if inRange (evalO B own ρ d).1.addr (evalO B own ρ l) X then
        some (evalO B own ρ ms
          (keyAt own (evalO B own ρ src)
            ((evalO B own ρ src).1.addr + (X - (evalO B own ρ d).1.addr)))
          ((evalO B own ρ src).1.addr + (X - (evalO B own ρ d).1.addr)))
        else none)
  | _, .mhavoc m h d l => patchO (evalO B own ρ m) (keyAt own (evalO B own ρ d))
      (fun X => if inRange (evalO B own ρ d).1.addr (evalO B own ρ l) X then
        some (evalO B own ρ h (keyAt own (evalO B own ρ d) X) X) else none)
  | _, .mfill m d data => patchO (evalO B own ρ m) (keyAt own (evalO B own ρ d))
      (fun X => data[distance (evalO B own ρ d).1.addr X]?)
  | _, .smap m b es => patchO (evalO B own ρ m) (keyAt own (evalO B own ρ b))
      (fun X => lookupO B own ρ (X - (evalO B own ρ b).1.addr) es)
  | _, .wselect w m a _ => readWideO (evalO B own ρ m) (keyAt own (evalO B own ρ a))
      (evalO B own ρ a).1.addr w.bytes
  | _, .wstore w m a v _ => patchO (evalO B own ρ m) (keyAt own (evalO B own ρ a))
      (fun X => if distance (evalO B own ρ a).1.addr X < w.bytes then
        some (byte (evalO B own ρ v) (distance (evalO B own ρ a).1.addr X)) else none)
/-- `Entries.lookup` in the object semantics. -/
def lookupO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) (k : Address n) :
    Entries n → Option Byte
  | .nil => none
  | .cons off v es => if k = BitVec.ofInt n off then some (evalO B own ρ v) else lookupO B own ρ k es
/-- `Indices.eval` in the object semantics. -/
def evalIdxO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) : Indices n → Address n
  | .nil => 0
  | .cons x stride xs => evalO B own ρ x * BitVec.ofInt n stride + evalIdxO B own ρ xs
end

/-! ## Layouts and owner maps -/

/-- Index `k` is the registry index of some registered base. -/
def Registered (B : Bases) (k : Nat) : Prop := ∃ name, B name = some k

/-- The registered objects are pairwise disjoint (circular footprints). -/
def LayoutDisjoint {n : Nat} (B : Bases) (R : Registry n) : Prop :=
  ∀ k k', Registered B k → Registered B k' → k ≠ k' →
    ∀ A, (R k).contains A → (R k').contains A → False

/-- `own` maps every address of a registered object to that object. (What it
does on gap addresses does not matter for the bridge.) -/
def OwnsViews {n : Nat} (B : Bases) (R : Registry n) (own : Address n → Key) : Prop :=
  ∀ k A, Registered B k → (R k).contains A → own A = some k

open Classical in
/-- The owner map of a layout: a registered object that contains the address,
or the gap. Unique when the layout is disjoint (`canonicalOwner_owns`). -/
noncomputable def canonicalOwner {n : Nat} (B : Bases) (R : Registry n) (A : Address n) : Key :=
  if h : ∃ k, Registered B k ∧ (R k).contains A then some (Classical.choose h) else none

theorem canonicalOwner_some {n : Nat} {B : Bases} {R : Registry n} {A : Address n} {k : Nat}
    (h : canonicalOwner B R A = some k) : Registered B k ∧ (R k).contains A := by
  unfold canonicalOwner at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem canonicalOwner_gap {n : Nat} {B : Bases} {R : Registry n} {A : Address n} :
    canonicalOwner B R A = none ↔ ¬ ∃ k, Registered B k ∧ (R k).contains A := by
  unfold canonicalOwner
  split <;> simp_all

/-- On a disjoint layout the canonical owner map owns every registered object. -/
theorem canonicalOwner_owns {n : Nat} {B : Bases} {R : Registry n} (hdis : LayoutDisjoint B R) :
    OwnsViews B R (canonicalOwner B R) := by
  intro k A hk hA
  have hex : ∃ k, Registered B k ∧ (R k).contains A := ⟨k, hk, hA⟩
  cases h : canonicalOwner B R A with
  | none => exact absurd hex (canonicalOwner_gap.mp h)
  | some k' =>
      obtain ⟨hk', hA'⟩ := canonicalOwner_some h
      by_cases hkk : k' = k
      · rw [hkk]
      · exact (hdis k' k hk' hk hkk A hA' hA).elim

/-! ## Agree: the reached accesses stay in their objects -/

/-- The provenance of the pointer term `a` in the flat execution `ρ`: the
`provO` of the leaf `ρ` selects (`sel`). The object semantics gives `a` this
provenance where `a` agrees (`PtrProv`, `SeaM.Object.Bridge`). -/
def provAt {n : Nat} (B : Bases) (ρ : Environment n) (a : Term n .ptr) : Prov :=
  provO B (sel a ρ)

/-- The byte access at `a` in the flat execution `ρ` lies in the object of
its provenance: if the selected leaf of `a` has provenance `k` (`provAt`),
the address is in object `k`. An access with no provenance imposes
nothing. -/
def InObject {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) (a : Term n .ptr) : Prop :=
  ∀ k, provAt B ρ a = some k → (R k).contains (a.eval ρ).addr

/-- The footprint `P` of an access at `a` in the flat execution `ρ` lies in
the object of its provenance: if the selected leaf of `a` has provenance `k`,
every address in `P` is in object `k`. `InObject` is the footprint of one
byte at `a`'s address (`inObject_iff_on`). -/
def InObjectOn {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) (a : Term n .ptr)
    (P : Address n → Prop) : Prop :=
  ∀ k, provAt B ρ a = some k → ∀ X, P X → (R k).contains X

/-- The footprint of `w` bytes from `A` upwards (circular): the addresses at
distance below `w` from `A`. The footprint of a `w`-byte wide access at `A`
(with `w` its width in bytes) and of a fill at `A` of `w` data bytes. -/
abbrev spanFp {n : Nat} (A : Address n) (w : Nat) : Address n → Prop :=
  fun X => distance A X < w

/-- The offset `k` is the offset of some entry of a store-map (the entries a
read at offset `k` would find; values are not read). -/
def EntHit {n : Nat} : Entries n → Address n → Prop
  | .nil, _ => False
  | .cons off _ es, k => k = BitVec.ofInt n off ∨ EntHit es k

/-- The footprint of a store-map at base `A` with entries `es`: the addresses
whose offset from `A` is the offset of an entry. -/
abbrev entFp {n : Nat} (es : Entries n) (A : Address n) : Address n → Prop :=
  fun X => EntHit es (X - A)

mutual
/-- **Agree** (`t` evaluates the same in the object and the flat semantics
in the flat execution `ρ`): every byte access the evaluation of `t` reaches
lies in the object of its provenance (`InObject`). Reached is guarded: an ite
reaches its condition and the branch `ρ` selects; `and` / `or` / `=>` reach
both arguments, or only one argument that already decides the value (a
false conjunct, a true disjunct, a false antecedent or a true consequent).
Every other operator reaches all its arguments. The cell compare
`unitOverlap(p, q)` compares the cells two accesses at `p` and `q` would
use, so both operands must lie in the objects of their provenances, as for
an access. A wide access, a range operation and a store-map write
(and an `mcopy` read) must lie in the object of the provenance of their
pointer on their whole footprint (`InObjectOn`): the `w` bytes of a wide
access, the circular range of a range operation (and the source range of a
copy), the data of a fill, the entry offsets of a store-map. An empty
footprint (length `0`, no entries) imposes nothing. -/
def Agree {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) :
    {s : PTy} → Term n s → Prop
  | _, .var _ _ => True
  | _, .bool _ => True
  | _, .bv _ => True
  | _, .ite c t e => Agree B R ρ c ∧ (if c.eval ρ then Agree B R ρ t else Agree B R ρ e)
  | _, .eq a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .ult a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .add a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sub a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .mul a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .udiv a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sdiv a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .urem a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .srem a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .bvAnd a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .bvOr a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .bvXor a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .shl a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .lshr a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .ashr a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sext _ v => Agree B R ρ v
  | _, .zext _ v => Agree B R ρ v
  | _, .ne a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .ule a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .ugt a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .uge a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .slt a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sle a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sgt a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .sge a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .umulNoOverflow a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .smulNoOverflow a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .smulNoUnderflow a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .boolNot a => Agree B R ρ a
  | _, .boolEq a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .boolNe a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .extract _ _ v => Agree B R ρ v
  | _, .concat a b => Agree B R ρ a ∧ Agree B R ρ b
  | _, .cast _ v => Agree B R ρ v
  | _, .boolAnd a b => (Agree B R ρ a ∧ Agree B R ρ b) ∨ (Agree B R ρ a ∧ a.eval ρ = false) ∨
      (Agree B R ρ b ∧ b.eval ρ = false)
  | _, .boolOr a b => (Agree B R ρ a ∧ Agree B R ρ b) ∨ (Agree B R ρ a ∧ a.eval ρ = true) ∨
      (Agree B R ρ b ∧ b.eval ρ = true)
  | _, .boolImpl a b => (Agree B R ρ a ∧ Agree B R ρ b) ∨ (Agree B R ρ a ∧ a.eval ρ = false) ∨
      (Agree B R ρ b ∧ b.eval ρ = true)
  | _, .addr p => Agree B R ρ p
  | _, .toInt p => Agree B R ρ p
  | _, .toBits p => Agree B R ρ p
  | _, .fromInt v => Agree B R ρ v
  | _, .fromBits v => Agree B R ρ v
  | _, .ptrEq p q => Agree B R ρ p ∧ Agree B R ρ q
  | _, .unitOverlap p q => Agree B R ρ p ∧ Agree B R ρ q ∧ InObject B R ρ p ∧ InObject B R ρ q
  | _, .diff p q => Agree B R ρ p ∧ Agree B R ρ q
  | _, .index b xs _ _ _ => Agree B R ρ b ∧ AgreeIdx B R ρ xs
  | _, .offset xs _ _ => AgreeIdx B R ρ xs
  | _, .constMem v => Agree B R ρ v
  | _, .select m a => Agree B R ρ m ∧ Agree B R ρ a ∧ InObject B R ρ a
  | _, .store m a v => Agree B R ρ m ∧ Agree B R ρ a ∧ Agree B R ρ v ∧ InObject B R ρ a
  | _, .mset m d l v => Agree B R ρ m ∧ Agree B R ρ d ∧ Agree B R ρ l ∧ Agree B R ρ v ∧
      InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ))
  | _, .mcopy md ms d src l => Agree B R ρ md ∧ Agree B R ρ ms ∧ Agree B R ρ d ∧
      Agree B R ρ src ∧ Agree B R ρ l ∧
      InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ)) ∧
      InObjectOn B R ρ src (inRange (src.eval ρ).addr (l.eval ρ))
  | _, .mhavoc m h d l => Agree B R ρ m ∧ Agree B R ρ h ∧ Agree B R ρ d ∧ Agree B R ρ l ∧
      InObjectOn B R ρ d (inRange (d.eval ρ).addr (l.eval ρ))
  | _, .mfill m d data => Agree B R ρ m ∧ Agree B R ρ d ∧
      InObjectOn B R ρ d (spanFp (d.eval ρ).addr data.length)
  | _, .smap m b es => Agree B R ρ m ∧ Agree B R ρ b ∧ AgreeEnt B R ρ es ∧
      InObjectOn B R ρ b (entFp es (b.eval ρ).addr)
  | _, .wselect w m a _ => Agree B R ρ m ∧ Agree B R ρ a ∧
      InObjectOn B R ρ a (spanFp (a.eval ρ).addr w.bytes)
  | _, .wstore w m a v _ => Agree B R ρ m ∧ Agree B R ρ a ∧ Agree B R ρ v ∧
      InObjectOn B R ρ a (spanFp (a.eval ρ).addr w.bytes)
/-- `Agree` for every value of a store-map's entries. -/
def AgreeEnt {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) : Entries n → Prop
  | .nil => True
  | .cons _ v es => Agree B R ρ v ∧ AgreeEnt B R ρ es
/-- `Agree` for every index of a node. -/
def AgreeIdx {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n) : Indices n → Prop
  | .nil => True
  | .cons x _ xs => Agree B R ρ x ∧ AgreeIdx B R ρ xs
end

end SeaM.Pointer.Object
