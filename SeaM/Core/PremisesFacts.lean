-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Premises

/-! # Program premises: bridges and derived facts

Proofs about the definitions in `SeaM.Core.Premises`. A human auditor reads the
statements of the definitions; the statements below are checked by the kernel.

* `ASep_of_AInb`, `ANull_of_AInb`, `ANoWrap_of_AInb`: which of the C++
  header's claim "A-INB implies all three" hold, and under which side
  conditions. For A-NOWRAP the exact condition is `0 ≤ off < 2^n`
  (`noWrap_iff_of_rangeCond`). F2 in `SeaMTest.Core.Premises` is a
  counterexample when it is dropped. `ANoWrap_of_AInb_small` is the form the
  A-INB discharge job tests: objects of fewer than `2^(n-1)` units and the
  header's signed reading of the offset.
* `ASep.separate`: two covered spans through different provenances, one of
  them covered by a write, are `Separate`, the form `read_write_separate`
  consumes.
* `AOwn.apart`, `AOwn.separate`, `AOwn.addr_ne`: A-OWN with A-INB for one of
  two accesses through different provenances separates them, reads included.
* `AOwn_of_AInb`: A-INB for every access with `UsedDisjoint` implies A-OWN.
* `separate_of_rangeCond_via_ASep`: the old A-INB plus `RegistryDisjoint`
  shape of `separate_of_rangeCond` is a special case, through a two-access
  set. -/
namespace SeaM.Premises

theorem _root_.SeaM.RegistryDisjoint.symm {n : Nat} {A B : Obj n}
    (h : RegistryDisjoint A B) : RegistryDisjoint B A :=
  ⟨h.2.1, h.1, fun x hb ha => h.2.2 x ha hb⟩

/-- An access lies in its own cells. -/
theorem Covered.self {n : Nat} {S : AccessSet n} {a : Access n} (h : S a) :
    Covered S a.prov (some a.kind) a.addr a.width :=
  ⟨a, h, rfl, Or.inr rfl, fun _ hy => hy⟩

/-- Covering with a known kind also covers with any kind. -/
theorem Covered.any {n : Nat} {S : AccessSet n} {p : Nat} {k : Option AccessKind}
    {x : Address n} {w : Nat} (h : Covered S p k x w) : Covered S p none x w := by
  obtain ⟨a, ha, hp, _, hc⟩ := h
  exact ⟨a, ha, hp, Or.inl rfl, hc⟩

/-- A sub-span of a covered span is covered. -/
theorem Covered.sub {n : Nat} {S : AccessSet n} {p : Nat} {k : Option AccessKind}
    {x x' : Address n} {w w' : Nat} (h : Covered S p k x w)
    (hsub : ∀ y, Span x' w' y → Span x w y) : Covered S p k x' w' := by
  obtain ⟨a, ha, hp, hk, hc⟩ := h
  exact ⟨a, ha, hp, hk, fun y hy => hc y (hsub y hy)⟩

/-- A-SEP gives footprint separation of two covered spans with different
provenances when the first is covered by a write. -/
theorem ASep.separate {n : Nat} {S : AccessSet n} (hsep : ASep S) {p q : Nat}
    {k : Option AccessKind} {x y : Address n} {w r : Nat}
    (hx : Covered S p (some .write) x w) (hy : Covered S q k y r) (hpq : p ≠ q) :
    Separate x w y r := by
  obtain ⟨a, ha, hap, hak, hac⟩ := hx
  obtain ⟨b, hb, hbq, _, hbc⟩ := hy
  have hwrite : a.kind = .write := by
    rcases hak with h | h
    · cases h
    · exact (Option.some.inj h).symm
  apply separate_of_footprints x y w r a.cell b.cell hac hbc
  exact hsep a b ha hb (by rw [hap, hbq]; exact hpq) (Or.inl hwrite)

/-- `ASep.separate` for two accesses of `S`; either one may be the write. -/
theorem ASep.separate_access {n : Nat} {S : AccessSet n} (hsep : ASep S)
    {a b : Access n} (ha : S a) (hb : S b) (hpq : a.prov ≠ b.prov)
    (hw : a.kind = .write ∨ b.kind = .write) :
    Separate a.addr a.width b.addr b.width :=
  separate_of_footprints a.addr b.addr a.width b.width a.cell b.cell
    (fun _ h => h) (fun _ h => h) (hsep a b ha hb hpq hw)

/-- An in-bounds access of an object that fits lies in that object's cells.
Width `0` touches no cell. -/
theorem cell_contained_of_rangeCond {n : Nat} (o : Obj n) (a : Access n)
    (hf : o.fits) (h : rangeCond o.base a.addr o.size a.width) :
    ∀ x, a.cell x → o.contains x := by
  intro x hx
  have hw : 0 < a.width := by
    obtain ⟨k, hk, _⟩ := hx
    omega
  apply o.span_contained a.addr a.width _ x hx
  exact (rangeCond_iff_inBounds o a.addr a.width hw
    (by unfold Obj.fits at hf; omega)).mp h

/-- A-INB implies A-SEP when the provenances used by `S` name disjoint placed
objects. The disjointness is required only on used provenances, so it is
satisfiable with overlapping unused registry entries. -/
theorem ASep_of_AInb {n : Nat} {R : Registry n} {S : AccessSet n}
    (hinb : AInb R S) (hreg : UsedDisjoint R S) : ASep S := by
  intro a b ha hb hpq _ x hxa hxb
  have hd := hreg a b ha hb hpq
  exact hd.footprints x
    (cell_contained_of_rangeCond _ a hd.1 (hinb a ha) x hxa)
    (cell_contained_of_rangeCond _ b hd.2.1 (hinb b hb) x hxb)

/-- An in-bounds access lies in the cells of its object, with no side
condition on the object. If the size exceeds `2^n`, the object contains every
address. Width `0` touches no cell. -/
theorem cell_contains_of_rangeCond {n : Nat} (o : Obj n) (a : Access n)
    (h : rangeCond o.base a.addr o.size a.width) :
    ∀ x, a.cell x → o.contains x := by
  intro x hx
  by_cases hs : o.size ≤ 2 ^ n
  · have hw : 0 < a.width := by
      obtain ⟨k, hk, _⟩ := hx
      omega
    exact o.span_contained a.addr a.width
      ((rangeCond_iff_inBounds o a.addr a.width hw hs).mp h) x hx
  · unfold Obj.contains distance
    have := (x - o.base).isLt
    omega

/-- A-OWN with A-INB for one access separates it from any access through
another provenance: they share no cell. A-INB is needed only for `a`: its
cells lie in its object, and A-OWN for `b` keeps `b` out of that object. The
two accesses may be reads. This is the argument of the C++ ownership drop
(sea-mlir cfe9cc3, `include/sea/Expr/Ackermann.hh:859-878`: "A-INB +
A-OWN"; `docs/design/Ackermann.md:221-225`). -/
theorem AOwn.apart {n : Nat} {R : Registry n} {S : AccessSet n} (hown : AOwn R S)
    {a b : Access n} (ha : S a) (hb : S b) (hpq : a.prov ≠ b.prov)
    (hinb : rangeCond (R a.prov).base a.addr (R a.prov).size a.width) :
    ∀ x, a.cell x → b.cell x → False := fun x hxa hxb =>
  hown b a hb ha (Ne.symm hpq) x hxb (cell_contains_of_rangeCond _ a hinb x hxa)

/-- `AOwn.apart` in the span form that `read_write_separate` consumes. -/
theorem AOwn.separate {n : Nat} {R : Registry n} {S : AccessSet n} (hown : AOwn R S)
    {a b : Access n} (ha : S a) (hb : S b) (hpq : a.prov ≠ b.prov)
    (hinb : rangeCond (R a.prov).base a.addr (R a.prov).size a.width) :
    Separate a.addr a.width b.addr b.width :=
  separate_of_footprints a.addr b.addr a.width b.width a.cell b.cell
    (fun _ h => h) (fun _ h => h) (hown.apart ha hb hpq hinb)

/-- `AOwn.apart` for start addresses: two accesses of positive width through
different provenances, one of them in bounds, start at different addresses. -/
theorem AOwn.addr_ne {n : Nat} {R : Registry n} {S : AccessSet n} (hown : AOwn R S)
    {a b : Access n} (ha : S a) (hb : S b) (hpq : a.prov ≠ b.prov)
    (hinb : rangeCond (R a.prov).base a.addr (R a.prov).size a.width)
    (hwa : 0 < a.width) (hwb : 0 < b.width) : a.addr ≠ b.addr := by
  intro he
  apply hown.apart ha hb hpq hinb a.addr
  · exact ⟨0, hwa, by simp [offset]⟩
  · exact ⟨0, hwb, by simp [offset, he]⟩

/-- A-INB for every access together with `UsedDisjoint` implies A-OWN. So the
premises that give A-SEP through `ASep_of_AInb` also give A-OWN, and A-OWN is
the weaker assumption. -/
theorem AOwn_of_AInb {n : Nat} {R : Registry n} {S : AccessSet n}
    (hinb : AInb R S) (hreg : UsedDisjoint R S) : AOwn R S := by
  intro a b ha hb hpq x hxa hxb
  exact (hreg a b ha hb hpq).footprints x
    (cell_contains_of_rangeCond _ a (hinb a ha) x hxa) hxb

/-- A-INB implies A-NULL with no side condition: `rangeCond` requires
`width ≤ size`. -/
theorem ANull_of_AInb {n : Nat} {R : Registry n} {S : AccessSet n}
    (hinb : AInb R S) : ANull R S := by
  intro a ha hs
  have h := (hinb a ha).1
  omega

/-- If `M * q` lies strictly between `-M` and `M` for a positive `M`, then `q = 0`. -/
private theorem quotient_eq_zero {M q : Int} (hM : 0 < M) (hlo : -M < M * q)
    (hhi : M * q < M) : q = 0 := by
  rcases Int.lt_trichotomy q 0 with hq | hq | hq
  · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (by omega : 0 ≤ M)
    simp at this
    omega
  · exact hq
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (by omega : 0 ≤ M)
    simp at this
    omega

/-- For an in-bounds, decomposed access of positive width in a fitting object,
integer no-wrap holds exactly when the integer offset is in `[0, 2^n)`. It
fails for a negative offset whose residue lands in bounds (F2: an object larger
than `2^(n-1)` reached by a negative offset). -/
theorem noWrap_iff_of_rangeCond {n : Nat} (R : Registry n) (a : Access n)
    (hdec : Decomposed R a) (hf : (R a.prov).fits) (hw : 0 < a.width)
    (h : rangeCond (R a.prov).base a.addr (R a.prov).size a.width) :
    NoWrap R a ↔ 0 ≤ a.off ∧ a.off < 2 ^ n := by
  unfold Decomposed at hdec
  unfold rangeCond at h
  unfold NoWrap
  unfold Obj.fits at hf
  obtain ⟨hle, hd⟩ := h
  generalize hb : R a.prov = o at *
  have hsub : a.addr - o.base = BitVec.ofInt n a.off := by
    rw [hdec, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, BitVec.toNat_ofInt, BitVec.toNat_ofNat] at hd
  have hcast2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
  rw [hcast2] at hd
  have hlt : o.size - a.width < 2 ^ n := by omega
  rw [Nat.mod_eq_of_lt hlt] at hd
  have hpos : (0 : Int) < 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  have hem := Int.emod_add_mul_ediv a.off (2 ^ n)
  have hnn := Int.emod_nonneg a.off (Int.ne_of_gt hpos)
  have hlt' := Int.emod_lt_of_pos a.off hpos
  have hd' : a.off % 2 ^ n ≤ ((o.size - a.width : Nat) : Int) := by
    have := Int.toNat_of_nonneg hnn
    omega
  have hcast : ((o.size - a.width : Nat) : Int) = (o.size : Int) - a.width := by
    omega
  have hbase : ((o.base.toNat : Nat) : Int) + o.size ≤ 2 ^ n := by exact_mod_cast hf
  generalize a.off / 2 ^ n = q at hem
  generalize (2 : Int) ^ n = M at *
  constructor
  · rintro ⟨h0, h1⟩
    have hq : q = 0 := quotient_eq_zero hpos (by omega) (by omega)
    subst hq
    omega
  · rintro ⟨h0, h1⟩
    have hq : q = 0 := quotient_eq_zero hpos (by omega) (by omega)
    subst hq
    omega

/-- A-INB implies A-NOWRAP when every access is decomposed, every used object
fits, and every integer offset of positive width is in `[0, 2^n)`. By
`noWrap_iff_of_rangeCond`, the offset condition cannot be dropped. -/
theorem ANoWrap_of_AInb {n : Nat} {R : Registry n} {S : AccessSet n}
    (hinb : AInb R S) (hdec : DecomposedSet R S)
    (hfit : ∀ a, S a → (R a.prov).fits)
    (hoff : ∀ a, S a → 0 < a.width → 0 ≤ a.off ∧ a.off < 2 ^ n) :
    ANoWrap R S := fun a ha hw =>
  (noWrap_iff_of_rangeCond R a (hdec a ha) (hfit a ha) hw (hinb a ha)).mpr (hoff a ha hw)

/-- The size test of the A-INB discharge job: A-INB implies A-NOWRAP when every
used object fits and has fewer than `2^(n-1)` units, and each integer offset is
the header's reading of the access, the `n`-bit offset `addr - base` read as
signed.

C++ (sea-mlir cfe9cc3): after an unsat `--check-inb` job, `runJob` lists
`a-nowrap` as discharged only when the largest placed segment has fewer than
`2^(w-1)` units (`tools/sea-vc/CheckInbJob.h:578-588`, `:742-743`,
`:1085-1128`), `w` the narrowest pointer width of the program (`:526-537`).
A narrower width only makes the test stricter.

Each hypothesis is needed. `SeaM.PremisesExamples.f2_AInb` and
`f2_not_ANoWrap` refute the theorem without the size test: that object has
more than `2^(n-1)` units, and its offset is the header's reading.
`SeaM.PremisesExamples.hdr_AInb` and `hdr_not_ANoWrap` refute it without the
header reading: a small object, and an integer offset `2^n` whose residue `0`
is in bounds. The size test does not make the integer offset of a view equal
to the header's reading; the C++ stride consumers argue with the integer
offset (see `SeaM.Premises.ANoWrap`). Inside R-STRIDE's K window, A-INB of the read gives that integer
offset in [0, size), so the header's reading and the integer one agree there. Decomposition follows from the header
reading. -/
theorem ANoWrap_of_AInb_small {n : Nat} {R : Registry n} {S : AccessSet n}
    (hinb : AInb R S) (hfit : ∀ a, S a → (R a.prov).fits)
    (hsmall : ∀ a, S a → (R a.prov).size < 2 ^ (n - 1))
    (hhdr : ∀ a, S a → 0 < a.width → a.off = (a.addr - (R a.prov).base).toInt) :
    ANoWrap R S := by
  intro a ha hw
  have hdec : Decomposed R a := by
    unfold Decomposed
    rw [hhdr a ha hw, BitVec.ofInt_toInt, BitVec.add_comm, BitVec.sub_add_cancel]
  apply (noWrap_iff_of_rangeCond R a hdec (hfit a ha) hw (hinb a ha)).mpr
  have hs := hsmall a ha
  obtain ⟨hle, hd⟩ := hinb a ha
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hd
  have hlt : 2 * (a.addr - (R a.prov).base).toNat < 2 ^ n := by
    rcases n with _ | n
    · simp at hs; omega
    · simp only [Nat.add_sub_cancel] at hs; rw [Nat.pow_succ]; omega
  rw [hhdr a ha hw, BitVec.toInt_eq_toNat_of_lt hlt]
  have h2 : (a.addr - (R a.prov).base).toNat < 2 ^ n := by omega
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast h2⟩

/-- The usable form of A-NOWRAP for one decomposed access of positive width:
its start address, and each of its bytes, are the integer `base + off (+ j)`
with no reduction modulo `2^n`. -/
theorem NoWrap.toNat_offset {n : Nat} {R : Registry n} {a : Access n}
    (hdec : Decomposed R a) (hnw : NoWrap R a) {j : Nat} (hj : j < a.width) :
    ((offset a.addr j).toNat : Int) = ((R a.prov).base.toNat : Int) + a.off + j := by
  unfold Decomposed at hdec
  unfold NoWrap at hnw
  generalize R a.prov = o at *
  have hpos : (0 : Int) < 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  have hcast2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
  have hstart : (a.addr.toNat : Int) = (o.base.toNat : Int) + a.off := by
    rw [hdec, BitVec.toNat_add, BitVec.toNat_ofInt, Int.natCast_emod, hcast2,
      Int.natCast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos)),
      Int.add_emod_emod]
    exact Int.emod_eq_of_lt hnw.1 (by omega)
  have hj' : a.addr.toNat + j < 2 ^ n := by
    have : ((a.addr.toNat + j : Nat) : Int) < 2 ^ n := by push_cast; omega
    exact_mod_cast this
  have hjn : j < 2 ^ n := by omega
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn,
    Nat.mod_eq_of_lt hj']
  push_cast
  omega

/-- `NoWrap.toNat_offset` at byte `0`: the start address. -/
theorem NoWrap.toNat_addr {n : Nat} {R : Registry n} {a : Access n}
    (hdec : Decomposed R a) (hnw : NoWrap R a) (hw : 0 < a.width) :
    (a.addr.toNat : Int) = ((R a.prov).base.toNat : Int) + a.off := by
  have := NoWrap.toNat_offset hdec hnw hw
  simpa using this

/-- A-NOWRAP together with `DecomposedSet` gives, for every access of positive
width, its start address as the integer `base + off`. -/
theorem ANoWrap.toNat_addr {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnw : ANoWrap R S) (hdec : DecomposedSet R S) {a : Access n} (ha : S a)
    (hw : 0 < a.width) :
    (a.addr.toNat : Int) = ((R a.prov).base.toNat : Int) + a.off :=
  NoWrap.toNat_addr (hdec a ha) (hnw a ha hw) hw

/-- A-NOWRAP together with `DecomposedSet` gives, for every byte `j` of every
access, the byte address as the integer `base + off + j`. -/
theorem ANoWrap.toNat_offset {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnw : ANoWrap R S) (hdec : DecomposedSet R S) {a : Access n} (ha : S a)
    {j : Nat} (hj : j < a.width) :
    ((offset a.addr j).toNat : Int) = ((R a.prov).base.toNat : Int) + a.off + j :=
  NoWrap.toNat_offset (hdec a ha) (hnw a ha (by omega)) hj

/-- The two accesses of the old `separate_of_rangeCond`: a write of `w` bytes at
`a` through provenance 0 (object `A`) and a read of `r` bytes at `b` through
provenance 1 (object `B`). -/
def pairRegistry {n : Nat} (A B : Obj n) : Registry n :=
  fun k => if k = 0 then A else B

def pairWrite {n : Nat} (a : Address n) (w : Nat) : Access n :=
  ⟨0, a, w, .write, 0⟩

def pairRead {n : Nat} (b : Address n) (r : Nat) : Access n :=
  ⟨1, b, r, .read, 0⟩

def pairSet {n : Nat} (a b : Address n) (w r : Nat) : AccessSet n :=
  fun x => x = pairWrite a w ∨ x = pairRead b r

/-- The old premise shape is a special case: the hypotheses of
`separate_of_rangeCond` give A-INB and `UsedDisjoint` for the two-access set,
hence A-SEP, and `ASep.separate` gives the same conclusion. -/
theorem separate_of_rangeCond_via_ASep {n : Nat} (A B : Obj n) (a b : Address n)
    (w r : Width n) (hreg : RegistryDisjoint A B)
    (ha : rangeCond A.base a A.size w.bytes)
    (hb : rangeCond B.base b B.size r.bytes) : Separate a w.bytes b r.bytes := by
  let R := pairRegistry A B
  let S := pairSet a b w.bytes r.bytes
  have hinb : AInb R S := by
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have hdis : UsedDisjoint R S := by
    rintro x y (rfl | rfl) (rfl | rfl) hne
    · exact absurd rfl hne
    · exact hreg
    · exact hreg.symm
    · exact absurd rfl hne
  have hsep := ASep_of_AInb hinb hdis
  exact hsep.separate (Covered.self (S := S) (Or.inl rfl))
    (Covered.self (S := S) (Or.inr rfl)) Nat.zero_ne_one

end SeaM.Premises
