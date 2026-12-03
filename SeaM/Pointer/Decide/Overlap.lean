-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Equality
import SeaM.Pointer.Index.StrideNoWrap
import SeaM.MemOps.Basic

/-! # Overlap decisions in the access context

sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh`: `overlap()` (`:4200-4253`,
labels `ptr.overlap.decided`, `ptr.overlap.ite-push`,
`ptr.overlap.cancel-num`, `ptr.overlap.order`), `decidePairUncached`
(`:3501-3567`, `cmp.diff-base`, `cmp.size0-vacuous`), `armDisjoint`
(`:3617-3654`, `arm.skip`), `decideInPair` (`:5775-5834`) and `mem.in-push`
(`:6004-6031`), `rowEqWidth` (`:2670-2694`, `wide.row-congruent`,
`wide.row-aligned`), `cancelNumerals` / `numeralPart` / `withNumeral`
(`:4285-4393`, `ptr.eq.cancel-num`), `ptrindex.absorb-k` (`:944-958`).

Results:
1. Translation invariance (`overlaps_translate`, `circularOverlap_translate`):
   cancelling a common numeral from both addresses of an overlap question is
   exact for every pair of widths, for the footprint relation and for the
   circular form the C++ erasure emits (`ExprOpPtr.hh:678-696`). Unit widths
   are not needed.
2. The access context is a property of the question, not of its two terms:
   `AliasCtx` says the two addresses are, up to one common translation, single
   bytes of two accesses of the execution with given provenances, one of them
   a write. Cancellation keeps it (`AliasCtx.translate`), so a later
   `cmp.diff-base` (A-SEP) or `cmp.size0-vacuous` (A-NULL) decision of the
   cancelled question is a decision about the accesses. This needs the
   cancellation to keep the provenance (view base) of every leaf, which
   `numeralPart` does (`:4203-4209`).
3. Program compares (`ptr.eq.cancel-num`, `ptr.eq.order`) are exact with no
   premise.
4. `ptrindex.absorb-k` is exact on addresses (`index_absorb_address`), but it
   keeps the integer offset only when the folded numeral read signed equals
   the integer sum of what was folded (`index_absorb_integer`). The C++
   folds numerals added to an unflagged node modulo `2^n` first
   (`op::ptr::addressPlus`, `ExprOpPtr.hh:426-430`), so a K that R-STRIDE
   reads can differ by `2^n` from the program's integer offset. The negative
   control is in `SeaMTest.Pointer.Decide.Overlap`. -/
namespace SeaM.Pointer
open SeaM.Premises

/-! ## Translation invariance -/

theorem sub_translate {n : Nat} (a b t : Address n) : (a + t) - (b + t) = a - b := by
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem sub_swap {n : Nat} (a b : Address n) : b - a = -(a - b) := by
  rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

theorem span_translate {n : Nat} (a x t : Address n) (w : Nat) :
    Span (a + t) w (x + t) ↔ Span a w x := by
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    unfold offset at *
    exact (BitVec.add_left_inj t).mp (by rw [h]; ac_rfl)
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    unfold offset at *
    rw [h]; ac_rfl

/-- Footprint intersection of two spans of addresses. -/
def Overlaps {n : Nat} (x : Address n) (w : Nat) (y : Address n) (r : Nat) : Prop :=
  ∃ z, Span x w z ∧ Span y r z

/-- **Cancellation of a common numeral is exact for all widths.** -/
theorem overlaps_translate {n : Nat} (x y t : Address n) (w r : Nat) :
    Overlaps (x + t) w (y + t) r ↔ Overlaps x w y r := by
  constructor
  · rintro ⟨z, hx, hy⟩
    have hz : z = (z - t) + t := by rw [BitVec.sub_add_cancel]
    rw [hz] at hx hy
    exact ⟨z - t, (span_translate _ _ _ _).mp hx, (span_translate _ _ _ _).mp hy⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨z + t, (span_translate _ _ _ _).mpr hx, (span_translate _ _ _ _).mpr hy⟩

/-- The circular test the C++ erasure emits for a non-unit `IS_OVERLAP(p, w, q, r)`
(`ExprOpPtr.hh:678-696`; widths below `2^n`): `q - p <u w ∨ p - q <u r`. -/
def circularOverlap {n : Nat} (p : Address n) (w : Nat) (q : Address n) (r : Nat) : Prop :=
  (q - p).toNat < w ∨ (p - q).toNat < r

theorem circularOverlap_translate {n : Nat} (p q t : Address n) (w r : Nat) :
    circularOverlap (p + t) w (q + t) r ↔ circularOverlap p w q r := by
  simp only [circularOverlap, sub_translate]

/-- Overlap is symmetric when the widths are swapped with the addresses
(`ptr.overlap.order` swaps only unit widths, where this is `unit_alias_symmetric`). -/
theorem overlaps_symm {n : Nat} (x y : Address n) (w r : Nat) :
    Overlaps x w y r ↔ Overlaps y r x w :=
  ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩

/-! ## Term level: cancellation and order -/

/-- `ptr.overlap.cancel-num` at the unit width the C++ emits: the semantic side
condition is the address equation `cancelNumerals` establishes (`pc - qc = p - q`). -/
theorem Term.unitOverlap_cancel_num {n : Nat} (p q p' q' : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ∃ t : Address n,
        (p.eval ρ).addr = (p'.eval ρ).addr + t ∧ (q.eval ρ).addr = (q'.eval ρ).addr + t)
      (.unitOverlap p q) (.unitOverlap p' q') := by
  intro ρ ⟨t, hp, hq⟩
  apply Bool.eq_iff_iff.mpr
  simp only [observe, Term.eval, Pointer.ptrEq, beq_iff_eq, hp, hq]
  exact ⟨(BitVec.add_left_inj t).mp, fun h => by rw [h]⟩

/-- `ptr.eq.cancel-num`: a program compare, exact, no premise. -/
theorem Term.ptrEq_cancel_num {n : Nat} (p q p' q' : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ∃ t : Address n,
        (p.eval ρ).addr = (p'.eval ρ).addr + t ∧ (q.eval ρ).addr = (q'.eval ρ).addr + t)
      (.ptrEq p q) (.ptrEq p' q') :=
  Term.unitOverlap_cancel_num p q p' q'

/-- The numeral part of a node (`numeralPart`, `withNumeral`): two nodes over one
base and one index list differ by the difference of their `c + K`, modulo
`2^n`, whatever their flags. This covers the flagged case (`r = K`), the
unflagged case (`r = c + K` read signed; reading signed is a representative of
the same residue) and `withNumeral` (`K + r`, or `c + r`). -/
theorem Term.index_numeral_split {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k c' k' : Int) (f f' : IndexFlag) (ρ : Environment n) :
    ((Term.index b xs c k f).eval ρ).addr =
      ((Term.index b xs c' k' f').eval ρ).addr + BitVec.ofInt n ((c + k) - (c' + k')) := by
  simp only [Term.eval, Value.addr_add]
  have : BitVec.ofInt n c + BitVec.ofInt n k =
      (BitVec.ofInt n c' + BitVec.ofInt n k') + BitVec.ofInt n ((c + k) - (c' + k')) := by
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  calc (b.eval ρ).addr + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k)
      = (b.eval ρ).addr + (xs.eval ρ + (BitVec.ofInt n c + BitVec.ofInt n k)) := by ac_rfl
    _ = _ := by rw [this]; ac_rfl

/-- The numeral part of a constant-only node whose base has its own numeral part
(`numeralPart` with no index: `r = r_base + c + K`). -/
theorem Term.index_nil_numeral {n : Nat} (b : Term n .ptr) (c k : Int) (f : IndexFlag)
    (ρ : Environment n) :
    ((Term.index b .nil c k f).eval ρ).addr = (b.eval ρ).addr + BitVec.ofInt n (c + k) := by
  simp [Term.eval, Value.addr_add, Indices.eval, BitVec.ofInt_add]

/-! ## The access context -/

/-- The access context of a unit alias question `IS_OVERLAP(x, 1, y, 1)`: up to
one common translation, `x` and `y` are bytes of two accesses of `S` with
provenances `px` and `py`, at least one of them a write. A ROW step's store and
read bytes give it with translation `0` (`AliasCtx.of_bytes`); numeral
cancellation keeps it (`AliasCtx.translate`). -/
def AliasCtx {n : Nat} (S : AccessSet n) (px py : Nat) (x y : Address n) : Prop :=
  ∃ (ax ay : Address n) (kx ky : Option AccessKind),
    Covered S px kx ax 1 ∧ Covered S py ky ay 1 ∧
    (kx = some .write ∨ ky = some .write) ∧ x - y = ax - ay

theorem AliasCtx.of_bytes {n : Nat} {S : AccessSet n} {px py : Nat} {x y : Address n}
    {kx ky : Option AccessKind} (hx : Covered S px kx x 1) (hy : Covered S py ky y 1)
    (hw : kx = some .write ∨ ky = some .write) : AliasCtx S px py x y :=
  ⟨x, y, kx, ky, hx, hy, hw, rfl⟩

/-- Numeral cancellation keeps the access context: what changes is the pair of
terms, not the accesses they stand for. -/
theorem AliasCtx.translate {n : Nat} {S : AccessSet n} {px py : Nat} {x y : Address n}
    (h : AliasCtx S px py x y) (t : Address n) : AliasCtx S px py (x + t) (y + t) := by
  obtain ⟨ax, ay, kx, ky, hx, hy, hw, hd⟩ := h
  exact ⟨ax, ay, kx, ky, hx, hy, hw, by rw [sub_translate, hd]⟩

theorem AliasCtx.untranslate {n : Nat} {S : AccessSet n} {px py : Nat} {x y : Address n}
    (t : Address n) (h : AliasCtx S px py (x + t) (y + t)) : AliasCtx S px py x y := by
  obtain ⟨ax, ay, kx, ky, hx, hy, hw, hd⟩ := h
  exact ⟨ax, ay, kx, ky, hx, hy, hw, by rw [← sub_translate x y t, hd]⟩

theorem AliasCtx.symm {n : Nat} {S : AccessSet n} {px py : Nat} {x y : Address n}
    (h : AliasCtx S px py x y) : AliasCtx S py px y x := by
  obtain ⟨ax, ay, kx, ky, hx, hy, hw, hd⟩ := h
  refine ⟨ay, ax, ky, kx, hy, hx, hw.symm, ?_⟩
  rw [sub_swap, hd, ← sub_swap]

/-- `cmp.diff-base` and `arm.skip` across bases: under A-SEP two accesses with
different provenances, one a write, touch different cells, so the question is
false. -/
theorem AliasCtx.ne_of_ASep {n : Nat} {S : AccessSet n} {px py : Nat} {x y : Address n}
    (h : AliasCtx S px py x y) (hsep : ASep S) (hne : px ≠ py) : x ≠ y := by
  obtain ⟨ax, ay, kx, ky, hx, hy, hw, hd⟩ := h
  intro hxy
  have hab : ax = ay := by
    rw [hxy, BitVec.sub_self] at hd
    have := (BitVec.sub_eq_iff_eq_add.mp hd.symm)
    simpa using this
  have hcell : Span ax 1 ax := (span_one_iff ax ax).mpr rfl
  rcases hw with rfl | rfl
  · have hs := hsep.separate hx hy hne
    exact hs 0 (by decide) (by simp [offset, distance, hab])
  · have hs := hsep.separate hy hx (Ne.symm hne)
    exact hs 0 (by decide) (by simp [offset, distance, hab])

/-- `cmp.size0-vacuous`: under A-NULL no byte is accessed through an object of
size `0`, so the context is impossible and any answer is sound. The other side
needs no view (`decidePairUncached`, `:3546-3552`). -/
theorem AliasCtx.false_of_ANull_left {n : Nat} {R : Registry n} {S : AccessSet n}
    {px py : Nat} {x y : Address n} (h : AliasCtx S px py x y) (hnull : ANull R S)
    (h0 : (R px).size = 0) : False := by
  obtain ⟨ax, _, _, _, ⟨a, ha, hap, _, hc⟩, _, _, _⟩ := h
  have hw := hnull a ha (hap ▸ h0)
  obtain ⟨k, hk, _⟩ := hc ax ((span_one_iff ax ax).mpr rfl)
  omega

theorem AliasCtx.false_of_ANull_right {n : Nat} {R : Registry n} {S : AccessSet n}
    {px py : Nat} {x y : Address n} (h : AliasCtx S px py x y) (hnull : ANull R S)
    (h0 : (R py).size = 0) : False :=
  h.symm.false_of_ANull_left hnull h0

/-- **`cmp.diff-base` / `arm.skip` on an overlap question** (`ptr.overlap.decided`),
also after `ptr.overlap.cancel-num`. The access set and registry may depend on
the execution. -/
theorem Term.unitOverlap_diff_base {n : Nat} (S : Environment n → AccessSet n)
    (px py : Nat) (hne : px ≠ py) (p q : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧ AliasCtx (S ρ) px py (p.eval ρ).addr (q.eval ρ).addr)
      (.unitOverlap p q) (.bool false) := by
  intro ρ ⟨hsep, hc⟩
  have := hc.ne_of_ASep hsep hne
  simp [observe, Term.eval, Pointer.ptrEq, this]

/-- **`cmp.size0-vacuous` on an overlap question**: vacuous, either answer. -/
theorem Term.unitOverlap_size0 {n : Nat} (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (px py : Nat) (p q : Term n .ptr) (b : Bool) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ ((R ρ px).size = 0 ∨ (R ρ py).size = 0) ∧
        AliasCtx (S ρ) px py (p.eval ρ).addr (q.eval ρ).addr)
      (.unitOverlap p q) (.bool b) := by
  intro ρ ⟨hnull, h0, hc⟩
  rcases h0 with h0 | h0
  · exact (hc.false_of_ANull_left hnull h0).elim
  · exact (hc.false_of_ANull_right hnull h0).elim

/-- **`ptr.overlap.cancel-num` followed by a premise decision.** The cancelled
question keeps the context, so the decision is sound for the original. -/
theorem Term.unitOverlap_cancel_then_diff_base {n : Nat} (S : Environment n → AccessSet n)
    (px py : Nat) (hne : px ≠ py) (p q p' q' : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧
        AliasCtx (S ρ) px py (p.eval ρ).addr (q.eval ρ).addr ∧
        ∃ t : Address n, (p.eval ρ).addr = (p'.eval ρ).addr + t ∧
          (q.eval ρ).addr = (q'.eval ρ).addr + t)
      (.unitOverlap p q) (.bool false) := by
  intro ρ ⟨hsep, hc, t, hp, hq⟩
  have h1 := Term.unitOverlap_cancel_num p q p' q' ρ ⟨t, hp, hq⟩
  rw [hp, hq] at hc
  have h2 := Term.unitOverlap_diff_base S px py hne p' q' ρ ⟨hsep, hc.untranslate t⟩
  exact h1.trans h2

/-! ## ITE push -/

/-- `ptr.overlap.ite-push` (and `cmp.ite-push`): exact. Each leaf is then decided
in the context of its own provenance (`Term.ObsEquiv.ite_cases`). -/
theorem Term.unitOverlap_ite_left {n : Nat} (c : Term n .bool) (x y z : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap (.ite c x y) z)
      (.ite c (.unitOverlap x z) (.unitOverlap y z)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

theorem Term.unitOverlap_ite_right {n : Nat} (c : Term n .bool) (x y z : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap z (.ite c x y))
      (.ite c (.unitOverlap z x) (.unitOverlap z y)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

/-- Two ites on the same condition pair branch by branch (ITE-EQ-1). -/
theorem Term.unitOverlap_ite_same {n : Nat} (c : Term n .bool) (x y u v : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.unitOverlap (.ite c x y) (.ite c u v))
      (.ite c (.unitOverlap x u) (.unitOverlap y v)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

/-- A leaf decision is needed only on its own path: the leaf's context (its
provenance) is a fact only when the condition selects it. -/
theorem Term.ObsEquiv.ite_cases {n : Nat} {s : PTy} {P : Environment n → Prop}
    {c : Term n .bool} {t t' e e' : Term n s}
    (ht : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = true) t t')
    (he : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = false) e e') :
    Term.ObsEquiv P (.ite c t e) (.ite c t' e') := by
  intro ρ hp
  cases hc : c.eval ρ
  · simpa [Term.eval, hc] using he ρ ⟨hp, hc⟩
  · simpa [Term.eval, hc] using ht ρ ⟨hp, hc⟩

/-- A byte under a known condition takes its side (`loadResolveConcat`'s
`under`, also for the `.unshared` split): exact on the path. -/
theorem Term.ite_under_true {n : Nat} {s : PTy} {P : Environment n → Prop}
    (c : Term n .bool) (t e : Term n s) :
    Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = true) (.ite c t e) t := by
  intro ρ ⟨_, hc⟩
  simp [Term.eval, hc]

theorem Term.ite_under_false {n : Nat} {s : PTy} {P : Environment n → Prop}
    (c : Term n .bool) (t e : Term n s) :
    Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = false) (.ite c t e) e := by
  intro ρ ⟨_, hc⟩
  simp [Term.eval, hc]

/-! ## Range tests of memory operations (`decideInPair`, `mem.in-push`) -/

theorem span_of_inRange {n : Nat} (d len j : Address n) (h : inRange d len j) :
    Span d len.toNat j :=
  ⟨distance d j, h, (offset_distance d j).symm⟩

/-- `cmp.diff-base` in `decideInPair`: the range `[d, d + len)` is written through
provenance `pd`, the byte `j` is accessed through `pj ≠ pd`: `j` is out. -/
theorem range_out_of_ASep {n : Nat} {S : AccessSet n} (hsep : ASep S) {pd pj : Nat}
    {k : Option AccessKind} {d len j : Address n}
    (hd : Covered S pd (some .write) d len.toNat) (hj : Covered S pj k j 1) (hne : pd ≠ pj) :
    ¬ inRange d len j := by
  intro hin
  have hs := hsep.separate hd hj hne
  exact hs 0 (by decide) (by simpa [offset] using hin)

/-- `cmp.size0-vacuous` in `decideInPair`, range side: under A-NULL a range
through an object of size `0` is empty. -/
theorem range_out_of_ANull {n : Nat} {R : Registry n} {S : AccessSet n} (hnull : ANull R S)
    {pd : Nat} {k : Option AccessKind} {d len j : Address n}
    (hd : Covered S pd k d len.toNat) (h0 : (R pd).size = 0) : ¬ inRange d len j := by
  intro hin
  obtain ⟨a, ha, hap, _, hc⟩ := hd
  have hw := hnull a ha (hap ▸ h0)
  obtain ⟨i, hi, _⟩ := hc j (span_of_inRange d len j hin)
  omega

/-- `mem.in-push` leaf decided Out under A-SEP: the read skips the `mset`. -/
theorem Term.mset_skip_ASep {n : Nat} (S : Environment n → AccessSet n) (pd pj : Nat)
    (hne : pd ≠ pj) (m : Term n .memory) (d : Term n .ptr) (len : Term n (.bv n))
    (v : Term n (.bv 8)) (j : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧
        Covered (S ρ) pd (some .write) (d.eval ρ).addr (len.eval ρ).toNat ∧
        ∃ k, Covered (S ρ) pj k (j.eval ρ).addr 1)
      (.select (.mset m d len v) j) (.select m j) := by
  intro ρ ⟨hsep, hd, k, hj⟩
  have := range_out_of_ASep hsep hd hj hne
  simp [observe, Term.eval, rangeSet, this]

/-- `mem.in-push` leaf decided Out under A-NULL (range through a size-`0` object). -/
theorem Term.mset_skip_ANull {n : Nat} (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (pd : Nat) (m : Term n .memory) (d : Term n .ptr)
    (len : Term n (.bv n)) (v : Term n (.bv 8)) (j : Term n .ptr) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ (R ρ pd).size = 0 ∧
        ∃ k, Covered (S ρ) pd k (d.eval ρ).addr (len.eval ρ).toNat)
      (.select (.mset m d len v) j) (.select m j) := by
  intro ρ ⟨hnull, h0, k, hd⟩
  have := range_out_of_ANull (j := (j.eval ρ).addr) hnull hd h0
  simp [observe, Term.eval, rangeSet, this]

/-! ## Wide ROW in the access context (`rowEqWidth`) -/

/-- `wide.row-congruent` / `wide.row-aligned` decided No by `cmp.diff-base`: under
A-SEP the two wide accesses touch different cells, whatever their widths. -/
theorem Term.wide_skip_ASep {n : Nat} (S : Environment n → AccessSet n) (pw pr : Nat)
    (hne : pw ≠ pr) (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧
        Covered (S ρ) pw (some .write) (p.eval ρ).addr w.bytes ∧
        ∃ k, Covered (S ρ) pr k (q.eval ρ).addr r.bytes)
      (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) := by
  intro ρ ⟨hsep, hp, k, hq⟩
  exact read_write_separate (m.eval ρ) (p.eval ρ).addr (q.eval ρ).addr (v.eval ρ)
    (hsep.separate hp hq hne)

/-! ## `ptrindex.absorb-k` -/

/-- `ptrindex.absorb-k` is exact on addresses: an unflagged constant-only node
over a promised node is that node with `K + k`, `k` the folded `c + K` read
signed. -/
theorem Term.index_absorb_address {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c' k' c k : Int) (f : IndexFlag) (ρ : Environment n) :
    ((Term.index (.index b xs c' k' f) .nil c k .plain).eval ρ).addr =
      ((Term.index b xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f).eval ρ).addr := by
  rw [Term.index_nil_numeral, Term.index_numeral_split b xs c' k' c'
    (k' + (BitVec.ofInt n (c + k)).toInt) f f, BitVec.add_assoc]
  have hz : (c' + k') - (c' + (k' + (BitVec.ofInt n (c + k)).toInt)) =
      -(BitVec.ofInt n (c + k)).toInt := by omega
  have h0 : BitVec.ofInt n ((c' + k') - (c' + (k' + (BitVec.ofInt n (c + k)).toInt))) +
      BitVec.ofInt n (c + k) = 0 := by
    rw [hz, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.add_comm, ← BitVec.sub_eq_add_neg,
      BitVec.sub_self]
    rfl
  rw [h0]
  exact BitVec.add_zero _

/-- The integer offset survives `absorb-k` exactly when the signed reading of the
folded numeral is the integer it folds. Otherwise the two differ by a nonzero
multiple of `2^n`, and an `IndexAccess` reading of the new `K` is a different
integer offset (`SeaMTest.Pointer.Decide.Overlap.absorb_breaks_cpp`). -/
theorem index_absorb_integer {n : Nat} (xs : Indices n) (f : IndexFlag) (ρ : Environment n)
    (c' k' z : Int) :
    xs.integerSum f ρ + c' + (k' + (BitVec.ofInt n z).toInt) = xs.integerSum f ρ + c' + k' + z ↔
      (BitVec.ofInt n z).toInt = z := by
  omega

end SeaM.Pointer
