-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Trail
import SeaM.Object.AgreeAccess
import SeaMTest.Object.PathNotTaken

/-! Controls for the representatives of the rule classes in
`SeaM.Object.Trail`. n = 8 throughout. C++ sites at sea-mlir a8ea692,
`include/sea/Expr/SeaMRules.hh`. At sea-mlir 15538fc the `ite.same` control
shapes are refused (their canonical forms differ) and the cross-object and
size-0 decisions read the object view, so the view controls record a8ea692.

* **Size-0 pruning.** On a layout with `a` (16..19) and a size-0 object `z`
  at 20, dropping the leaf `z` of `ite(c, z, a)` is a trail step at a read
  (`prune_trail`). As a pointer step, not at an access, it is not a
  simulation (`prune_ptr_not_sim`). A dead-leaf test that reads `View.view`
  instead of the provenance drops `from_int(to_int(z))`, which has no
  provenance and is reached; that step is not a simulation
  (`prune_view_not_sim`).
* **The stride skip needs P3.** `b` at 16, size 4; a store-map entry at
  `b + 1`; the read at `PTR_INDEX_NUSW(b, [x], [3])` with `x = 0xAB` (signed
  `-85`) is at `16 - 255 = 17 = b + 1`. The gcd test says apart (3 does not
  divide 1), the entry address is exact, `K = 0`, the read and the entry
  lie in `b`, so `Agree` holds; the read hits the entry, so the skip is
  wrong. Only P3 fails (`stride_needs_P3`).
* **`ite.same` at pointer sort** (on the layout of
  `SeaMTest.Object.PathNotTaken`: `a` on 16..19, `b` on 20..23). The
  branches `a + (to_int(b) - to_int(a)) + 1` (provenance `a`) and `b + 1`
  (provenance `b`) have one address, 21. Keeping the `a` branch on the path
  of the `b` branch gains a provenance (`iteSame_not_provLe`) and breaks
  `Agree` at a read (`iteSame_select_not_sim`). Followed by `row_skip_O`, each
  step valid in its own semantics, the read after a store through `b + 1`
  gives `0` where the start gives `7` (`iteSame_unsound`). At bit-vector
  sort (the bytes `to_bits` of the two pointers) the step is a trail step,
  but resolving `from_bits` of the kept bytes to the `a` node is a gaining
  step whose `InObject` premise fails, and the trail rejects it
  (`iteSame_bytes_not_trail`). The guarded form keeps a branch without
  provenance (`iteSame_guarded_trail`).
* **`ptr.overlap.cancel-num`.** Object `k` on 100..107. `p = k + j + 4`
  (`j = -2`, address 102, provenance `k`) and `q = from_bits(x) + i + 4`
  (`x + i = 98`, address 102, no provenance): the cell compare is true;
  cancelling `4` gives operands at 98, outside `k`, and the cell compare is
  false; flat, both are true (`cancel_O_changes`). The result does not
  agree, so the step is not a simulation (`cancel_not_sim`); with both
  operands through `k` the object value is kept but the result still does
  not agree (`cancel_both_prov_not_sim`). After erasure the cancellation
  is a trail step (`cancel_after_erase_trail`).
* **A cross-object decision in the compare tree.** ROW over a store through
  `ite(c, a, b)` and a read of `b`, the compare pushed into the ite and the
  `a` leaf decided by `cmp.diff-base`, is a trail (`tree_trail`). The
  control (`p4` of `SeaMTest.Object.PathNotTaken`, `from_int(to_int(a) +
  4)`, and the node `from_bits(x) + (to_int(a) - to_int(from_bits(x))) + 4`):
  `View.view`, or the C++ sum view, names `a`, the provenance is none, and
  the address is `b`'s. A skip of the store through `b` by the bases `a`
  and `b` gives `0` where the object and flat values are `7`
  (`viewSkip_wrong`, `nodeSkip_wrong`). -/
namespace SeaMTest.Object.Reps
open SeaM SeaM.Pointer SeaM.Pointer.View SeaM.Pointer.Object SeaM.Premises
open SeaMTest.Object

instance (o : Obj 8) (x : Address 8) : Decidable (o.contains x) :=
  inferInstanceAs (Decidable (distance o.base x < o.size))

abbrev m0 : Term 8 .memory := .var .memory 0
abbrev pa : Term 8 .ptr := .var .ptr 0
abbrev pb : Term 8 .ptr := .var .ptr 1
abbrev cI : Term 8 .bool := .ult (.var (.bv 8) 1) (.bv 4)

/-! ### Size-0 pruning -/

/-- `a` (index 0) on 16..19, `z` (index 1) of size 0 at 20. -/
def Rz : Registry 8 := fun k => if k = 0 then ⟨16, 4⟩ else ⟨20, 0⟩

/-- The dead-leaf test by provenance. -/
def deadO (p : Term 8 .ptr) : Bool := provO B0 p == some 1

theorem deadO_sound : DeadSound B0 Rz deadO := by
  intro p h
  refine ⟨1, by simpa [deadO] using h, by simp [Rz]⟩

/-- `c`, true in `ρz`. -/
abbrev cz : Term 8 .bool := .var .bool 0

theorem prune_za : Prune.prune deadO (.ite cz pb pa) = some pa := by
  simp [Prune.prune, deadO, provO, B0]

/-- Size-0 pruning at a read is a trail step with no premise. -/
theorem prune_trail : Trail B0 Rz (fun _ => True) (.select m0 (.ite cz pb pa)) (.select m0 pa) :=
  .pruneSelect deadO deadO_sound m0 _ _ prune_za

/-- `c = true`, `a = 16`, `z = 20`, the memory holds each address's low byte. -/
def ρz : Environment 8
  | .ptr, name => if name = 0 then fromRaw 16 else fromRaw 20
  | .memory, _ => fun A => A
  | .bv bits, _ => BitVec.ofNat bits 0
  | .bool, _ => true

/-- Not at an access, the pruning is not a simulation: the pointer
`ite(c, z, a)` agrees (no access) and is `20`, the pruned pointer `16`. -/
theorem prune_ptr_not_sim : ¬ Sim B0 Rz ρz (.ite cz pb pa) pa := by
  intro h
  have := (h (by simp [Agree])).2.1
  revert this; decide

/-- A dead-leaf test that reads `View.view`. -/
def deadV (p : Term 8 .ptr) : Bool :=
  match view B0 p with
  | some v => (Rz v.prov).size == 0
  | none => false

/-- `from_int(to_int(z))`: address 20, no provenance; `View.view` names `z`. -/
def zInt : Term 8 .ptr := .fromInt (.toInt pb)

theorem zInt_view : (view B0 zInt).map PView.prov = some 1 := by
  simp [zInt, view, B0]

theorem prune_view : Prune.prune deadV (.ite cz zInt pa) = some pa := by
  simp [Prune.prune, deadV, zInt, view, B0, Rz]

/-- The view-based test is not `DeadSound`, and the step it licenses is not
a simulation: the read at `from_int(to_int(z))` agrees (no provenance) and
reads `20`, the pruned read `16`. -/
theorem prune_view_not_sim :
    ¬ DeadSound B0 Rz deadV ∧ ¬ Sim B0 Rz ρz (.select m0 (.ite cz zInt pa)) (.select m0 pa) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, -⟩ := h zInt (by simp [deadV, zInt, view, B0, Rz])
    simp [zInt, provO] at hk
  · have hs : Agree B0 Rz ρz (.select m0 (.ite cz zInt pa)) := by
      have hc : cz.eval ρz = true := rfl
      simp only [Agree, hc, ↓reduceIte, zInt, true_and]
      intro k hk
      simp [provAt, sel, provO, hc] at hk
    have := (h hs).2.1
    revert this; decide

/-! ### The stride skip needs P3 -/

/-- `b` (index 0) at 16, size 4; index 1 an empty object. -/
def Rs : Registry 8 := fun k => if k = 0 then ⟨16, 4⟩ else ⟨100, 0⟩

/-- The owner map of `Rs`. -/
def ownS (A : Address 8) : Key := if 16 ≤ A.toNat ∧ A.toNat < 20 then some 0 else none

theorem ownsS : OwnsViews B0 Rs ownS := by
  intro k A hk h
  rcases registered0 k hk with rfl | rfl
  · revert h; simp only [Rs, Obj.contains, distance]; revert A; decide
  · simp [Rs, Obj.contains] at h

/-- `b = 16`, `x = 0xAB`, the memory zero. -/
def ρs : Environment 8
  | .ptr, _ => fromRaw 16
  | .memory, _ => fun _ => 0
  | .bv bits, _ => BitVec.ofNat bits 0xAB
  | .bool, _ => false

/-- `PTR_INDEX_NUSW(b, [x], [3])`. -/
def rd : Term 8 .ptr := .index pa (.cons (.var (.bv 8) 0) 3 .nil) 0 0 .nusw

/-- The store-map with the entry `7` at offset 1. -/
def Sl : Term 8 (.bv 8) := .select (.smap m0 pa (.cons 1 (.bv 7) .nil)) rd
/-- The skip. -/
def Sr : Term 8 (.bv 8) := .select (.smap m0 pa .nil) rd

theorem stride_values : Sl.eval ρs = 7 ∧ Sr.eval ρs = 0 := by decide

theorem Sl_agree : Agree B0 Rs ρs Sl := by
  simp only [Sl, rd, Agree, AgreeEnt, AgreeIdx, true_and]
  refine ⟨?_, ?_⟩
  · intro k hk X hX
    simp [provAt, sel, provO, B0] at hk
    subst hk
    simp only [entFp, EntHit, or_false] at hX
    have hX' : X = 17 := by
      have := BitVec.sub_eq_iff_eq_add.mp hX
      rw [this]; decide
    subst hX'; simp only [Rs, Obj.contains, distance]; decide
  · intro k hk
    simp [provAt, sel, provO, B0] at hk
    subst hk
    simp only [Rs, Obj.contains, distance]
    decide

theorem integerSum_rd : (Indices.cons (.var (.bv 8) 0) 3 .nil : Indices 8).integerSum .nusw ρs =
    -255 := by decide

/-- **P3 is needed.** Every premise of `sim_smap_stride_skip` but P3 holds
(`K = 0`, so the window is not asked), `Agree` holds, and the skip changes
the value. -/
theorem stride_needs_P3 :
    provO B0 pa = some 0 ∧ (pa.eval ρs).addr = (Rs 0).base ∧
    (0 ≤ (1 : Int) ∧ ((pa.eval ρs).addr.toNat : Int) + 1 < (2^8 : Nat)) ∧
    (3 : Int) ∣ (Indices.cons (.var (.bv 8) 0) 3 .nil : Indices 8).integerSum .nusw ρs ∧
    ¬ (3 : Int) ∣ 1 - 0 - 0 ∧
    ¬ IndexPromise pa (.cons (.var (.bv 8) 0) 3 .nil) 0 .nusw ρs ∧
    Agree B0 Rs ρs Sl ∧ ¬ Sim B0 Rs ρs Sl Sr := by
  refine ⟨by simp [provO, B0], by decide, by decide, ?_, by decide, ?_, Sl_agree, ?_⟩
  · rw [integerSum_rd]; decide
  · intro h
    have := h.address
    rw [integerSum_rd] at this
    revert this; decide
  · intro h
    have := (h Sl_agree).2.1
    simp only [observe, stride_values.1, stride_values.2] at this
    revert this; decide

/-! ### The stride skip with `K ≠ 0`: a witness -/

/-- `PTR_INDEX_NUSW(b, [x], [2]) + K`, `K = 2`. -/
def rdK : Term 8 .ptr := .index pa (.cons (.var (.bv 8) 0) 2 .nil) 0 2 .nusw

/-- `b = 16`, `x = 0`, the memory zero. -/
def ρs0 : Environment 8
  | .ptr, _ => fromRaw 16
  | .memory, _ => fun _ => 0
  | .bv bits, _ => BitVec.ofNat bits 0
  | .bool, _ => false

/-- LAYOUT, P3 and the gcd. -/
def PK (ρ : Environment 8) : Prop :=
  (pa.eval ρ).addr = 16 ∧ IndexPromise pa (.cons (.var (.bv 8) 0) 2 .nil) 0 .nusw ρ ∧
    (2 : Int) ∣ (Indices.cons (.var (.bv 8) 0) 2 .nil : Indices 8).integerSum .nusw ρ

/-- **`smapStrideSkip` with `K = 2`** on an object that fits (`b = 16`,
size 4, window `[-236, 16]`): the entry at offset 1 is skipped (2 does not
divide `1 - 0 - 2`). No A-NOWRAP premise. -/
theorem strideK_trail :
    Trail B0 Rs PK (.select (.smap m0 pa (.cons 1 (.bv 7) .nil)) rdK)
      (.select (.smap m0 pa .nil) rdK) :=
  .smapStrideSkip m0 pa _ 0 2 1 2 .nusw (.bv 7) .nil 0 (by simp [provO, B0]) (by decide)
    (fun _ => by simp only [Rs, Obj.fits]; decide) (by decide) (fun ρ h => ⟨h.1, h.2.1, h.2.2⟩)

theorem PK_ρs0 : PK ρs0 := by
  refine ⟨by decide, ⟨by decide, by simp only [Indices.productsFit, indexFits]; decide,
    by simp only [indexFits]; decide, by decide⟩, by decide⟩

/-- The premise is satisfiable and the start agrees there (the read at 18
and the entry at 17 lie in `b`), so `trail_sound` applies. -/
theorem strideK_witness :
    Agree B0 Rs ρs0 (.select (.smap m0 pa (.cons 1 (.bv 7) .nil)) rdK) ∧
      (Term.select (.smap m0 pa (.cons 1 (.bv 7) .nil)) rdK).eval ρs0 =
        (Term.select (.smap m0 pa .nil) rdK).eval ρs0 := by
  have hA : Agree B0 Rs ρs0 (.select (.smap m0 pa (.cons 1 (.bv 7) .nil)) rdK) := by
    simp only [rdK, Agree, AgreeEnt, AgreeIdx, true_and]
    refine ⟨?_, ?_⟩
    · intro k hk X hX
      simp [provAt, sel, provO, B0] at hk
      subst hk
      simp only [entFp, EntHit, or_false] at hX
      have hX' : X = 17 := by
        have := BitVec.sub_eq_iff_eq_add.mp hX
        rw [this]; decide
      subst hX'; decide
    · intro k hk
      simp [provAt, sel, provO, B0] at hk
      subst hk; decide
  exact ⟨hA, (trail_sound ownsS strideK_trail ρs0 PK_ρs0 hA).2⟩

/-! ### `ite.same` at pointer sort -/

/-- `a + (to_int(b) - to_int(a)) + 1`: address `b + 1`, provenance `a`. -/
def tA : Term 8 .ptr :=
  .index pa (.cons (.sub (.toInt pb) (.toInt pa)) 1 .nil) 1 0 .plain

/-- `b + 1`: provenance `b`. -/
def eB : Term 8 .ptr := .index pb .nil 1 0 .plain

/-- The two branches have one address in every execution. -/
theorem tA_eB_addr (ρ : Environment 8) : (tA.eval ρ).addr = (eB.eval ρ).addr := by
  simp only [tA, eB, Term.eval, Indices.eval, Value.addr_add]
  have key : ∀ x y : BitVec 8, x + ((y - x) * BitVec.ofInt 8 1 + 0 + BitVec.ofInt 8 1 +
      BitVec.ofInt 8 0) = y + (0 + BitVec.ofInt 8 1 + BitVec.ofInt 8 0) := by
    intro x y
    simp only [show BitVec.ofInt 8 1 = 1 from rfl, show BitVec.ofInt 8 0 = 0 from rfl]
    bv_omega
  exact key _ _

theorem cI_false : cI.eval ρ0 = false := by decide

/-- Keeping the `a` branch where the `b` branch was selected gains `a`. -/
theorem iteSame_not_provLe :
    ¬ ProvLe B0 ρ0 (.ite cI tA eB) tA ∧ ¬ Sim B0 R0 ρ0 (.ite cI tA eB) tA := by
  have hn : ¬ ProvLe B0 ρ0 (.ite cI tA eB) tA := by
    simp [ProvLe, provAt, sel, provO, B0, tA, eB, cI_false]
  refine ⟨hn, fun h => hn (h ?_).2.2⟩
  simp [Agree, AgreeIdx, eB, cI_false]

theorem eB_inObject : InObject B0 R0 ρ0 eB := by
  intro k hk
  simp [eB, provAt, sel, provO, B0] at hk
  subst hk; simp only [R0, Obj.contains, distance]; decide

theorem tA_not_inObject : ¬ InObject B0 R0 ρ0 tA := by
  intro h
  have := h 0 (by simp [tA, provAt, sel, provO, B0])
  revert this; simp only [R0, Obj.contains, distance]; decide

/-- At a read, the unguarded step breaks `Agree`. -/
theorem iteSame_select_not_sim : ¬ Sim B0 R0 ρ0 (.select m0 (.ite cI tA eB)) (.select m0 tA) := by
  intro h
  have hs : Agree B0 R0 ρ0 (.select m0 (.ite cI tA eB)) := by
    refine ⟨trivial, ?_, ?_⟩
    · simp [Agree, AgreeIdx, eB, cI_false]
    · rw [inObject_ite, cI_false]; exact eB_inObject
  exact tA_not_inObject (h hs).1.2.2

/-- The start: a store of `7` through `b + 1`, then the read at the ite. -/
def X0 : Term 8 (.bv 8) := .select (.store m0 eB (.bv 7)) (.ite cI tA eB)
/-- After the unguarded `ite.same`. -/
def X1 : Term 8 (.bv 8) := .select (.store m0 eB (.bv 7)) tA
/-- After `row_skip_O` (`b` against `a`). -/
def X2 : Term 8 (.bv 8) := .select m0 tA

theorem X0_agree : Agree B0 R0 ρ0 X0 := by
  refine ⟨⟨trivial, by simp [Agree, AgreeIdx, eB], trivial, eB_inObject⟩, ?_, ?_⟩
  · simp [Agree, AgreeIdx, eB, cI_false]
  · rw [inObject_ite, cI_false]; exact eB_inObject

/-- **A provenance moved by `ite.same`.** The unguarded `ite.same` is a flat equation, the skip
an equality of the object semantics; the start agrees, and the start reads
`7` where the end reads `0`. -/
theorem iteSame_unsound :
    Term.ObsEquiv (fun _ => True) X0 X1 ∧ (∀ own ρO, evalO B0 own ρO X1 = evalO B0 own ρO X2) ∧
      Agree B0 R0 ρ0 X0 ∧ X0.eval ρ0 = 7 ∧ X2.eval ρ0 = 0 := by
  refine ⟨?_, fun own ρO => row_skip_O B0 own ρO m0 eB tA (.bv 7) 1 0
      (by simp [eB, provO, B0]) (by simp [tA, provO, B0]) (by decide), X0_agree,
      by decide, by decide⟩
  intro ρ _
  have := tA_eB_addr ρ
  have hite : ((Term.ite cI tA eB).eval ρ).addr = (tA.eval ρ).addr := by
    rw [show (Term.ite cI tA eB).eval ρ = if cI.eval ρ then tA.eval ρ else eB.eval ρ from rfl]
    split <;> simp [this]
  simp only [X0, X1, observe]
  rw [show (Term.select (.store m0 eB (.bv 7)) (.ite cI tA eB)).eval ρ =
      ((Term.store m0 eB (.bv 7)).eval ρ) ((Term.ite cI tA eB).eval ρ).addr from rfl, hite]
  rfl

/-! ### `ite.same` at bit-vector sort, then a gaining `load-resolve` -/

/-- The read at `from_bits` of the ite of the two pointers' bits. -/
def Y0 : Term 8 (.bv 8) := .select m0 (.fromBits (.ite cI (.toBits tA) (.toBits eB)))
/-- After `ite.same` on the bits. -/
def Y1 : Term 8 (.bv 8) := .select m0 (.fromBits (.toBits tA))
/-- After `ptr.load-resolve`: the read at the `a` node. -/
def Y2 : Term 8 (.bv 8) := .select m0 tA

/-- `ite.same` on the bits is a trail step: no provenance condition at
bit-vector sort. -/
theorem iteSame_bytes_trail : Trail B0 R0 (fun _ => True) Y0 Y1 :=
  .select (.refl _) (.fromBits (.iteSameThen cI _ _ fun ρ _ _ =>
    ⟨by simp [observe, Term.eval, tA_eB_addr ρ], fun _ => by simp [Agree, AgreeIdx, tA], trivial⟩))

/-- The gaining step's premise fails in `ρ0`: the `a` node is at 21. -/
theorem iteSame_bytes_gain_fails : ¬ ∀ ρ, True → InObject B0 R0 ρ tA :=
  fun h => tA_not_inObject (h ρ0 trivial)

theorem Y0_agree : Agree B0 R0 ρ0 Y0 := by
  refine ⟨trivial, ?_, ?_⟩
  · simp [Agree, AgreeIdx, eB, cI_false]
  · intro k hk; simp [provAt, sel, provO] at hk

/-- **The trail rejects the resolution of the kept bytes.** -/
theorem iteSame_bytes_not_trail : ¬ Trail B0 R0 (fun _ => True) Y0 Y2 := by
  intro h
  exact tA_not_inObject ((h.sim owns0 ρ0 trivial) Y0_agree).1.2.2

/-- **The guarded form.** Keeping `from_bits(to_bits(b + 1))`, which has no
provenance, in place of `b + 1` is a trail step at pointer sort. -/
theorem iteSame_guarded_trail :
    Trail B0 R0 (fun _ => True) (.ite cI (.fromBits (.toBits eB)) eB) (.fromBits (.toBits eB)) :=
  .iteSameThen cI _ _ fun ρ _ _ =>
    ⟨by simp [observe, Term.eval], fun h => by simpa [Agree] using h,
      provLe_of_guard ρ _ _ (Or.inl (by simp [provFree]))⟩

/-! ### `ptr.overlap.cancel-num` -/

/-- Object `k` (index 0) on 100..107. -/
def Rk : Registry 8 := fun _ => ⟨100, 8⟩
def Bk : Bases := fun x => if x = 0 then some 0 else none
def ownk (A : Address 8) : Key := if 100 ≤ A.toNat ∧ A.toNat < 108 then some 0 else none

theorem ownsk : OwnsViews Bk Rk ownk := by
  intro k A hk h
  obtain ⟨name, hn⟩ := hk
  have : k = 0 := by unfold Bk at hn; split at hn <;> simp_all
  subst this
  simp only [Rk, Obj.contains, distance] at h
  revert A; decide

/-- `k = 100`, `j = -2`, `x = 90`, `i = 8`. -/
def ρk : Environment 8
  | .ptr, _ => fromRaw 100
  | .memory, _ => fun _ => 0
  | .bv bits, name => if name = 0 then BitVec.ofInt bits (-2)
      else if name = 1 then BitVec.ofNat bits 90 else BitVec.ofNat bits 8
  | .bool, _ => false

/-- `k + j + c`. -/
def pk (c : Int) : Term 8 .ptr := .index (.var .ptr 0) (.cons (.var (.bv 8) 0) 1 .nil) c 0 .plain
/-- `from_bits(x) + i + c`. -/
def qx (c : Int) : Term 8 .ptr :=
  .index (.fromBits (.var (.bv 8) 1)) (.cons (.var (.bv 8) 2) 1 .nil) c 0 .plain

def C0 : Term 8 .bool := .unitOverlap (pk 4) (qx 4)
def C1 : Term 8 .bool := .unitOverlap (pk 0) (qx 0)

/-- **The cell compare moves.** True before, false after in the object semantics;
true in the flat semantics on both sides. -/
theorem cancel_O_changes :
    evalO Bk ownk (EnvO.lift ρk) C0 = true ∧ evalO Bk ownk (EnvO.lift ρk) C1 = false ∧
      C0.eval ρk = true ∧ C1.eval ρk = true := by decide

theorem C0_agree : Agree Bk Rk ρk C0 := by
  refine ⟨by simp [Agree, AgreeIdx, pk], by simp [Agree, AgreeIdx, qx], ?_, ?_⟩
  · intro k hk
    simp [pk, provAt, sel, provO, Bk] at hk
    subst hk; decide
  · intro k hk; simp [qx, provAt, sel, provO] at hk

theorem pk0_not_inObject : ¬ InObject Bk Rk ρk (pk 0) := by
  intro h
  have := h 0 (by simp [pk, provAt, sel, provO, Bk])
  revert this; decide

/-- The unguarded cancellation is not a simulation: the result does not
agree. -/
theorem cancel_not_sim : ¬ Sim Bk Rk ρk C0 C1 :=
  fun h => pk0_not_inObject (h C0_agree).1.2.2.1

/-- `k + 2`: address 102, provenance `k`. -/
def k2 (c : Int) : Term 8 .ptr := .index (.var .ptr 0) .nil c 0 .plain

def D0 : Term 8 .bool := .unitOverlap (pk 4) (k2 2)
def D1 : Term 8 .bool := .unitOverlap (pk 0) (k2 (-2))

/-- With both operands through `k` the object value is kept, but the result
does not agree, so "both operands have provenance" alone does not make the
cancellation a simulation. -/
theorem cancel_both_prov_not_sim :
    evalO Bk ownk (EnvO.lift ρk) D0 = evalO Bk ownk (EnvO.lift ρk) D1 ∧ Agree Bk Rk ρk D0 ∧
      ¬ Sim Bk Rk ρk D0 D1 := by
  have hD0 : Agree Bk Rk ρk D0 := by
    refine ⟨by simp [Agree, AgreeIdx, pk], by simp [Agree, AgreeIdx, k2], ?_, ?_⟩
    · intro k hk
      simp [pk, provAt, sel, provO, Bk] at hk
      subst hk; decide
    · intro k hk
      simp [k2, provAt, sel, provO, Bk] at hk
      subst hk; decide
  exact ⟨by decide, hD0, fun h => pk0_not_inObject (h hD0).1.2.2.1⟩

/-- **After erasure** the cancellation is a trail step with no premise. -/
theorem cancel_after_erase_trail :
    Trail Bk Rk (fun _ => True) C0 (.ptrEq (pk 0) (qx 0)) :=
  .trans (.overlapErase _ _)
    (.ptrEqCancel _ _ _ _ 4 0 0 0 4 0 0 0 .plain .plain .plain .plain (by decide))

/-- `k + c`. -/
def kc (c : Int) : Term 8 .ptr := .index (.var .ptr 0) .nil c 0 .plain

/-- `k` is placed at 100. -/
def PL (ρ : Environment 8) : Prop := (ρ .ptr 0).addr = 100

theorem kc_inObject (ρ : Environment 8) (hp : PL ρ) (c : Int) (hc : c = 2 ∨ c = 4 ∨ c = 6) :
    InObject Bk Rk ρ (kc c) := by
  intro k hk
  simp [kc, provAt, sel, provO, Bk] at hk
  subst hk
  simp only [PL] at hp
  simp only [kc, Term.eval, Indices.eval, Value.addr_add, hp]
  rcases hc with rfl | rfl | rfl <;> decide

/-- **`overlapCancel` where the cancelled nodes stay in `k`**: `k + 6`
against `k + 4`, cancelling `2`, gives `k + 4` against `k + 2`. -/
theorem cancel_in_object_trail :
    Trail Bk Rk PL (.unitOverlap (kc 6) (kc 4)) (.unitOverlap (kc 4) (kc 2)) :=
  .overlapCancel _ _ _ _ 6 0 4 0 4 0 2 0 .plain .plain .plain .plain (by decide)
    (fun ρ hp => ⟨kc_inObject ρ hp 4 (by decide), kc_inObject ρ hp 2 (by decide)⟩)

/-- The premise holds in `ρk`, where the start agrees. -/
theorem cancel_in_object_witness :
    PL ρk ∧ Agree Bk Rk ρk (.unitOverlap (kc 6) (kc 4)) ∧
      (Term.unitOverlap (kc 6) (kc 4)).eval ρk = (Term.unitOverlap (kc 4) (kc 2)).eval ρk := by
  have hp : PL ρk := by unfold PL; decide
  have hA : Agree Bk Rk ρk (.unitOverlap (kc 6) (kc 4)) :=
    ⟨by simp [Agree, AgreeIdx, kc], by simp [Agree, AgreeIdx, kc],
      kc_inObject ρk hp 6 (by decide), kc_inObject ρk hp 4 (by decide)⟩
  exact ⟨hp, hA, (trail_sound ownsk cancel_in_object_trail ρk hp hA).2⟩

/-! ### A cross-object decision in the compare tree -/

/-- ROW over a store through `ite(c, a, b)` and a read of `b`. -/
def W0 : Term 8 (.bv 8) := .select (.store m0 (.ite cI pa pb) (.bv 7)) pb
/-- The compare tree with the `a` leaf decided. -/
def W1 : Term 8 (.bv 8) :=
  .ite (.ite cI (.bool false) (.unitOverlap pb pb)) (.bv 7) (.select m0 pb)

/-- `rowO`, the ite push, and `cmp.diff-base` at the `a` leaf. -/
theorem tree_trail : Trail B0 R0 (fun _ => True) W0 W1 :=
  .trans (.rowO _ _ _ _)
    (.ite (.trans (.overlapIteLeft _ _ _ _)
        (.ite (.refl _) (.overlapDiffBase pa pb 0 1 (by simp [provO, B0]) (by simp [provO, B0])
          (by decide)) (.refl _)))
      (.refl _) (.refl _))

theorem tree_sound (ρ : Environment 8) (h : Agree B0 R0 ρ W0) :
    Agree B0 R0 ρ W1 ∧ W0.eval ρ = W1.eval ρ :=
  trail_sound owns0 tree_trail ρ trivial h

/-- The store through `b`, then the read at `from_int(to_int(a) + 4)`. -/
def V0 : Term 8 (.bv 8) := .select (.store m0 pb (.bv 7)) p4
/-- The skip a decision by the bases `b` and `a` (the view of `p4`) gives. -/
def V1 : Term 8 (.bv 8) := .select m0 p4

theorem V0_agree : Agree B0 R0 ρ0 V0 := by
  refine ⟨⟨trivial, trivial, trivial, ?_⟩, by simp [Agree, p4], ?_⟩
  · intro k hk
    simp [provAt, sel, provO, B0] at hk
    subst hk; decide
  · intro k hk; simp [p4, provAt, sel, provO] at hk

/-- **A view that names an object the provenance does not.** The view names `a`, the provenance
is none; the skip by the bases `b`, `a` reads `0` where the object and flat
values are `7`; the decision leaf `unitOverlap(b, p4) → false` is not a
simulation. -/
theorem viewSkip_wrong :
    (view B0 p4).map PView.prov = some 0 ∧ provO B0 p4 = none ∧ Agree B0 R0 ρ0 V0 ∧
      evalO B0 own0 (EnvO.lift ρ0) V0 = 7 ∧ evalO B0 own0 (EnvO.lift ρ0) V1 = 0 ∧
      V0.eval ρ0 = 7 ∧ V1.eval ρ0 = 0 ∧
      ¬ Sim B0 R0 ρ0 (.unitOverlap pb p4) (.bool false) := by
  refine ⟨p4_view, by simp [p4, provO], V0_agree, by decide, by decide, by decide, by decide,
    fun h => ?_⟩
  have hs : Agree B0 R0 ρ0 (.unitOverlap pb p4) := ⟨trivial,
    by simp [Agree, p4], V0_agree.1.2.2.2, V0_agree.2.2⟩
  have := (h hs).2.1
  revert this; decide

/-- The sum-view node: `from_bits(x) + (to_int(a) - to_int(from_bits(x))) + 4`,
address `a + 4 = 20`, no provenance. The C++ sum view reads `to_int(a)`
among its summands as the base `a` (:1420-1468); `View.view` gives the
node the view of its base, `from_bits(x)`, which has none, so the Lean
view does not reproduce this oracle. -/
def p38 : Term 8 .ptr :=
  .index (.fromBits (.var (.bv 8) 0))
    (.cons (.sub (.toInt pa) (.toInt (.fromBits (.var (.bv 8) 0)))) 1 .nil) 4 0 .plain

theorem p38_view : view B0 p38 = none := by simp [p38, view]

def Z0 : Term 8 (.bv 8) := .select (.store m0 pb (.bv 7)) p38
def Z1 : Term 8 (.bv 8) := .select m0 p38

/-- **The sum-view node.** The skip by the bases `b` and `a` reads `0` where the
object and flat values of the start are `7`, and the start agrees. -/
theorem nodeSkip_wrong :
    provO B0 p38 = none ∧ Agree B0 R0 ρ0 Z0 ∧
      evalO B0 own0 (EnvO.lift ρ0) Z0 = 7 ∧ evalO B0 own0 (EnvO.lift ρ0) Z1 = 0 ∧
      Z0.eval ρ0 = 7 ∧ Z1.eval ρ0 = 0 := by
  refine ⟨by simp [p38, provO],
    ⟨⟨trivial, trivial, trivial, ?_⟩, by simp [Agree, AgreeIdx, p38], ?_⟩,
    by decide, by decide, by decide, by decide⟩
  · intro k hk
    simp [provAt, sel, provO, B0] at hk
    subst hk; decide
  · intro k hk; simp [p38, provAt, sel, provO] at hk

/-! ### `Agree` from accesses (the `ite.same` side condition) -/

/-- `select(m0, a + 4)`: the read leaves `a`. -/
def rd4 : Term 8 (.bv 8) := .select m0 a4

/-- A positive use: the kept branch reads what the dropped branch reads,
and the dropped branch has no guarded access. -/
example (ρ : Environment 8) (h : Agree B0 R0 ρ (.add (.bv 1) (.select m0 pb))) :
    Agree B0 R0 ρ (.add (.select m0 pb) (.bv 1)) :=
  agree_of_access_sub B0 R0 ρ (by simp [AccessesUnguarded])
    (by intro x hx; simp_all [accessTerms]) h

/-- **The guard condition is needed.** The same read under two ite guards:
`accessTerms` of the two terms are equal, the read is reached in the first
(guard true) and not in the second (guard false). In `ρ0` the second agrees
and the first does not. -/
theorem agree_guarded_control :
    accessTerms (s := .bv 8) (.ite (.bool true) rd4 (.bv 0)) =
        accessTerms (s := .bv 8) (.ite (.bool false) rd4 (.bv 0)) ∧
      ¬ AccessesUnguarded (s := .bv 8) (.ite (.bool false) rd4 (.bv 0)) ∧
      Agree B0 R0 ρ0 (.ite (.bool false) rd4 (.bv 0)) ∧
      ¬ Agree B0 R0 ρ0 (.ite (.bool true) rd4 (.bv 0)) := by
  refine ⟨by simp [accessTerms], by simp [AccessesUnguarded, accessTerms, rd4],
    by simp [Agree, Term.eval], fun h => ?_⟩
  simp only [Agree, Term.eval, ↓reduceIte, rd4] at h
  exact a4_not_inObject h.2.2.2

end SeaMTest.Object.Reps
