-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Readings
import SeaMTest.Pointer.ViewRewrites

/-! Controls for `SeaM.Pointer.Readings`: rewrites whose result does not read
within the program's accesses. n = 8, object `a` (pointer variable 0) at 16,
object `b` (pointer variable 1) at 64 (`SeaM.Pointer.ViewRewritesExamples`).

(i) Lost: `ptrindex.absorb-k` keeps the provenance but not the integer
offset of the R-STRIDE read (`validation/fuzz/regress/absorbk-rstride.mlir`).

(ii)-(iv) Created: the rewritten address has a view where the program's
syntax has none, so the access it makes is not in the program's syntactic
access set.
* (ii) `addressPlus` pushes an offset into an ite of promised nodes (the
  byte address of a wide access, `wide.expanded-ite-offset`, `add.pull-ite`):
  the program's `ite(c, p, q) + 4` has no view (`p` and `q` point into two
  objects, so the ite has none), each leaf of the result has one.
* (iii) A scalar rewrite turns a term with no view into a sum with one: a
  cancellation removes a base mention (`sub.same-base`, `sub.self`,
  `add.cancel-neg`):
  `a + (b - a)` has no view, `b` has; `sub.const` turns `a - 4` into
  `a + (-4)`.
* (iv) `ptr.load-resolve` replaces a loaded pointer by the stored one: a
  value read from memory is data and has no view, the stored pointer has
  one.

(v) Changed: `ite.same` keeps one of two branches with one address and two
views. `ite(c, a + (b - a) + 1, b + 1)` selects the branch into `b` when `c`
is false; the kept branch `a + (b - a) + 1` views `a`. The provenance, the
integer reading and the access a read makes through it all change. -/
namespace SeaM.Pointer.ReadingsExamples
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites SeaM.Pointer.Readings
open SeaM.Pointer.ViewRewritesExamples

/-- (i) `absorb-k` does not keep the integer reading of `absorbKFolded`: the
rewritten node reads `-53`, the original `203`. -/
theorem absorbK_not_intReading : ¬ IntReading vB (fun _ => True) absorbKFolded absorbKAbsorbed := by
  intro h
  obtain ⟨-, hr⟩ := h vEnv trivial
  have hv : view vB (sel absorbKAbsorbed vEnv) =
      some ((⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode absorbKXs 0 (-56) .nusw) := by
    simp [sel, view, absorbKAbsorbed, va, vB]
  obtain ⟨v, hv1, -, hi⟩ := hr _ hv
  have hf : view vB (sel absorbKFolded vEnv) =
      some (((⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode absorbKXs 0 0 .nusw).addNode .nil 200 0 .plain) := by
    simp [sel, view, absorbKFolded, absorbKNode, va, vB]
  rw [hf] at hv1
  cases hv1
  revert hi
  simp only [PView.addNode, Indices.integerSum, absorbKXs]
  decide

/-- An ite of two promised nodes, one into each object. -/
def iteA : Term 8 .ptr := .ite (.var .bool 0) absorbKNode (.index vb absorbKXs 0 0 .nusw)

/-- (ii) `addressPlus` on an ite of promised nodes creates a view per leaf. -/
theorem addressPlus_ite_creates :
    (∀ ρ, ((addressPlus iteA 4).eval ρ).addr = ((progAdd iteA 4).eval ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True) (progAdd iteA 4) (addressPlus iteA 4) := by
  refine ⟨fun ρ => by rw [addressPlus_addr]; simp [progAdd, Term.eval], ?_⟩
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simp [progAdd, sel, view, iteA, absorbKNode, va, vb, vB, PView.addNode]
  · simp [addressPlus, withByteOffset, flagged, iteA, absorbKNode, sel, view, vEnv, Term.eval, vb, vB]

/-- (ii) The same through `add.pull-ite`: `ite(c, p, q) + 4` becomes
`ite(c, p + 4, q + 4)`, whose leaves have views. -/
theorem pullIte_creates :
    (∀ ρ, ((Term.ite (.var .bool 0) (progAdd absorbKNode 4) (progAdd (.index vb absorbKXs 0 0 .nusw) 4) :
        Term 8 .ptr).eval ρ).addr = ((progAdd iteA 4).eval ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True) (progAdd iteA 4)
        (.ite (.var .bool 0) (progAdd absorbKNode 4) (progAdd (.index vb absorbKXs 0 0 .nusw) 4)) := by
  refine ⟨fun ρ => ?_, ?_⟩
  · cases h : (Term.var .bool 0 : Term 8 .bool).eval ρ <;> simp_all [progAdd, Term.eval, iteA]
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simp [progAdd, sel, view, iteA, absorbKNode, va, vb, vB, PView.addNode]
  · simp [progAdd, sel, view, vEnv, Term.eval, vb, vB, mentionsBase]

/-- (iii) `a + (b - a)` is `b`, and the cancellation creates the view of `b`. -/
theorem base_cancel_creates :
    (∀ ρ, ((vb : Term 8 .ptr).eval ρ).addr =
      ((.fromInt (.add (.addr va) (.sub (.addr vb) (.addr va))) : Term 8 .ptr).eval ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True)
        (.fromInt (.add (.addr va) (.sub (.addr vb) (.addr va)))) vb := by
  refine ⟨fun ρ => by simp only [Term.eval, addr_fromRaw]; bv_omega, ?_⟩
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simpa [sel] using two_bases_no_view
  · simp [sel, view, vb, vB]

/-- (iii) `add.cancel-neg`: `b + (a + (0 - a))` is `b`, and dropping `a` and
`0 - a` creates the view of `b`. -/
theorem cancelNeg_creates :
    (∀ ρ, ((vb : Term 8 .ptr).eval ρ).addr =
      ((.fromInt (.add (.addr vb) (.add (.addr va) (.sub (.bv 0) (.addr va)))) : Term 8 .ptr).eval
        ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True)
        (.fromInt (.add (.addr vb) (.add (.addr va) (.sub (.bv 0) (.addr va))))) vb := by
  refine ⟨fun ρ => by simp only [Term.eval, addr_fromRaw]; bv_omega, ?_⟩
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simp [sel, view, va, vb, vB, mentionsBase]
  · simp [sel, view, vb, vB]

/-- (iii) `sub.const`: `a - 4` has no view (a view reads sums only), `a + (-4)`
has one. -/
theorem sub_const_creates :
    (∀ ρ, ((.fromInt (.add (.addr va) (.bv (-4#8))) : Term 8 .ptr).eval ρ).addr =
      ((.fromInt (.sub (.addr va) (.bv 4#8)) : Term 8 .ptr).eval ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True) (.fromInt (.sub (.addr va) (.bv 4#8)))
        (.fromInt (.add (.addr va) (.bv (-4#8)))) := by
  refine ⟨fun ρ => by simp only [Term.eval, addr_fromRaw]; bv_omega, ?_⟩
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simp [sel, view]
  · simp [sel, view, va, vB, mentionsBase]

/-- The environment of `vEnv` with every memory byte `64`: the loaded
pointer is `b`. -/
def vEnvM : Environment 8
  | .memory, _ => fun _ => 64
  | s, k => vEnv s k

/-- (iv) The loaded pointer `fromBits(select(M, a))` is `b` in `vEnvM`, and
resolving the load creates the view of `b`. -/
theorem load_resolve_creates :
    ((Term.fromBits (.select (.var .memory 0) va) : Term 8 .ptr).eval vEnvM).addr =
      ((vb : Term 8 .ptr).eval vEnvM).addr ∧
      ¬ ProvReading vB (fun _ => True) (.fromBits (.select (.var .memory 0) va)) vb := by
  refine ⟨by decide, ?_⟩
  apply not_provReading_of_creates (ρ := vEnv) trivial
  · simp [sel, view]
  · simp [sel, view, vb, vB]

/-- Both terms have a view at the selected leaf, with different provenances:
the rewrite does not keep the provenance reading. -/
theorem not_provReading_of_prov_ne {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u : Term n .ptr} {ρ : Environment n} (hρ : P ρ) {p p' : Nat}
    (ht : (view B (sel t ρ)).map PView.prov = some p)
    (hu : (view B (sel u ρ)).map PView.prov = some p') (hne : p' ≠ p) :
    ¬ ProvReading B P t u := by
  intro h
  obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨w, hw, hp⟩ := (h ρ hρ).2 v' hv'
  rw [hw] at ht
  cases ht
  exact hne hp

/-- The kept branch of (v): `a + (b - a) + 1`, a node over `a`. -/
def iteSameT : Term 8 .ptr := .index va (.cons (.sub (.toInt vb) (.toInt va)) 1 .nil) 1 0 .plain
/-- The dropped branch of (v): `b + 1`, a node over `b`. -/
def iteSameE : Term 8 .ptr := .index vb .nil 1 0 .plain
/-- The program of (v); the condition is a variable (false in `vEnv`), not a
literal, which `ite.false` would fold. -/
def iteSameProg : Term 8 .ptr := .ite (.var .bool 0) iteSameT iteSameE

/-- (v) `ite.same` with two equal-valued branches of different views: the
kept branch has the program's address in every environment, and its view
names `a` where the program's selected leaf names `b`. -/
theorem ite_same_creates :
    (∀ ρ, (iteSameT.eval ρ).addr = (iteSameProg.eval ρ).addr) ∧
      ¬ ProvReading vB (fun _ => True) iteSameProg iteSameT := by
  refine ⟨fun ρ => ?_, ?_⟩
  · cases h : (Term.var .bool 0 : Term 8 .bool).eval ρ
    · simp_all [iteSameProg, iteSameT, iteSameE, Term.eval, Indices.eval]
      generalize Value.addr (Term.eval ρ va) = x
      generalize Value.addr (Term.eval ρ vb) = y
      bv_omega
    · simp_all [iteSameProg, iteSameT, Term.eval]
  · exact not_provReading_of_prov_ne (ρ := vEnv) (p := 1) (p' := 0) trivial
      (by simp [sel, view, iteSameProg, iteSameE, vEnv, Term.eval, vb, vB, PView.addNode])
      (by simp [sel, view, iteSameT, va, vB, PView.addNode]) (by decide)

/-- (v) The integer reading changes too (it includes the provenance). -/
theorem ite_same_creates_int : ¬ IntReading vB (fun _ => True) iteSameProg iteSameT :=
  fun h => ite_same_creates.2 h.prov

/-- (v) A read through the kept branch is an access of `a`; the program's
read is an access of `b` only, so the access reading changes. -/
theorem ite_same_creates_access :
    ¬ ReadingPreserving vB (fun _ => True) (.select (.var .memory 0) iteSameProg)
      (.select (.var .memory 0) iteSameT) := by
  intro h
  obtain ⟨w, hw, hw0⟩ : ∃ w, view vB (sel iteSameT vEnv) = some w ∧ w.prov = 0 := by
    simp [sel, view, iteSameT, va, vB, PView.addNode]
  obtain ⟨a, ha, ⟨hp, -⟩, -⟩ := h vEnv trivial _ (Or.inl ⟨w, hw, rfl⟩)
  simp only [accesses, accessAt] at ha
  rcases ha with ⟨v, hv, rfl⟩ | ha | ha | ha
  · simp [sel, view, iteSameProg, iteSameE, vEnv, Term.eval, vb, vB, PView.addNode] at hv
    subst hv
    simp_all
  all_goals simp_all [accesses, accessesIdx, iteSameProg, iteSameE, Term.eval, vEnv, vb]

end SeaM.Pointer.ReadingsExamples
