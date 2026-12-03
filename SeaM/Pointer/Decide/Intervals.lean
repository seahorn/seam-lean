-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Equality

namespace SeaM.Pointer

/-- Absolute intervals concern signed address values, with inclusive endpoints. -/
theorem address_ne_of_intervals {n : Nat} (a b : Address n) (lo₁ hi₁ lo₂ hi₂ : Int)
    (ha : lo₁ ≤ a.toInt ∧ a.toInt ≤ hi₁) (hb : lo₂ ≤ b.toInt ∧ b.toInt ≤ hi₂)
    (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) : a ≠ b := by
  intro he
  have := congrArg BitVec.toInt he
  omega

/-- Logical content of absolute interval disjointness. Range inference is a
separate obligation; these bounds cannot be assumed merely because ARM reports them. -/
theorem Term.ptrEq_interval_apart {n : Nat} (p q : Term n .ptr)
    (lo₁ hi₁ lo₂ hi₂ : Int) (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    Term.ObsEquiv (fun ρ =>
      (lo₁ ≤ (p.eval ρ).addr.toInt ∧ (p.eval ρ).addr.toInt ≤ hi₁) ∧
      (lo₂ ≤ (q.eval ρ).addr.toInt ∧ (q.eval ρ).addr.toInt ≤ hi₂))
      (.ptrEq p q) (.bool false) := by
  intro ρ ⟨ha, hb⟩
  have hn := address_ne_of_intervals _ _ lo₁ hi₁ lo₂ hi₂ ha hb hsep
  simp [observe, Term.eval, Pointer.ptrEq, hn]

/-- Same-base intervals bound offsets, not absolute pointer values. The base may
wrap: cancellation first removes it, then signed interval separation applies. -/
theorem Term.ptrEq_offset_intervals {n : Nat} (p q : Term n .ptr)
    (b x y : Term n (.bv n)) (lo₁ hi₁ lo₂ hi₂ : Int)
    (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    Term.ObsEquiv (fun ρ =>
      ((p.eval ρ).addr = b.eval ρ + x.eval ρ ∧ (q.eval ρ).addr = b.eval ρ + y.eval ρ) ∧
      (lo₁ ≤ (x.eval ρ).toInt ∧ (x.eval ρ).toInt ≤ hi₁) ∧
      (lo₂ ≤ (y.eval ρ).toInt ∧ (y.eval ρ).toInt ≤ hi₂))
      (.ptrEq p q) (.bool false) := by
  intro ρ ⟨hv, hx, hy⟩
  have hc := Term.ptrEq_common_address p q b x y ρ hv
  have hn := address_ne_of_intervals _ _ lo₁ hi₁ lo₂ hi₂ hx hy hsep
  exact hc.trans (beq_eq_false_iff_ne.mpr hn)

/-- Sum bounds are valid only when both endpoints fit the signed range. -/
theorem address_add_interval {n : Nat} (hn : 0 < n)
    (x y : Address n) (lo₁ hi₁ lo₂ hi₂ : Int)
    (hx : lo₁ ≤ x.toInt ∧ x.toInt ≤ hi₁) (hy : lo₂ ≤ y.toInt ∧ y.toInt ≤ hi₂)
    (hfit : -(2 : Int)^(n-1) ≤ lo₁+lo₂ ∧ hi₁+hi₂ < (2 : Int)^(n-1)) :
    lo₁+lo₂ ≤ (x+y).toInt ∧ (x+y).toInt ≤ hi₁+hi₂ := by
  have he : x + y = BitVec.ofInt n (x.toInt + y.toInt) := by simp [BitVec.ofInt_add]
  rw [he, BitVec.toInt_ofInt_eq_self hn (by omega) (by omega)]
  omega

/-- The full signed interval is always sound (including width zero). -/
theorem address_top {n : Nat} (x : Address n) :
    -(2 : Int)^(n-1) ≤ x.toInt ∧ x.toInt < (2 : Int)^(n-1) :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

/-- Byte ROW skip uses the same absolute address facts. Wide span separation
requires widths as well and is deliberately not inferred from start intervals. -/
theorem Term.row_skip_intervals {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) (lo₁ hi₁ lo₂ hi₂ : Int) (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    Term.ObsEquiv (fun ρ =>
      (lo₁ ≤ (p.eval ρ).addr.toInt ∧ (p.eval ρ).addr.toInt ≤ hi₁) ∧
      (lo₂ ≤ (q.eval ρ).addr.toInt ∧ (q.eval ρ).addr.toInt ≤ hi₂))
      (.select (.store m p v) q) (.select m q) := by
  intro ρ ⟨hp, hq⟩
  exact Term.row_skip m p q v ρ
    (address_ne_of_intervals _ _ lo₁ hi₁ lo₂ hi₂ hp hq hsep)

end SeaM.Pointer
