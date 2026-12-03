-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv
import SeaM.Target.Boolean

/-! Canonical erased-target scalar equations. -/
namespace SeaM.Target

theorem add_associate {n w : Nat} (a b c : Target n (.bv w)) :
    Equiv (fun _ => True) (.add (.add a b) c) (.add a (.add b c)) := by
  intro ρ _
  exact BitVec.add_assoc _ _ _

theorem add_commute {n w : Nat} (a b : Target n (.bv w)) :
    Equiv (fun _ => True) (.add a b) (.add b a) := by
  intro ρ _
  exact BitVec.add_comm _ _

theorem add_zero {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.add a (.bv 0)) a := by
  intro ρ _
  simp [Target.eval]

theorem add_literal {n w : Nat} (a b : BitVec w) :
    Equiv (fun _ => True) (.add (.bv a) (.bv b) : Target n (.bv w))
      (.bv (a+b)) := by
  intro ρ _
  rfl

/-- Production sub.const allows a symbolic left operand. -/
theorem sub_literal_right {n w : Nat} (a : Target n (.bv w)) (b : BitVec w) :
    Equiv (fun _ => True) (.sub a (.bv b)) (.add a (.bv (-b))) := by
  intro ρ _
  exact BitVec.sub_eq_add_neg _ _

theorem add_ite_left {n w : Nat} (c : Target n .bool) (x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.add (.ite c x y) z)
      (.ite c (.add x z) (.add y z)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem add_ite_right {n w : Nat} (c : Target n .bool) (x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.add x (.ite c y z))
      (.ite c (.add x y) (.add x z)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem sub_ite_left {n w : Nat} (c : Target n .bool) (x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.sub (.ite c x y) z)
      (.ite c (.sub x z) (.sub y z)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem sub_ite_right {n w : Nat} (c : Target n .bool) (x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.sub x (.ite c y z))
      (.ite c (.sub x y) (.sub x z)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem sub_ite_common_base {n w : Nat} (c : Target n .bool)
    (b x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.sub (.ite c (.add b x) (.add b y)) (.add b z))
      (.ite c (.sub x z) (.sub y z)) := by
  intro ρ _
  cases hc : c.eval ρ <;>
    simp [Target.eval, hc, SeaM.Pointer.address_add_sub_cancel]

theorem sub_common_base_ite {n w : Nat} (c : Target n .bool)
    (b x y z : Target n (.bv w)) :
    Equiv (fun _ => True) (.sub (.add b x) (.ite c (.add b y) (.add b z)))
      (.ite c (.sub x y) (.sub x z)) := by
  intro ρ _
  cases hc : c.eval ρ <;>
    simp [Target.eval, hc, SeaM.Pointer.address_add_sub_cancel]

/-- The four production literal decisions are the four Boolean pairs here. -/
theorem eq_ite_literals {n w : Nat} (c : Target n .bool) (t e v : BitVec w) :
    Equiv (fun _ => True) (.eq (.ite c (.bv t) (.bv e)) (.bv v))
      (.ite c (.bool (t == v)) (.bool (e == v))) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolean_ite_true_false {n : Nat} (c : Target n .bool) :
    Equiv (fun _ => True) (.ite c (.bool true) (.bool false)) c := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem ite_equal_branches {n : Nat} {s : Ty} (c : Target n .bool) (x : Target n s) :
    Equiv (fun _ => True) (.ite c x x) x := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

/-- The planted sub.const sign error is not an identity even at width eight. -/
theorem sub_literal_sign_matters :
    ¬ (∀ (a b : BitVec 8), a-b = a+b) := by
  intro h
  have he := h 0 1
  exact absurd he (by decide)

end SeaM.Target
