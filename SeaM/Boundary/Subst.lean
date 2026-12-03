-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Syntax

/-! # Memory constants of target terms: occurrence, update, substitution

The solver-boundary encodings that act on array constants (the const-array
definitions of the Yices/Bitwuzla backends, the Ackermann analysis) need three
operations on `Target` terms: whether a memory constant occurs (`mentions`),
an environment with one memory constant changed (`updMem`), and the
substitution of a memory term for a memory constant (`substMem`). The
substitution lemma `eval_substMem` is the semantic content of `expr::replace`
on a constant. -/
namespace SeaM.Boundary

variable {n : Nat}

/-- `ρ` with memory constant `a` set to `m`. -/
def updMem (ρ : Env n) (a : Nat) (m : Memory n) : Env n
  | .memory, b => if b = a then m else ρ .memory b
  | .bool, b => ρ .bool b
  | .bv w, b => ρ (.bv w) b

@[simp] theorem updMem_self (ρ : Env n) (a : Nat) (m : Memory n) :
    updMem ρ a m .memory a = m := by simp [updMem]

theorem updMem_ne (ρ : Env n) (a b : Nat) (m : Memory n) (h : b ≠ a) :
    updMem ρ a m .memory b = ρ .memory b := by simp [updMem, h]

@[simp] theorem updMem_same (ρ : Env n) (a : Nat) : updMem ρ a (ρ .memory a) = ρ := by
  funext s b
  cases s <;> simp only [updMem]
  split <;> simp_all

theorem updMem_updMem (ρ : Env n) (a : Nat) (m m' : Memory n) :
    updMem (updMem ρ a m) a m' = updMem ρ a m' := by
  funext s b
  cases s <;> simp only [updMem]
  split <;> simp_all

def isMem : Ty → Bool
  | .memory => true
  | _ => false

/-- Memory constant `a` occurs in `t` (`expr::contains` on the constant). -/
def _root_.SeaM.Target.mentions (a : Nat) : {s : Ty} → Target n s → Bool
  | _, .var s b => isMem s && b == a
  | _, .bool _ => false
  | _, .bv _ => false
  | _, .ite c t e => c.mentions a || t.mentions a || e.mentions a
  | _, .eq x y => x.mentions a || y.mentions a
  | _, .ne x y => x.mentions a || y.mentions a
  | _, .boolNe x y => x.mentions a || y.mentions a
  | _, .boolNot x => x.mentions a
  | _, .boolAnd x y => x.mentions a || y.mentions a
  | _, .boolOr x y => x.mentions a || y.mentions a
  | _, .boolImpl x y => x.mentions a || y.mentions a
  | _, .boolEq x y => x.mentions a || y.mentions a
  | _, .ult x y => x.mentions a || y.mentions a
  | _, .add x y => x.mentions a || y.mentions a
  | _, .sub x y => x.mentions a || y.mentions a
  | _, .mul x y => x.mentions a || y.mentions a
  | _, .bvAnd x y => x.mentions a || y.mentions a
  | _, .bvOr x y => x.mentions a || y.mentions a
  | _, .bvXor x y => x.mentions a || y.mentions a
  | _, .udiv x y => x.mentions a || y.mentions a
  | _, .sdiv x y => x.mentions a || y.mentions a
  | _, .urem x y => x.mentions a || y.mentions a
  | _, .srem x y => x.mentions a || y.mentions a
  | _, .shl x y => x.mentions a || y.mentions a
  | _, .lshr x y => x.mentions a || y.mentions a
  | _, .ashr x y => x.mentions a || y.mentions a
  | _, .sext _ x => x.mentions a
  | _, .zext _ x => x.mentions a
  | _, .ule x y => x.mentions a || y.mentions a
  | _, .ugt x y => x.mentions a || y.mentions a
  | _, .uge x y => x.mentions a || y.mentions a
  | _, .slt x y => x.mentions a || y.mentions a
  | _, .sle x y => x.mentions a || y.mentions a
  | _, .sgt x y => x.mentions a || y.mentions a
  | _, .sge x y => x.mentions a || y.mentions a
  | _, .umulNoOverflow x y => x.mentions a || y.mentions a
  | _, .smulNoOverflow x y => x.mentions a || y.mentions a
  | _, .smulNoUnderflow x y => x.mentions a || y.mentions a
  | _, .extract _ _ x => x.mentions a
  | _, .concat x y => x.mentions a || y.mentions a
  | _, .cast _ x => x.mentions a
  | _, .constMem x => x.mentions a
  | _, .select m i => m.mentions a || i.mentions a
  | _, .store m i v => m.mentions a || i.mentions a || v.mentions a

/-- The variable `b` of sort `s`, with `d` for memory constant `a`. -/
def substVar (a : Nat) (d : Target n .memory) : (s : Ty) → Nat → Target n s
  | .memory, b => if b = a then d else .var .memory b
  | s, b => .var s b

/-- `t` with memory constant `a` replaced by `d` (`expr::replace`). -/
def _root_.SeaM.Target.substMem (a : Nat) (d : Target n .memory) : {s : Ty} → Target n s → Target n s
  | _, .var s b => substVar a d s b
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (Target.substMem a d c) (Target.substMem a d t) (Target.substMem a d e)
  | _, .eq x y => .eq (Target.substMem a d x) (Target.substMem a d y)
  | _, .ne x y => .ne (Target.substMem a d x) (Target.substMem a d y)
  | _, .boolNe x y => .boolNe (Target.substMem a d x) (Target.substMem a d y)
  | _, .boolNot x => .boolNot (Target.substMem a d x)
  | _, .boolAnd x y => .boolAnd (Target.substMem a d x) (Target.substMem a d y)
  | _, .boolOr x y => .boolOr (Target.substMem a d x) (Target.substMem a d y)
  | _, .boolImpl x y => .boolImpl (Target.substMem a d x) (Target.substMem a d y)
  | _, .boolEq x y => .boolEq (Target.substMem a d x) (Target.substMem a d y)
  | _, .ult x y => .ult (Target.substMem a d x) (Target.substMem a d y)
  | _, .add x y => .add (Target.substMem a d x) (Target.substMem a d y)
  | _, .sub x y => .sub (Target.substMem a d x) (Target.substMem a d y)
  | _, .mul x y => .mul (Target.substMem a d x) (Target.substMem a d y)
  | _, .bvAnd x y => .bvAnd (Target.substMem a d x) (Target.substMem a d y)
  | _, .bvOr x y => .bvOr (Target.substMem a d x) (Target.substMem a d y)
  | _, .bvXor x y => .bvXor (Target.substMem a d x) (Target.substMem a d y)
  | _, .udiv x y => .udiv (Target.substMem a d x) (Target.substMem a d y)
  | _, .sdiv x y => .sdiv (Target.substMem a d x) (Target.substMem a d y)
  | _, .urem x y => .urem (Target.substMem a d x) (Target.substMem a d y)
  | _, .srem x y => .srem (Target.substMem a d x) (Target.substMem a d y)
  | _, .shl x y => .shl (Target.substMem a d x) (Target.substMem a d y)
  | _, .lshr x y => .lshr (Target.substMem a d x) (Target.substMem a d y)
  | _, .ashr x y => .ashr (Target.substMem a d x) (Target.substMem a d y)
  | _, .sext k x => .sext k (Target.substMem a d x)
  | _, .zext k x => .zext k (Target.substMem a d x)
  | _, .ule x y => .ule (Target.substMem a d x) (Target.substMem a d y)
  | _, .ugt x y => .ugt (Target.substMem a d x) (Target.substMem a d y)
  | _, .uge x y => .uge (Target.substMem a d x) (Target.substMem a d y)
  | _, .slt x y => .slt (Target.substMem a d x) (Target.substMem a d y)
  | _, .sle x y => .sle (Target.substMem a d x) (Target.substMem a d y)
  | _, .sgt x y => .sgt (Target.substMem a d x) (Target.substMem a d y)
  | _, .sge x y => .sge (Target.substMem a d x) (Target.substMem a d y)
  | _, .umulNoOverflow x y => .umulNoOverflow (Target.substMem a d x) (Target.substMem a d y)
  | _, .smulNoOverflow x y => .smulNoOverflow (Target.substMem a d x) (Target.substMem a d y)
  | _, .smulNoUnderflow x y => .smulNoUnderflow (Target.substMem a d x) (Target.substMem a d y)
  | _, .extract s l x => .extract s l (Target.substMem a d x)
  | _, .concat x y => .concat (Target.substMem a d x) (Target.substMem a d y)
  | _, .cast h x => .cast h (Target.substMem a d x)
  | _, .constMem x => .constMem (Target.substMem a d x)
  | _, .select m i => .select (Target.substMem a d m) (Target.substMem a d i)
  | _, .store m i v => .store (Target.substMem a d m) (Target.substMem a d i) (Target.substMem a d v)

/-- **Substitution lemma**: replacing `a` by `d` is evaluating with `a := ⟦d⟧`. -/
theorem _root_.SeaM.Target.eval_substMem (a : Nat) (d : Target n .memory) (ρ : Env n) {s : Ty}
    (t : Target n s) : (Target.substMem a d t).eval ρ = t.eval (updMem ρ a (d.eval ρ)) := by
  induction t with
  | var s b =>
      cases s <;> simp only [Target.substMem, substVar, Target.eval, updMem]
      split <;> simp [Target.eval]
  | _ => simp_all [Target.substMem, Target.eval]

/-- A constant that does not occur does not matter. -/
theorem _root_.SeaM.Target.eval_updMem_of_not_mentions (a : Nat) (m : Memory n) (ρ : Env n) {s : Ty}
    (t : Target n s) (h : t.mentions a = false) : t.eval (updMem ρ a m) = t.eval ρ := by
  induction t with
  | var s b =>
      cases s <;> simp_all [Target.mentions, isMem, Target.eval, updMem]
  | _ => simp_all [Target.mentions, Target.eval]

/-- Substituting a constant that does not occur is the identity. -/
theorem _root_.SeaM.Target.substMem_of_not_mentions (a : Nat) (d : Target n .memory) {s : Ty}
    (t : Target n s) (h : t.mentions a = false) : (Target.substMem a d t) = t := by
  induction t with
  | var s b =>
      cases s <;> simp_all [Target.mentions, isMem, Target.substMem, substVar]
  | _ => simp_all [Target.mentions, Target.substMem]

/-- After substituting `a` by a term without `a`, `a` does not occur. -/
theorem _root_.SeaM.Target.mentions_substMem_self (a : Nat) (d : Target n .memory)
    (hd : d.mentions a = false) {s : Ty} (t : Target n s) :
    (Target.substMem a d t).mentions a = false := by
  induction t with
  | var s b =>
      cases s <;> simp only [Target.substMem, substVar, Target.mentions, isMem] <;> try rfl
      split
      · exact hd
      · simp_all [Target.mentions, isMem]
  | _ => simp_all [Target.mentions, Target.substMem]

end SeaM.Boundary
