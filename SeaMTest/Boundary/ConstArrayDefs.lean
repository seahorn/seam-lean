-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.ConstArrayDefs

/-! Examples and negative controls for the const-array definitions of the
Yices/Bitwuzla backends (`SeaM.Boundary.ConstArrayDefs`). -/
namespace SeaMTest.Boundary.ConstArrayDefs
open SeaM SeaM.Boundary SeaM.Boundary.ConstArrayDefs

/-- The kept conjunct: `select(a, 0) = 0`, `a` = memory constant 0. -/
def body : Target 8 .bool := .eq (.select (.var .memory 0) (.bv 0)) (.bv 0)

def q : Query 8 := ⟨body, []⟩

/-- Two edges into the join of `a` whose guards both hold (`true`), with
different const-arrays: the original query says `a = const 0 ∧ a = const 1`. -/
def E : List (Edge 8) := [(.bool true, .constMem (.bv 0)), (.bool true, .constMem (.bv 1))]

/-- One inlining with tail constant 1 (fresh, and `a` not in the definition). -/
def h : Lowers (withEdges q 0 E) (q.substMem 0 (joinDef E 1)) :=
  .step q 0 1 E ⟨by decide, rfl, rfl⟩ rfl (.done _)

def ρ0 : Env 8
  | .memory, _ => fun _ => 0
  | .bool, _ => false
  | .bv _, _ => 0

/-- The original query is unsat. -/
theorem orig_unsat : ¬ (withEdges q 0 E).Sat := by
  rintro ⟨ρ, -, he⟩
  have h0 := he ⟨.bool true, .var .memory 0, .constMem (.bv 0)⟩ (by simp [withEdges, E]) rfl
  have h1 := he ⟨.bool true, .var .memory 0, .constMem (.bv 1)⟩ (by simp [withEdges, E]) rfl
  have := congrFun (h0.symm.trans h1) 0
  simp [Target.eval] at this

/-- **Negative control (spurious sat)**: with two guards true, the inlined query
is sat although the original is unsat; sat without `joinsExclusive` is unsound. -/
theorem spurious_sat : (q.substMem 0 (joinDef E 1)).Holds ρ0 ∧ ¬ (withEdges q 0 E).Sat :=
  ⟨⟨rfl, by simp [q, Query.substMem]⟩, orig_unsat⟩

/-- ... and the check rejects that model (`check_fails_of_unsat`). -/
example : ¬ h.Checked ρ0 :=
  check_fails_of_unsat h orig_unsat ρ0 spurious_sat.1

/-- Exclusive guards `c` / `¬c`: the check passes in every model. -/
def c : Target 8 .bool := .var .bool 0

example (ρ : Env 8) :
    Exclusive ρ [(c, .constMem (.bv 0)), (.boolNot c, .constMem (.bv 1))] := by
  cases hc : c.eval ρ <;> simp [Exclusive, List.filter, Target.eval, hc]

end SeaMTest.Boundary.ConstArrayDefs
