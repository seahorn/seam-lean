-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.ModelTrail

/-! Examples and negative controls for the elimination of top-level definitions
into the model trail (`SeaM.Boundary.ModelTrail`). -/
namespace SeaMTest.Boundary.ModelTrail
open SeaM SeaM.Boundary

/-- `x` (8-bit constant 0), `y` (8-bit constant 1), `b` (Boolean constant 2),
`h` (4-bit constant 3). -/
abbrev x : Target 8 (.bv 8) := .var (.bv 8) 0
abbrev y : Target 8 (.bv 8) := .var (.bv 8) 1
abbrev b : Target 8 .bool := .var .bool 2
abbrev h : Target 8 (.bv 4) := .var (.bv 4) 3

/-! ## The definition forms (`definitions`, `constParts`) -/

example : defsOf (n := 8) b = some [.bool 2 true] := rfl
example : defsOf (n := 8) (.boolNot b) = some [.bool 2 false] := rfl
example : defsOf (.eq x (.bv 5)) = some [.bv 8 0 5] := by simp [defsOf, numeral?, constParts]
example : defsOf (.eq (.bv 5) x) = some [.bv 8 0 5] := by simp [defsOf, numeral?, constParts]
/-- `concat(h, 0xa) = 0x5a` defines `h := 5`. -/
example : defsOf (n := 8) (.eq (.concat h (.bv (0xa : BitVec 4))) (.bv (0x5a : BitVec 8)))
    = some [.bv 4 3 5] := by simp [defsOf, numeral?, constParts]
/-- A numeral part that differs from the value: not a definition (it is false). -/
example : defsOf (n := 8) (.eq (.concat h (.bv (0xb : BitVec 4))) (.bv (0x5a : BitVec 8)))
    = none := by simp [defsOf, numeral?, constParts]
/-- Two numerals, or no numeral: not a definition. -/
example : defsOf (n := 8) (.eq (.bv (1 : BitVec 8)) (.bv 1)) = none := by simp [defsOf, numeral?]
example : defsOf (.eq x y) = none := by simp [defsOf, numeral?]

/-! ## Two rounds, non-vacuous -/

def Q₀ : List (Target 8 .bool) := [.eq x (.bv 5), .ult x y, b]
def Δ₁ : Trail := [.bv 8 0 5, .bool 2 true]
def Q₁ : List (Target 8 .bool) := [.ult x y].map (Trail.subst ([] ++ Δ₁))

/-- Round 1 drops `x = 5` and `b`, keeps `x < y` as `5 < y`. -/
theorem round₁ : ElimInv Q₀ ([] ++ Δ₁) Q₁ := by
  refine ElimInv.round (kept := [.ult x y]) (dropped := [.eq x (.bv 5), b]) (ElimInv.init Q₀)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp [Q₀] at hc ⊢; rcases hc with rfl | rfl | rfl <;> simp
  · intro c hc; simp at hc; subst hc; simp [Q₀]
  · intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp [Q₀]
  · intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · exact ⟨[.bv 8 0 5], by simp [defsOf, numeral?, constParts],
        by simp [TrailDef.Agrees, Trail.bvVal?, Δ₁]⟩
    · exact ⟨[.bool 2 true], rfl, by simp [TrailDef.Agrees, Trail.boolVal?, Δ₁]⟩
  · intro d hd
    simp [Δ₁] at hd
    rcases hd with rfl | rfl
    · exact ⟨.eq x (.bv 5), by simp, [.bv 8 0 5], by simp [defsOf, numeral?, constParts], by simp⟩
    · exact ⟨b, by simp, _, rfl, by simp⟩

/-- `Q₁` is `5 < y`. -/
example : Q₁ = [.ult (.bv 5) y] := rfl

/-- Round 2 finds no definition: nothing is dropped, the trail is unchanged. -/
theorem round₂ : ElimInv Q₀ (([] ++ Δ₁) ++ []) (Q₁.map (Trail.subst (([] ++ Δ₁) ++ []))) :=
  ElimInv.round (dropped := []) round₁ (fun c hc => Or.inl hc) (fun _ h => h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)

/-- The result is satisfiable (`y = 6`), so the original is. -/
example : ∃ ρ : Env 8, Conj.Holds ρ Q₀ := by
  refine round₂.sat_iff.mpr ⟨fun | .bv _, _ => 6 | .bool, _ => false | .memory, _ => fun _ => 0, ?_⟩
  intro c hc
  simp [Q₁, Δ₁, Trail.subst, Target.substVars, Trail.substVar, Trail.bvVal?] at hc
  subst hc
  decide

/-! ## Negative controls -/

/-- **Control (a trail entry no dropped conjunct makes)**: `b := true` with
`not b` kept. The original is satisfiable, the result `not true` is not. -/
theorem uncovered_entry :
    ¬ ElimInv [.boolNot b] [.bool 2 true] ([.boolNot b].map (Trail.subst [.bool 2 true])) := by
  intro hinv
  have hsat : ∃ ρ : Env 8, Conj.Holds ρ [.boolNot b] :=
    ⟨fun | .bool, _ => false | .bv _, _ => 0 | .memory, _ => fun _ => 0,
     by intro c hc; simp at hc; subst hc; rfl⟩
  obtain ⟨ρ, hρ⟩ := hinv.sat_iff.mp hsat
  have := hρ _ List.mem_cons_self
  simp [Trail.subst, Target.substVars, Trail.substVar, Trail.boolVal?, Target.eval] at this

/-- **Control (a dropped definition that disagrees with the trail)**: `x = 1`
dropped with `x := 2`. The result is empty, and its extension sets `x` to 2:
not a model of the original. -/
theorem disagreeing_entry : ¬ ElimInv [.eq x (.bv 1)] [.bv 8 0 2] [] := by
  intro hinv
  have := hinv.extend_models (fun | .bool, _ => false | .bv _, _ => 0 | .memory, _ => fun _ => 0)
    (by simp [Conj.Holds]) _ List.mem_cons_self
  revert this
  decide

/-- **Control (a kept conjunct not substituted)**: `x = 1 ∧ x = 2` is
unsatisfiable; dropping `x = 1` and keeping `x = 2` as it is gives a satisfiable
query. The C++ keeps the conflicting definition and substitutes it to false. -/
theorem unsubstituted_kept : ¬ ElimInv [.eq x (.bv 1), .eq x (.bv 2)] [.bv 8 0 1] [.eq x (.bv 2)] := by
  intro hinv
  obtain ⟨ρ, hρ⟩ := hinv.sat_iff.mpr
    ⟨fun | .bv _, _ => 2 | .bool, _ => false | .memory, _ => fun _ => 0,
     by intro c hc; simp at hc; subst hc; decide⟩
  have h1 := hρ _ List.mem_cons_self
  have h2 := hρ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [Target.eval, beq_iff_eq] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **The C++ conflicting redefinition (positive)**: from `x = 1 ∧ x = 2`, a
round that drops `x = 1` with `x := 1` and keeps `x = 2` is a valid round
(`FoldTopEqs.cpp:309-321` at sea-mlir a8ea692). The kept conjunct is substituted to `1 = 2`, which
is false, so the result is unsatisfiable, as the original is. -/
theorem conflicting_redefinition :
    ElimInv [.eq x (.bv 1), .eq x (.bv 2)] ([] ++ [.bv 8 0 1])
      ([.eq x (.bv 2)].map (Trail.subst ([] ++ [.bv 8 0 1]))) := by
  refine ElimInv.round (kept := [.eq x (.bv 2)]) (dropped := [.eq x (.bv 1)])
    (ElimInv.init _) ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp
  · intro c hc; simp at hc; subst hc; simp
  · intro c hc; simp at hc; subst hc; simp
  · intro c hc
    simp at hc; subst hc
    exact ⟨[.bv 8 0 1], by simp [defsOf, numeral?, constParts],
      by simp [TrailDef.Agrees, Trail.bvVal?]⟩
  · intro d hd
    simp at hd; subst hd
    exact ⟨.eq x (.bv 1), by simp, [.bv 8 0 1], by simp [defsOf, numeral?, constParts], by simp⟩

/-- The kept conjunct `x = 2` becomes `1 = 2`. -/
example : [.eq x (.bv 2)].map (Trail.subst ([] ++ [.bv 8 0 1]))
    = [.eq (.bv (1 : BitVec 8)) (.bv 2)] := rfl

end SeaMTest.Boundary.ModelTrail
