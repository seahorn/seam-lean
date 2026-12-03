-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.AckermannAnalyze

/-! Examples and negative controls for `analyze` (`SeaM.Boundary.AckermannAnalyze`). -/
namespace SeaMTest.Boundary.AckermannAnalyze
open SeaM SeaM.Boundary SeaM.Boundary.AckermannAnalyze

def A : Target 8 .memory := .var .memory 0
def x : Target 8 (.bv 8) := .var (.bv 8) 0

/-- `select(A, select(A, x) ++ …)`-style nesting: every use is a select array. -/
example : bad 0 (.eq (.select A (.cast (by rfl) (.select A x))) (.bv 5) : Target 8 .bool) = false := by
  decide

/-- A store over `A`, an ite of `A`, `A` in a const-array value: kept. -/
example : bad 0 (.eq (.select (.store A x (.bv 1)) x) (.bv 1) : Target 8 .bool) = true := by decide
example : bad 0 (.eq (.select (.ite (.bool true) A A) x) (.bv 1) : Target 8 .bool) = true := by
  decide

def ρ0 : Env 8
  | .memory, _ => fun _ => 0
  | .bool, _ => false
  | .bv _, _ => 0

/-- `select(ite(true, A, A), 0) = 5`: `A` is not used as a select array. -/
def t : Target 8 .bool := .eq (.select (.ite (.bool true) A A) (.bv 0)) (.bv 5)

/-- **Negative control**: without `analyze`'s check the query depends on the
lowered array other than through its reads (it has none): the arrays `α`
(all 5) give the original query a different meaning from the lowered one,
which still reads the solver's `A` (all 0). `eval_updLow_of_solution` fails. -/
theorem shape_needs_analyze :
    bad 0 t = true ∧ reads (fun _ => true) t = [] ∧
    t.eval (updLow ρ0 (fun _ => true) (fun _ _ => 5)) ≠
      lowEval (fun _ => true) ρ0 (fun _ _ => 0) t := by
  refine ⟨by decide, by decide, ?_⟩
  decide

end SeaMTest.Boundary.AckermannAnalyze
