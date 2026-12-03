-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Report

/-! Controls for the static out-of-object report
(`SeaM.Core.Report`, sea-mlir 19a433a `SeaOpSem::classifyOutOfObject`).

Each control is a concrete static access list with a concrete execution of
it. The report is computed by the model (`decide`); the premise violation is
checked on the execution. Each of (1) to (4) is a definite premise violation
that the report of sea-mlir 5d4c546 missed or attributed to the wrong
premise. At 19a433a the report names A-NOWRAP for (1), pairs the accesses of
(2) and names A-NULL for (4); (3) is still not reported, and (5) shows that
the A-NOWRAP test reads only the start of an access. -/
namespace SeaM.ReportExamples

open SeaM.Premises SeaM.Report

/-! ## (1) A wrapping access lands in a gap: the report says "A-INB only"

n = 8, object 0 at 16 of size 16. A store at numeral offset 224 (the
signed offset -32): address 240, no object there. The report classifies it
`gap`, whose warning at sea-mlir 5d4c546 said the access keeps A-SEP and
A-NULL and breaks only A-INB. But 16 + (-32) < 0: A-NOWRAP fails, in the
integer reading of `SeaM.Premises.ANoWrap` and in the header's (signed
`n`-bit offset). At 19a433a the warning names A-NOWRAP. -/

def wrapP : Placement := ⟨fun p => if p = 0 then ⟨16, 16⟩ else ⟨0, 0⟩, [0]⟩
def wrapL : List SAccess := [⟨[⟨0, some 224⟩], some 1, true⟩]

theorem wrap_report : report 8 wrapP wrapL = [.gap] := by decide

theorem wrap_names_nowrap : named 8 wrapP wrapL = ["A-NOWRAP"] := by decide

def wrapX : Access 8 := exec 8 wrapP ⟨[⟨0, some 224⟩], some 1, true⟩ ⟨0, some 224⟩ (-32) 1

theorem wrap_decomposed : Decomposed (registry 8 wrapP) wrapX := exec_decomposed ..

theorem wrap_not_ANoWrap : ¬ ANoWrap (registry 8 wrapP) (fun a => a = wrapX) := by
  intro h
  have := (h wrapX rfl (by decide)).1
  revert this
  decide

/-! ## (2) `gap` with a shared cell: the other access is an ite with one leaf outside

n = 8. Object 0 at 16 (size 8), object 1 at 32 (size 8), gap [24, 32). A
store through 0 at offset 12 (cell 28): flagged, `gap`. A load at
`ite(c, obj1 - 4, obj1)`: one leaf in bounds, so the load is not flagged and
was not paired at sea-mlir 5d4c546. For c true the load reads cell 28
through provenance 1: A-SEP fails, while that report said the gap access
keeps A-SEP (sea-vc: wrong unsat with the `gap` warning). At 19a433a the
pairwise step pairs the store with the load's leaf outside its object
(`definiteGapSpans`): the store lands `shared`. -/

def gsP : Placement := ⟨fun p => if p = 0 then ⟨16, 8⟩ else ⟨32, 8⟩, [0, 1]⟩
def gsStore : SAccess := ⟨[⟨0, some 12⟩], some 1, true⟩
def gsLoad : SAccess := ⟨[⟨1, some 252⟩, ⟨1, some 0⟩], some 1, false⟩
def gsL : List SAccess := [gsStore, gsLoad]

theorem gs_report : report 8 gsP gsL = [.shared] := by decide

def gsW : Access 8 := exec 8 gsP gsStore ⟨0, some 12⟩ 12 1
def gsR : Access 8 := exec 8 gsP gsLoad ⟨1, some 252⟩ (-4) 1
def gsS : AccessSet 8 := fun a => a = gsW ∨ a = gsR

theorem gs_decomposed : DecomposedSet (registry 8 gsP) gsS := by
  rintro a (rfl | rfl) <;> exact exec_decomposed ..

theorem gs_not_ASep : ¬ ASep gsS := by
  intro h
  exact h gsW gsR (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) 28
    ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩

/-! ## (3) Every execution breaks A-SEP, and nothing is reported

n = 8. Object 0 at 16 (size 8), object 1 at 24 (size 8): adjacent. A store at
`ite(c, obj0 + 8, obj0)`, a load at `ite(c, obj1, obj1 - 8)`. Neither access
is flagged (each has an in-bounds leaf), so the report is empty. For either
value of c the two accesses touch one cell through two provenances (24 for
c true, 16 for c false). So "no report" does not mean "the premises can
hold": the static check is per access, the violation is per pair. (sea-vc:
unsat, no warning; `--seam-check` calls the firing's premise vacuous.) -/

def evP : Placement := ⟨fun p => if p = 0 then ⟨16, 8⟩ else ⟨24, 8⟩, [0, 1]⟩
def evStore : SAccess := ⟨[⟨0, some 8⟩, ⟨0, some 0⟩], some 1, true⟩
def evLoad : SAccess := ⟨[⟨1, some 0⟩, ⟨1, some 248⟩], some 1, false⟩
def evL : List SAccess := [evStore, evLoad]

theorem ev_report : report 8 evP evL = [] := by decide

/-- The execution for the shared condition `c`. -/
def evS (c : Bool) : AccessSet 8 := fun a =>
  a = (if c then exec 8 evP evStore ⟨0, some 8⟩ 8 1 else exec 8 evP evStore ⟨0, some 0⟩ 0 1) ∨
  a = (if c then exec 8 evP evLoad ⟨1, some 0⟩ 0 1 else exec 8 evP evLoad ⟨1, some 248⟩ (-8) 1)

theorem ev_decomposed (c : Bool) : DecomposedSet (registry 8 evP) (evS c) := by
  cases c <;> rintro a (rfl | rfl) <;> exact exec_decomposed ..

theorem ev_not_ASep (c : Bool) : ¬ ASep (evS c) := by
  intro h
  cases c
  · exact h _ _ (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) 16
      ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
  · exact h _ _ (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) 24
      ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩

/-! ## (4) A definite A-NULL violation is reported as `unknown` (A-SEP)

n = 8. Object 0 is null (base 0, size 0). A load at `null + i`, i symbolic:
flagged (an object smaller than the access), but its span is unknown, so it
lands `unknown`, and the warning of sea-mlir 5d4c546 named A-SEP only.
Every execution of it breaks A-NULL, whatever i is. At 19a433a the warning
also names A-NULL (a leaf through an object of size 0, whatever the class). -/

def nuP : Placement := ⟨fun _ => ⟨0, 0⟩, [0]⟩
def nuLoad : SAccess := ⟨[⟨0, none⟩], some 1, false⟩

theorem nu_report : report 8 nuP [nuLoad] = [.unknown] := by decide

theorem nu_names : named 8 nuP [nuLoad] = ["A-SEP", "A-NULL"] := by decide

theorem nu_not_ANull (i : Int) :
    ¬ ANull (registry 8 nuP) (fun a => a = exec 8 nuP nuLoad ⟨0, none⟩ i 1) := by
  intro h
  have := h _ rfl rfl
  simp [exec] at this

/-! ## (5) A span that ends past the address space is not named

n = 8, object 0 at 240 of size 8. An 8-byte store at offset 12: it starts at
252, inside the address space, and ends at 260. It is flagged and lands
`gap`; the A-NOWRAP test of `outOfObjectSpans` reads only the start, so the
warning names nothing. Its span wraps: A-NOWRAP as `SeaM.Premises.ANoWrap`
states it (the whole span) fails. The header's reading (the address in
`[0, 2^n)`) holds. -/

def weP : Placement := ⟨fun _ => ⟨240, 8⟩, [0]⟩
def weStore : SAccess := ⟨[⟨0, some 12⟩], some 8, true⟩

theorem wrapEnd_report : report 8 weP [weStore] = [.gap] := by decide

theorem wrapEnd_names_nothing : named 8 weP [weStore] = [] := by decide

theorem wrapEnd_not_ANoWrap :
    ¬ ANoWrap (registry 8 weP) (fun a => a = exec 8 weP weStore ⟨0, some 12⟩ 12 8) := by
  intro h
  have := (h _ rfl (by decide)).2
  revert this
  decide

/-! ## Controls: the model agrees with sea-mlir's own test

`test/VC/seam/out-of-object-shared.mlir` (sea-mlir 0997b89), at n = 8: two
4-byte objects 16 apart; `a + 8` and `b - 8` are one gap cell. @shared (two
stores and a load through both provenances): every access lands `shared`.
@loads (two loads): no write, so both land `gap`. -/

def ctlP : Placement := ⟨fun p => if p = 0 then ⟨0, 4⟩ else ⟨16, 4⟩, [0, 1]⟩
def ctlSharedL : List SAccess :=
  [⟨[⟨1, some 248⟩], some 1, true⟩, ⟨[⟨0, some 8⟩], some 1, true⟩,
   ⟨[⟨1, some 248⟩], some 1, false⟩]
def ctlLoadsL : List SAccess :=
  [⟨[⟨0, some 8⟩], some 1, false⟩, ⟨[⟨1, some 248⟩], some 1, false⟩]

theorem ctl_shared : report 8 ctlP ctlSharedL = [.shared, .shared, .shared] := by decide
theorem ctl_loads : report 8 ctlP ctlLoadsL = [.gap, .gap] := by decide

end SeaM.ReportExamples
