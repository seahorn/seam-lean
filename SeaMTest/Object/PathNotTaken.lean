-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Recover

/-! Controls for `SeaM.Object`: the path not taken.

n = 8. Objects `a` (registry index `0`, base 16, size 4) and `b` (index `1`,
base 20, size 4): `b = a + 4`. Pointer variable `0` is `obj.a`, `1` is
`obj.b`. The program

    if (i < 4) store(a + i, 7)
    x = load(b)

after ROW over the memory ite gives `G = ite(i < 4, T, select(m0, b))` with
`T = select(store(m0, a + i, 7), b)`. In the execution `ρ0` with `i = 4` and
`m0` all zero, the store is not executed; the only executed access is the
load of `b`, in bounds; the layout is disjoint and nothing wraps.

* `T` alone: the flat semantics gives `7` (`a + 4` is `b`'s address), the
  object semantics gives `0` (cell `(a, 20)` is not cell `(b, 20)`), and
  `Agree` fails: the store is reached in `T` and leaves `a`.
* Under the ite: `Agree` holds (the store is on the branch not taken), and
  the two semantics agree, as the bridge says.
* The ROW expansion `Trow = ite(unitOverlap(a + i, b), 7, select(m0, b))`
  of `T` (`Term.row`) equals `T` in the object semantics (`row_O`):
  `unitOverlap` is the cell compare, and the cells `(a, 20)` and `(b, 20)`
  differ. Read as address equality (`ptrEq`), the expansion would give `7`
  where `T` gives `0`. `Agree` fails for `Trow`: the operand `a + i` of the
  compare is reached and leaves `a`.
* A pointer built from an integer has no provenance: the store through
  `from_int(to_int(a) + 4)` uses the owner cell `(b, 20)`, although
  `View.view` reads the conversion through and names `a`. So the read of
  `b` after it sees the stored byte, in both semantics.
* `ptr.load-resolve` needs its side condition: with `p = a + 4` (address 20,
  provenance `a`) and the memory `M = store(m0, b, 7)`, a read at
  `from_bits(to_bits(p))` uses the owner cell `(b, 20)` and gives `7`, a read
  at `p` uses `(a, 20)` and gives `0`; flat, both give `7`. The side
  condition fails: `p` leaves `a`. For `p = a` it holds, and the two reads
  agree (`select_loadResolve_of_inObject`). -/
namespace SeaMTest.Object
open SeaM SeaM.Pointer SeaM.Pointer.View SeaM.Pointer.Object SeaM.Premises

def B0 : Bases := fun x => if x = 0 then some 0 else if x = 1 then some 1 else none

def R0 : Registry 8 := fun k =>
  if k = 0 then ⟨16, 4⟩ else if k = 1 then ⟨20, 4⟩ else ⟨0, 0⟩

/-- `i = 4`, `m0 = 0`, `obj.a = 16`, `obj.b = 20`. -/
def ρ0 : Environment 8
  | .ptr, name => if name = 0 then fromRaw 16 else fromRaw 20
  | .memory, _ => fun _ => 0
  | .bv bits, _ => BitVec.ofNat bits 4
  | .bool, _ => false

/-- The owner map of the layout: `a` on 16..19, `b` on 20..23, gap elsewhere. -/
def own0 (A : Address 8) : Key :=
  if 16 ≤ A.toNat ∧ A.toNat < 20 then some 0
  else if 20 ≤ A.toNat ∧ A.toNat < 24 then some 1 else none

/-- `a + i`: a node over `obj.a`. -/
def aPlusI : Term 8 .ptr := .index (.var .ptr 0) (.cons (.var (.bv 8) 1) 1 .nil) 0 0 .plain

def T : Term 8 (.bv 8) := .select (.store (.var .memory 0) aPlusI (.bv 7)) (.var .ptr 1)

def G : Term 8 (.bv 8) :=
  .ite (.ult (.var (.bv 8) 1) (.bv 4)) T (.select (.var .memory 0) (.var .ptr 1))

theorem registered0 : ∀ k, Registered B0 k → k = 0 ∨ k = 1 := by
  rintro k ⟨name, h⟩
  unfold B0 at h
  split at h
  · cases h; exact Or.inl rfl
  · split at h
    · cases h; exact Or.inr rfl
    · cases h

/-- The layout is disjoint. -/
theorem layout0 : LayoutDisjoint B0 R0 := by
  intro k k' hk hk' hne A h h'
  rcases registered0 k hk with rfl | rfl <;> rcases registered0 k' hk' with rfl | rfl
  · exact hne rfl
  · simp only [R0, Obj.contains, distance] at h h'
    revert A; decide
  · simp only [R0, Obj.contains, distance] at h h'
    revert A; decide
  · exact hne rfl

/-- `own0` owns the registered objects. -/
theorem owns0 : OwnsViews B0 R0 own0 := by
  intro k A hk h
  rcases registered0 k hk with rfl | rfl
  · simp only [R0, Obj.contains, distance] at h
    revert A; decide
  · simp only [R0, Obj.contains, distance] at h
    revert A; decide

/-- Flat: the read of `b` hits the store at `a + 4`. -/
theorem T_flat : T.eval ρ0 = 7 := by decide

/-- Object: the store wrote cell `(a, 20)`, the read is of cell `(b, 20)`. -/
theorem T_object : evalO B0 own0 (EnvO.lift ρ0) T = 0 := by decide

/-- The two semantics differ on `T` alone. -/
theorem T_differ : projO own0 (.bv 8) (evalO B0 own0 (EnvO.lift ρ0) T) ≠ T.eval ρ0 := by
  simp only [projO, T_flat, T_object]; decide

/-- `Agree` fails for `T`: its store is reached and leaves object `a`. -/
theorem T_not_agree : ¬ Agree B0 R0 ρ0 T := by
  simp only [T, Agree, InObject]
  intro h
  have := h.1.2.2.2 0 (by simp [aPlusI, provAt, sel, provO, B0])
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- `Agree` holds for the ite: the store is on the branch not taken, and the
read of `b` is in `b`. -/
theorem G_agree : Agree B0 R0 ρ0 G := by
  have hc : (Term.ult (.var (.bv 8) 1) (.bv 4) : Term 8 .bool).eval ρ0 = false := by decide
  simp only [G, Agree, hc, Bool.false_eq_true, ↓reduceIte, InObject, true_and]
  intro w hw
  simp [provAt, sel, provO, B0] at hw
  subst hw
  simp only [R0, Obj.contains, distance]
  decide

/-- On the ite the two semantics agree, by the bridge. -/
theorem G_bridge : evalO B0 own0 (EnvO.lift ρ0) G = G.eval ρ0 :=
  bridge_lift owns0 ρ0 G G_agree

/-- Both are `0`, the initial byte of `b`. -/
example : G.eval ρ0 = 0 := by decide
example : evalO B0 own0 (EnvO.lift ρ0) G = 0 := by decide

/-- The ROW expansion of `T`. -/
def Trow : Term 8 (.bv 8) :=
  .ite (.unitOverlap aPlusI (.var .ptr 1)) (.bv 7) (.select (.var .memory 0) (.var .ptr 1))

/-- `T` equals its ROW expansion in the object semantics: the cell compare of
`(a, 20)` and `(b, 20)` is false, and both read `0`. -/
theorem T_row_object : evalO B0 own0 (EnvO.lift ρ0) T = evalO B0 own0 (EnvO.lift ρ0) Trow :=
  row_O B0 own0 (EnvO.lift ρ0) _ _ _ _

example : evalO B0 own0 (EnvO.lift ρ0) Trow = 0 := by decide

/-- `Agree` fails for `Trow`: the compare's operand `a + i` is reached and
leaves object `a`. -/
theorem Trow_not_agree : ¬ Agree B0 R0 ρ0 Trow := by
  simp only [Trow, Agree, InObject]
  intro h
  have := h.1.2.2.1 0 (by simp [aPlusI, provAt, sel, provO, B0])
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- The ROW expansion with the address-equality reading of the compare
(`ptrEq`, flat in both semantics). -/
def TrowFlat : Term 8 (.bv 8) :=
  .ite (.ptrEq aPlusI (.var .ptr 1)) (.bv 7) (.select (.var .memory 0) (.var .ptr 1))

/-- ROW with the address-equality compare is not an equality of the object
semantics: `T` reads `0`, the flat-compare expansion `7`. -/
theorem row_flat_compare_not_object :
    evalO B0 own0 (EnvO.lift ρ0) T ≠ evalO B0 own0 (EnvO.lift ρ0) TrowFlat := by decide

/-! ### A pointer built from an integer -/

/-- `from_int(to_int(a) + 4)`: address 20, no provenance. -/
def p4 : Term 8 .ptr := .fromInt (.add (.toInt (.var .ptr 0)) (.bv 4))

/-- `View.view` reads the conversion through: it names object `a`. -/
theorem p4_view : (view B0 p4).map PView.prov = some 0 := by
  simp [p4, view, mentionsBase, B0, PView.addRight]

/-- The object semantics gives `p4` no provenance; its access uses the owner
cell, which is `b`'s, not `a`'s. -/
theorem p4_key : keyO own0 (evalO B0 own0 (EnvO.lift ρ0) p4) = some 1 := by decide

/-- A store through `p4`, then the read of `b`. -/
def U : Term 8 (.bv 8) := .select (.store (.var .memory 0) p4 (.bv 7)) (.var .ptr 1)

/-- Object: the store wrote the owner cell `(b, 20)`, which the read of `b`
reads. (Keyed by `a`, the view `View.view` gives, it would read `0`.) -/
theorem U_object : evalO B0 own0 (EnvO.lift ρ0) U = 7 := by decide

theorem U_flat : U.eval ρ0 = 7 := by decide

/-- `Agree` holds for `U`: the store through `p4` has no provenance and
imposes nothing; the read of `b` is in `b`. -/
theorem U_agree : Agree B0 R0 ρ0 U := by
  simp only [U, p4, Agree, true_and, and_true]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp [provAt, sel, provO] at hk
  · intro w hw
    simp [provAt, sel, provO, B0] at hw
    subst hw
    simp only [R0, Obj.contains, distance]
    decide

theorem U_bridge : evalO B0 own0 (EnvO.lift ρ0) U = U.eval ρ0 :=
  bridge_lift owns0 ρ0 U U_agree

/-! ### `ptr.load-resolve` outside the object -/

/-- `a + 4`: address 20 (`b`'s base), provenance `a`. -/
def a4 : Term 8 .ptr := .index (.var .ptr 0) .nil 4 0 .plain

/-- `store(m0, b, 7)`: writes cell `(b, 20)`. -/
def Mb : Term 8 .memory := .store (.var .memory 0) (.var .ptr 1) (.bv 7)

/-- The keys differ: `a4` keeps provenance `a`, the resolved-from bits take
the owner of address 20, `b`. -/
theorem a4_keys : keyO own0 (evalO B0 own0 (EnvO.lift ρ0) a4) = some 0 ∧
    keyO own0 (evalO B0 own0 (EnvO.lift ρ0) (.fromBits (.toBits a4))) = some 1 := by decide

/-- A read at `from_bits(to_bits(a + 4))` reads cell `(b, 20)`: `7`. -/
theorem a4_bits_object :
    evalO B0 own0 (EnvO.lift ρ0) (.select Mb (.fromBits (.toBits a4))) = 7 := by decide

/-- A read at `a + 4` reads cell `(a, 20)`: `0`. -/
theorem a4_object : evalO B0 own0 (EnvO.lift ρ0) (.select Mb a4) = 0 := by decide

/-- So `ptr.load-resolve` is not an equality of the object semantics here. -/
theorem a4_loadResolve_differ :
    evalO B0 own0 (EnvO.lift ρ0) (.select Mb (.fromBits (.toBits a4))) ≠
      evalO B0 own0 (EnvO.lift ρ0) (.select Mb a4) := by
  rw [a4_bits_object, a4_object]; decide

/-- Flat, the two reads agree (`Term.load_resolve`): both give `7`. -/
example : (Term.select Mb (.fromBits (.toBits a4))).eval ρ0 = 7 ∧
    (Term.select Mb a4).eval ρ0 = 7 := by decide

/-- The side condition of `keyO_loadResolve` fails: `a + 4` has provenance
`a`, and `own0` maps its address to `b`. -/
theorem a4_not_cell : ¬ ∀ k, (evalO B0 own0 (EnvO.lift ρ0) a4).2 = some k →
    own0 (evalO B0 own0 (EnvO.lift ρ0) a4).1.addr = some k := by
  intro h
  have := h 0 (by decide)
  revert this; decide

/-- `a + 4` is not in object `a`. -/
theorem a4_not_inObject : ¬ InObject B0 R0 ρ0 a4 := by
  intro h
  have := h 0 (by simp [a4, provAt, sel, provO, B0])
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- For `a` itself the side condition holds, and the two reads agree. -/
theorem a_loadResolve :
    evalO B0 own0 (EnvO.lift ρ0) (.select Mb (.fromBits (.toBits (.var .ptr 0)))) =
      evalO B0 own0 (EnvO.lift ρ0) (.select Mb (.var .ptr 0)) := by
  refine select_loadResolve_of_inObject (R := R0) owns0 (EnvO.lift ρ0) (fun _ => rfl) Mb
    (.var .ptr 0) trivial ?_
  intro k hk
  simp [provAt, sel, provO, B0] at hk
  subst hk
  simp only [EnvO.lift, R0, Obj.contains, distance]
  decide

end SeaMTest.Object
