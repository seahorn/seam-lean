-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Linear

/-! Logical expansion of OFFSET. Product normalization and sum ordering are
separate equality certificates, not trusted behavior of the C++ builder. -/
namespace SeaM.Pointer

/-- Expand signed strides into width-n multiplication, preserving input order. -/
def Indices.flat {n : Nat} : Indices n → Term n (.bv n)
  | .nil => .bv 0
  | .cons x stride xs => .add (.mul x (.bv (BitVec.ofInt n stride))) xs.flat

theorem Indices.flat_eval {n : Nat} (xs : Indices n) (ρ : Environment n) :
    xs.flat.eval ρ = xs.eval ρ := by
  cases xs with
  | nil => rfl
  | cons x stride xs => simp [flat, Term.eval, Indices.eval, flat_eval xs ρ]
termination_by xs

/-- Combine c and K as integers, then reduce their sum modulo the width. -/
def offsetFlat {n : Nat} (xs : Indices n) (c k : Int) : Term n (.bv n) :=
  .add xs.flat (.bv (BitVec.ofInt n (c+k)))

theorem Term.offset_flat {n : Nat} (xs : Indices n) (c k : Int) :
    Term.ObsEquiv (fun _ => True) (.offset xs c k) (offsetFlat xs c k) := by
  intro ρ _
  simp [observe, Term.eval, offsetFlat, Indices.flat_eval, BitVec.ofInt_add, BitVec.add_assoc]

/-- Compiler transport includes indices that depend on memory reads. -/
theorem offset_flat_compiled {n : Nat} (xs : Indices n) (c k : Int)
    (original flat : Target n (.bv n))
    (ho : (Term.offset xs c k).erase.compileObservation = some original)
    (hf : (offsetFlat xs c k).erase.compileObservation = some flat)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    original.eval σ = flat.eval σ :=
  (Term.offset_flat xs c k).compiled original flat ho hf ρ σ hρ trivial

/-- The endpoint is the translated production result; normalization must be
proved independently, including product rewrites and any term permutation. -/
theorem offset_normalized_compiled {n : Nat} {P : Env n → Prop}
    (xs : Indices n) (c k : Int) (original flat result : Target n (.bv n))
    (ho : (Term.offset xs c k).erase.compileObservation = some original)
    (hf : (offsetFlat xs c k).erase.compileObservation = some flat)
    (hn : Target.Equiv P flat result)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (hp : P σ) :
    original.eval σ = result.eval σ :=
  (offset_flat_compiled xs c k original flat ho hf ρ σ hρ).trans (hn σ hp)

/-- Empty indices are a mathematical case, not a production OFFSET constructor. -/
theorem Term.offset_empty {n : Nat} (c k : Int) :
    Term.ObsEquiv (fun _ => True) (.offset (.nil : Indices n) c k)
      (.bv (BitVec.ofInt n (c+k))) := by
  intro ρ _
  simp [observe, Term.eval, Indices.eval, BitVec.ofInt_add]

/-- A negative stride and negative K remain modular, with no no-wrap premise.
The mathematical c=260 has production residue c=4 at width eight. -/
theorem offset_signed_example (x : Term 8 (.bv 8)) :
    Term.ObsEquiv (fun _ => True) (.offset (.cons x (-2) .nil) 260 (-5))
      (.add (.mul x (.bv 254)) (.bv 255)) := by
  intro ρ _
  have h := Term.offset_flat (.cons x (-2) .nil) 260 (-5) ρ trivial
  simpa [offsetFlat, Indices.flat, observe, Term.eval] using h

/-- In the example, reading the stride as +2 changes the address. -/
theorem offset_stride_sign_control :
    ((3 : BitVec 8) * 254 + 255) ≠ ((3 : BitVec 8) * 2 + 255) := by decide

end SeaM.Pointer
