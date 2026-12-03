-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideSpans

namespace SeaM.Pointer

/-- A chain of original K=0 nodes, with each node's promise justified under P.
The accumulated displacement is an integer, never an n-bit folded constant. -/
inductive IndexChain {n : Nat} (P : Environment n → Prop) (root : Term n .ptr) :
    Term n .ptr → (Environment n → Int) → Prop where
  | root : IndexChain P root root (fun _ => 0)
  | step {p delta} (xs : Indices n) (c : Int) (f : IndexFlag)
      (tail : IndexChain P root p delta)
      (promise : ∀ ρ, P ρ → IndexPromise p xs c f ρ) :
      IndexChain P root (.index p xs c 0 f)
        (fun ρ => delta ρ + (xs.integerSum f ρ + c))

/-- Every node contributes its exact integer offset. -/
theorem IndexChain.exact_address {n : Nat} {P : Environment n → Prop}
    {root p : Term n .ptr} {delta : Environment n → Int}
    (h : IndexChain P root p delta) (ρ : Environment n) (hp : P ρ) :
    ((p.eval ρ).addr.toNat : Int) = (root.eval ρ).addr.toNat + delta ρ := by
  induction h with
  | root => simp
  | step xs c f tail promise ih =>
      have he := (promise ρ hp).address_exact
      simp only [indexAddress] at he
      dsimp only at *
      omega

/-- Two chains need not be collapsed into a new flagged node. Their integer
start equations and a stride-gap premise suffice for complete-span separation. -/
theorem IndexChain.spans_separate {n : Nat} {P : Environment n → Prop}
    {root p q : Term n .ptr} {dx dy : Environment n → Int}
    (hx : IndexChain P root p dx) (hy : IndexChain P root q dy)
    (w r : Width n) (g d : Int) (ρ : Environment n) (hp : P ρ)
    (hpx : (p.eval ρ).addr.toNat + w.bytes ≤ 2^n)
    (hqy : (q.eval ρ).addr.toNat + r.bytes ≤ 2^n)
    (hdiff : ∃ m : Int, dy ρ - dx ρ = g*m+d)
    (hgap : ∀ m : Int, ¬ (-(r.bytes : Int) < g*m+d ∧ g*m+d < (w.bytes : Int))) :
    Separate (p.eval ρ).addr w.bytes (q.eval ρ).addr r.bytes := by
  apply separate_of_stride_gap _ _ g d hpx hqy _ hgap
  obtain ⟨m, hm⟩ := hdiff
  have ha := hx.exact_address ρ hp
  have hb := hy.exact_address ρ hp
  exact ⟨m, by omega⟩

end SeaM.Pointer
