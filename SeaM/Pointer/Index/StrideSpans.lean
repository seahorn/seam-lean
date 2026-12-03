-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Stride

namespace SeaM.Pointer

/-- A circular span contained in the address space has ordinary integer bounds. -/
theorem span_in_space {n w : Nat} (a x : Address n)
    (hfit : a.toNat + w ≤ 2^n) (hx : Span a w x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + w := by
  let o : Obj n := ⟨a, w⟩
  have hi : o.inBounds a w := by simp [o, Obj.inBounds, distance]
  exact (Obj.contains_iff_linear o hfit x).mp (o.span_contained a w hi x hx)

/-- Excluding every possible stride difference from the strict overlap interval
is sufficient for separation. It is not a converse for one fixed assignment. -/
theorem separate_of_stride_gap {n w r : Nat} (a b : Address n) (g d : Int)
    (ha : a.toNat + w ≤ 2^n) (hb : b.toNat + r ≤ 2^n)
    (hdiff : ∃ m : Int, (b.toNat : Int) - a.toNat = g*m+d)
    (hgap : ∀ m : Int, ¬ (-(r : Int) < g*m+d ∧ g*m+d < (w : Int))) :
    Separate a w b r := by
  apply separate_of_footprints a b w r (Span a w) (Span b r)
    (fun _ h => h) (fun _ h => h)
  intro x hx hy
  have hx' := span_in_space a x ha hx
  have hy' := span_in_space b x hb hy
  obtain ⟨m, hm⟩ := hdiff
  apply hgap m
  omega

/-- Two same-base indexed spans. Their widths have separate bounds; K is part
of each bound and of the unreduced integer difference d. -/
theorem index_spans_separate {n : Nat} (b : Term n .ptr) (xs ys : Indices n)
    (c k d l g : Int) (f h : IndexFlag) (w r : Width n) (ρ : Environment n)
    (hx : 0 ≤ indexAddress b xs c k f ρ ∧
      indexAddress b xs c k f ρ + w.bytes ≤ (2^n : Nat))
    (hy : 0 ≤ indexAddress b ys d l h ρ ∧
      indexAddress b ys d l h ρ + r.bytes ≤ (2^n : Nat))
    (hg : g ∣ ys.integerSum h ρ - xs.integerSum f ρ)
    (hgap : ∀ m : Int, ¬ (-(r.bytes : Int) < g*m+((d+l)-(c+k)) ∧
      g*m+((d+l)-(c+k)) < (w.bytes : Int))) :
    Separate ((Term.index b xs c k f).eval ρ).addr w.bytes
      ((Term.index b ys d l h).eval ρ).addr r.bytes := by
  have hw := w.positive
  have hr := r.positive
  have ax := Term.index_address_exact b xs c k f ρ ⟨hx.1, by omega⟩
  have ay := Term.index_address_exact b ys d l h ρ ⟨hy.1, by omega⟩
  apply separate_of_stride_gap _ _ g ((d+l)-(c+k)) (by omega) (by omega) _ hgap
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, ?_⟩
  simp only [indexAddress] at ax ay
  omega

theorem Term.wide_stride_skip {n : Nat} (mem : Term n .memory) (b : Term n .ptr)
    (xs ys : Indices n) (c k d l g : Int) (f h : IndexFlag) (w r : Width n)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat)
    (hgap : ∀ m : Int, ¬ (-(r.bytes : Int) < g*m+((d+l)-(c+k)) ∧
      g*m+((d+l)-(c+k)) < (w.bytes : Int))) :
    Term.ObsEquiv (fun ρ =>
      (0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ + w.bytes ≤ (2^n : Nat)) ∧
      (0 ≤ indexAddress b ys d l h ρ ∧ indexAddress b ys d l h ρ + r.bytes ≤ (2^n : Nat)) ∧
      g ∣ ys.integerSum h ρ - xs.integerSum f ρ)
      (.wselect r (.wstore w mem (.index b xs c k f) v wal) (.index b ys d l h) ral)
      (.wselect r mem (.index b ys d l h) ral) := by
  intro ρ ⟨hx, hy, hg⟩
  exact read_write_separate _ _ _ _
    (index_spans_separate b xs ys c k d l g f h w r ρ hx hy hg hgap)

end SeaM.Pointer
