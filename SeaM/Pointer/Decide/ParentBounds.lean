-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideSpans

namespace SeaM

/-- A positive access in a fitted object ends before the address-space boundary. -/
theorem Obj.inBounds_end {n : Nat} (o : Obj n) (a : Address n) (units : Nat)
    (hf : o.fits) (hu : 0 < units) (h : o.inBounds a units) :
    a.toNat + units ≤ 2^n := by
  have hc : o.contains a := by
    unfold Obj.contains Obj.inBounds at *
    omega
  have hl := (o.contains_iff_linear hf a).mp hc
  have hb : o.base ≤ a := by
    have := hl.1
    bv_omega
  have hd : distance o.base a = a.toNat - o.base.toNat :=
    BitVec.toNat_sub_of_le hb
  unfold Obj.inBounds at h
  unfold Obj.fits at hf
  rw [hd] at h
  have := hl.1
  omega

theorem Obj.rangeCond_end {n : Nat} (o : Obj n) (a : Address n) (w : Width n)
    (hf : o.fits) (h : rangeCond o.base a o.size w.bytes) :
    a.toNat + w.bytes ≤ 2^n := by
  apply o.inBounds_end a w.bytes hf w.positive
  apply (rangeCond_iff_inBounds o a w.bytes w.positive _).mp h
  unfold Obj.fits at hf
  omega

namespace Pointer

/-- The leaf's own A-INB and the layout interval rule out modular wrapping.
This is the bound used by production's nonzero-K stride decision. -/
theorem index_own_ainb_layout_bounds {n : Nat} (o : Obj n) (hf : o.fits)
    (b : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag)
    (r : Width n) (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hi : rangeCond o.base ((Term.index b xs c k f).eval ρ).addr o.size r.bytes)
    (hk : (o.base.toNat : Int) + o.size - ((2^n : Nat) : Int) ≤ k ∧ k ≤ o.base.toNat) :
    0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ + r.bytes ≤ (2^n : Nat) := by
  have hend := o.rangeCond_end _ r hf hi
  have hib := (rangeCond_iff_inBounds o _ r.bytes r.positive (by
    unfold Obj.fits at hf
    omega)).mp hi
  have hc : o.contains ((Term.index b xs c k f).eval ρ).addr := by
    unfold Obj.contains Obj.inBounds at *
    have := r.positive
    omega
  have hlo := (o.contains_iff_linear hf _).mp hc
  unfold Obj.linearContains at hlo
  rw [Term.index_address_bits] at hend hlo
  have hmod : (((BitVec.ofInt n (indexAddress b xs c k f ρ)).toNat : Nat) : Int) =
      indexAddress b xs c k f ρ % ((2^n : Nat) : Int) := by
    have hp2 := Nat.two_pow_pos n
    have hn : 0 ≤ indexAddress b xs c k f ρ % ((2^n : Nat) : Int) := Int.emod_nonneg _ (by omega)
    simp only [Int.natCast_pow, Int.ofNat_two] at hn
    simpa [BitVec.toNat_ofInt] using Int.max_eq_left hn
  have hbase : 0 ≤ indexAddress b xs c k f ρ - k ∧
      indexAddress b xs c k f ρ - k < (2^n : Nat) := by
    simpa [indexAddress] using hp.address
  have hpos : 0 < (2^n : Nat) := Nat.two_pow_pos n
  have hfit := hf
  unfold Obj.fits at hfit
  have hb := o.base.isLt
  by_cases hneg : indexAddress b xs c k f ρ < 0
  · have he := Int.emod_eq_of_lt (b := ((2^n : Nat) : Int)) (a := indexAddress b xs c k f ρ + (2^n : Nat))
      (by omega) (by omega)
    have hm : (indexAddress b xs c k f ρ + (2^n : Nat)) % ((2^n : Nat) : Int) =
        indexAddress b xs c k f ρ % ((2^n : Nat) : Int) := by simp
    omega
  · by_cases hlt : indexAddress b xs c k f ρ < (2^n : Nat)
    · have he := Int.emod_eq_of_lt (b := ((2^n : Nat) : Int)) (a := indexAddress b xs c k f ρ) (by omega) hlt
      omega
    · have he := Int.emod_eq_of_lt (b := ((2^n : Nat) : Int)) (a := indexAddress b xs c k f ρ - (2^n : Nat))
        (by omega) (by omega)
      have hm : (indexAddress b xs c k f ρ - (2^n : Nat)) % ((2^n : Nat) : Int) =
          indexAddress b xs c k f ρ % ((2^n : Nat) : Int) := by simp
      omega

/-- Compose the production own-access/layout premises into one StoreMap skip. -/
theorem Term.smap_stride_skip_own_layout {n : Nat} (obj : Obj n) (hf : obj.fits)
    (m : Term n .memory) (b : Term n .ptr) (xs : Indices n)
    (c k entry g : Int) (f : IndexFlag) (v : Term n (.bv 8)) (tail : Entries n)
    (hd : ¬ g ∣ entry-c-k) :
    Term.ObsEquiv (fun ρ =>
      IndexPromise b xs c f ρ ∧
      (b.eval ρ).addr = obj.base ∧
      rangeCond obj.base ((Term.index b xs c k f).eval ρ).addr obj.size 1 ∧
      ((obj.base.toNat : Int) + obj.size - ((2^n : Nat) : Int) ≤ k ∧ k ≤ obj.base.toNat) ∧
      (0 ≤ (obj.base.toNat : Int) + entry ∧ (obj.base.toNat : Int) + entry < (2^n : Nat)) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m b (.cons entry v tail)) (.index b xs c k f))
      (.select (.smap m b tail) (.index b xs c k f)) := by
  intro ρ ⟨hp, hb, hi, hk, he, hg⟩
  have hr := index_own_ainb_layout_bounds obj hf b xs c k f (Width.one n) ρ hp hi hk
  apply Term.smap_stride_skip m b xs c k entry g f v tail hd ρ
  refine ⟨?_, ?_, hg⟩
  · simp only [Width.one] at hr
    omega
  · simpa [hb] using he

/-- Parent A-INB bounds the complete integer span when the original K=0
index has its executed-access promise. The object need not be the index base. -/
theorem index_parent_span_bound {n : Nat} (o : Obj n) (hf : o.fits)
    (b : Term n .ptr) (xs : Indices n) (c : Int) (f : IndexFlag)
    (w : Width n) (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hi : rangeCond o.base ((Term.index b xs c 0 f).eval ρ).addr o.size w.bytes) :
    0 ≤ indexAddress b xs c 0 f ρ ∧ indexAddress b xs c 0 f ρ + w.bytes ≤ (2^n : Nat) := by
  have he := hp.address_exact
  have hw := o.rangeCond_end _ w hf hi
  omega

/-- Expansion-written K denotes a subaccess of the original parent span.
Nonnegative K and containment of its entire width are essential premises. -/
theorem index_derived_span_bounds {n : Nat} (o : Obj n) (hf : o.fits)
    (b : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag)
    (w r : Width n) (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hi : rangeCond o.base ((Term.index b xs c 0 f).eval ρ).addr o.size w.bytes)
    (hk : 0 ≤ k ∧ k + r.bytes ≤ (w.bytes : Int)) :
    0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ + r.bytes ≤ (2^n : Nat) := by
  have hb := index_parent_span_bound o hf b xs c f w ρ hp hi
  simp only [indexAddress] at hb ⊢
  omega

theorem index_derived_exact {n : Nat} (o : Obj n) (hf : o.fits)
    (b : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag)
    (w r : Width n) (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hi : rangeCond o.base ((Term.index b xs c 0 f).eval ρ).addr o.size w.bytes)
    (hk : 0 ≤ k ∧ k + r.bytes ≤ (w.bytes : Int)) :
    (((Term.index b xs c k f).eval ρ).addr.toNat : Int) = indexAddress b xs c k f ρ := by
  have hb := index_derived_span_bounds o hf b xs c k f w r ρ hp hi hk
  have hr := r.positive
  exact Term.index_address_exact b xs c k f ρ ⟨hb.1, by omega⟩

end Pointer
end SeaM
