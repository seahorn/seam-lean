-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Promises

namespace SeaM.Pointer

def Indices.stridesDivisible {n : Nat} (g : Int) : Indices n → Prop
  | .nil => True
  | .cons _ s xs => g ∣ s ∧ xs.stridesDivisible g

theorem Indices.integerSum_dvd {n : Nat} (xs : Indices n) (g : Int)
    (h : xs.stridesDivisible g) (f : IndexFlag) (ρ : Environment n) :
    g ∣ xs.integerSum f ρ := by
  cases xs with
  | nil => simp [integerSum]
  | cons x s xs =>
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right h.1)
        (Indices.integerSum_dvd xs g h.2 f ρ)

/-- Exact integer addresses preserve a stride separation even when g does not
 divide 2^n. The divisibility premise admits combined coefficients as well as
 individual strides; no coefficient collector is modeled. -/
theorem index_ne_entry {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k o g : Int) (f : IndexFlag) (ρ : Environment n)
    (hr : 0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ < (2^n : Nat))
    (he : 0 ≤ ((b.eval ρ).addr.toNat : Int) + o ∧
      ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat))
    (hg : g ∣ xs.integerSum f ρ) (hd : ¬ g ∣ o-c-k) :
    ((.index b xs c k f : Term n .ptr).eval ρ).addr ≠
      (b.eval ρ).addr + BitVec.ofInt n o := by
  intro hab
  have hx := Term.index_address_exact b xs c k f ρ hr
  have hy : (((b.eval ρ).addr + BitVec.ofInt n o).toNat : Int) =
      ((b.eval ρ).addr.toNat : Int) + o := by
    have hb : (b.eval ρ).addr = BitVec.ofInt n ((b.eval ρ).addr.toNat : Int) := by simp
    conv => lhs; rw [hb, ← BitVec.ofInt_add, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt he.1 he.2]
    exact Int.toNat_of_nonneg he.1
  rw [hab, hy] at hx
  have hs : xs.integerSum f ρ = o-c-k := by
    simp only [indexAddress] at hx
    omega
  exact hd (hs ▸ hg)

/-- Byte read skips the newest StoreMap entry under exact in-space bounds.
P1/P2/P3 are frontend assumptions; this minimal equation uses the exact address
bounds and integer divisibility, not a syntactic flag alone. -/
theorem Term.smap_stride_skip {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c k o g : Int) (f : IndexFlag) (v : Term n (.bv 8))
    (tail : Entries n) (hd : ¬ g ∣ o-c-k) :
    Term.ObsEquiv (fun ρ =>
      (0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ < (2^n : Nat)) ∧
      (0 ≤ ((b.eval ρ).addr.toNat : Int) + o ∧
        ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat)) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c k f))
      (.select (.smap m b tail) (.index b xs c k f)) := by
  intro ρ ⟨hr, he, hg⟩
  have hne := index_ne_entry b xs c k o g f ρ hr he hg hd
  have hkey : ((.index b xs c k f : Term n .ptr).eval ρ).addr -
      (b.eval ρ).addr ≠ BitVec.ofInt n o := by
    intro hk
    apply hne
    have h := BitVec.sub_eq_iff_eq_add.mp hk
    simpa [BitVec.add_comm] using h
  simp only [Term.eval, Value.addr_add] at hkey
  simp [observe, Term.eval, Entries.lookup, hkey]

/-- With K=0, P3 supplies the read bounds; no extra byte-span assumption is needed. -/
theorem Term.smap_stride_skip_promised {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c o g : Int) (f : IndexFlag) (v : Term n (.bv 8))
    (tail : Entries n) (hd : ¬ g ∣ o-c) :
    Term.ObsEquiv (fun ρ => IndexPromise b xs c f ρ ∧
      (0 ≤ ((b.eval ρ).addr.toNat : Int) + o ∧
        ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat)) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c 0 f))
      (.select (.smap m b tail) (.index b xs c 0 f)) := by
  intro ρ ⟨hp, he, hg⟩
  apply Term.smap_stride_skip m b xs c 0 o g f v tail (by simpa using hd) ρ
  exact ⟨by simpa [indexAddress] using hp.address, he, hg⟩

/-- For K=0 and a nonnegative signed entry offset, P2 rules out modular
aliasing without a separate placement bound on the entry. -/
theorem Term.smap_stride_skip_p2 {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c o g : Int) (v : Term n (.bv 8)) (tail : Entries n)
    (ho : 0 ≤ o ∧ o < (2 : Int)^(n-1)) (hd : ¬ g ∣ o-c) :
    Term.ObsEquiv (fun ρ => IndexPromise b xs c .nusw ρ ∧ g ∣ xs.integerSum .nusw ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c 0 .nusw))
      (.select (.smap m b tail) (.index b xs c 0 .nusw)) := by
  intro ρ ⟨hp, hg⟩
  have hk : ((Term.index b xs c 0 .nusw).eval ρ).addr - (b.eval ρ).addr ≠
      BitVec.ofInt n o := by
    intro he
    have he' : BitVec.ofInt n (xs.integerSum .nusw ρ + c) = BitVec.ofInt n o := by
      simpa [Term.eval, Value.addr_add, BitVec.ofInt_add, Indices.integerSum_bits,
        BitVec.add_comm, BitVec.add_sub_cancel] using he
    have ht := congrArg BitVec.toInt he'
    have htotal := hp.total
    simp only [indexFits] at htotal
    rw [BitVec.toInt_ofInt_eq_self hp.positive_width htotal.1 htotal.2,
      BitVec.toInt_ofInt_eq_self hp.positive_width (by omega) ho.2] at ht
    apply hd
    have hs : xs.integerSum .nusw ρ = o-c := by omega
    rwa [← hs]
  simp [observe, Term.eval, Entries.lookup] at hk ⊢
  simp_all

/-- Unsigned P2 covers the entire normalized entry-offset range. -/
theorem Term.smap_stride_skip_p2_nuw {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c o g : Int) (v : Term n (.bv 8)) (tail : Entries n)
    (ho : 0 ≤ o ∧ o < (2^n : Nat)) (hd : ¬ g ∣ o-c) :
    Term.ObsEquiv (fun ρ => IndexPromise b xs c .nuw ρ ∧ g ∣ xs.integerSum .nuw ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c 0 .nuw))
      (.select (.smap m b tail) (.index b xs c 0 .nuw)) := by
  intro ρ ⟨hp, hg⟩
  have hk : ((Term.index b xs c 0 .nuw).eval ρ).addr - (b.eval ρ).addr ≠
      BitVec.ofInt n o := by
    intro he
    have he' : BitVec.ofInt n (xs.integerSum .nuw ρ + c) = BitVec.ofInt n o := by
      simpa [Term.eval, Value.addr_add, BitVec.ofInt_add, Indices.integerSum_bits,
        BitVec.add_comm, BitVec.add_sub_cancel] using he
    have ht := congrArg BitVec.toNat he'
    have htotal := hp.total
    simp only [indexFits] at htotal
    simp only [BitVec.toNat_ofInt, Int.emod_eq_of_lt htotal.1 htotal.2,
      Int.emod_eq_of_lt ho.1 ho.2] at ht
    have hsum : xs.integerSum .nuw ρ + c = o := by omega
    apply hd
    have hs : xs.integerSum .nuw ρ = o-c := by omega
    rwa [← hs]
  simp [observe, Term.eval, Entries.lookup] at hk ⊢
  simp_all

end SeaM.Pointer
