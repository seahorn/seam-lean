-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideSpans
import SeaM.Core.PremisesFacts

/-! # R-STRIDE and the Ackermann stride without A-INB

sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:996-1041` (`strideApartEntry`,
fired as `row.smap-abort-stride` at `:5581-5587`, reason `cmp.stride`) and
`include/sea/Expr/Ackermann.hh:1205-1277` (`strideApart`, `strideApartNodes`).

The older theorems (`Term.smap_stride_skip_own_layout`) take the leaf's own
A-INB. This file proves the stride facts without it, in four groups:

1. Entry inside the object (`index_ne_entry_of_window`,
   `index_ne_entry_in_object`, `Term.smap_stride_skip_entry_in_object`). With
   P3, `LAYOUT`, the C++ K window and an entry offset `0 ≤ o < size`, no
   program premise is needed. Without `o < size` the firing is wrong
   (`SeaMTest.Pointer.Index.StrideNoWrap`, the
   `validation/fuzz/regress/rstride-oob-entry.mlir` counterexample, where the
   header's A-NOWRAP holds).
2. The current C++ guard (`IndexAccess`, `IndexAccess.decomposed`,
   `IndexAccess.bounds`, `index_ne_entry_cpp`, `Term.smap_stride_skip_cpp`):
   no `o < size` and no window, but for `K ≠ 0` the read is an access of an
   access set that satisfies the integer `ANoWrap`, with integer offset
   `O + K` (the convention on `SeaM.Premises.Access.off`). So the C++ rule is
   sound when `PremANoWrap` is read as `SeaM.Premises.ANoWrap`.
3. The Ackermann stride pair (`index_ne_index_nowrap`, `index_bounds_cpp`,
   `index_ne_index_cpp`): two nodes over one base are never at one address
   when the gcd test fails, given each node's integer no-wrap (P3 at `K = 0`,
   `ANoWrap` at `K ≠ 0`). The lowering itself (dropping the constraint
   `idx_a = idx_b → v_a = v_b`) is not modeled: the Lean model has no
   Ackermann lowering.
4. The `size0Base` branch of `strideApartNodes` (`ANull.no_read`): under
   A-NULL no positive-width access goes through an object of size 0. -/
namespace SeaM.Pointer
open SeaM.Premises

/-- An integer multiple of `M` strictly between `-M` and `M` is zero. -/
private theorem mul_eq_zero_of_window {M q : Int} (hM : 0 < M) (hlo : -M < M * q)
    (hhi : M * q < M) : q = 0 := by
  rcases Int.lt_trichotomy q 0 with hq | hq | hq
  · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (by omega : 0 ≤ M)
    simp at this
    omega
  · exact hq
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (by omega : 0 ≤ M)
    simp at this
    omega

/-- The core: when the entry address `b + o` is exact and the integer node
offset `O + K` differs from `o` by less than `2^n`, modular equality of the two
addresses forces `O + K = o`, which the gcd test excludes. -/
theorem index_ne_entry_of_window {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k o g : Int) (f : IndexFlag) (ρ : Environment n)
    (he : 0 ≤ ((b.eval ρ).addr.toNat : Int) + o ∧
      ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat))
    (hw : -((2^n : Nat) : Int) < xs.integerSum f ρ + c + k - o ∧
      xs.integerSum f ρ + c + k - o < (2^n : Nat))
    (hg : g ∣ xs.integerSum f ρ) (hd : ¬ g ∣ o-c-k) :
    ((.index b xs c k f : Term n .ptr).eval ρ).addr ≠
      (b.eval ρ).addr + BitVec.ofInt n o := by
  intro hab
  have hy : (((b.eval ρ).addr + BitVec.ofInt n o).toNat : Int) =
      ((b.eval ρ).addr.toNat : Int) + o := by
    have hb : (b.eval ρ).addr = BitVec.ofInt n ((b.eval ρ).addr.toNat : Int) := by simp
    conv => lhs; rw [hb, ← BitVec.ofInt_add, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt he.1 he.2]
    exact Int.toNat_of_nonneg he.1
  have hx : (((Term.index b xs c k f).eval ρ).addr.toNat : Int) =
      indexAddress b xs c k f ρ % ((2^n : Nat) : Int) := by
    rw [Term.index_address_bits, BitVec.toNat_ofInt]
    have hpos : (0 : Int) < ((2^n : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos n
    have hn := Int.emod_nonneg (indexAddress b xs c k f ρ) (Int.ne_of_gt hpos)
    simp only [Int.natCast_pow, Int.ofNat_two] at hn ⊢
    exact Int.toNat_of_nonneg hn
  rw [hab, hy] at hx
  have hpos : (0 : Int) < ((2^n : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos n
  have hem := Int.emod_add_mul_ediv (indexAddress b xs c k f ρ) ((2^n : Nat) : Int)
  simp only [indexAddress] at hem hx
  generalize hq : (((b.eval ρ).addr.toNat : Int) + (xs.integerSum f ρ + c) + k) /
    ((2^n : Nat) : Int) = q at hem
  generalize ((2^n : Nat) : Int) = M at *
  have hq0 : q = 0 := mul_eq_zero_of_window hpos (by omega) (by omega)
  subst hq0
  apply hd
  have hs : xs.integerSum f ρ = o-c-k := by simp at hem; omega
  exact hs ▸ hg

/-- **R-STRIDE, option (b).** A promised node over the object's base with K in
the C++ window `[b + size - 2^n, b]` (for a fitting object) is never at the
entry `b + o` when `0 ≤ o < size` and the gcd test fails. The hypotheses are
P3 of the node, `LAYOUT` (`hb`, `hf`) and the guard: no A-NOWRAP, A-SEP or
A-INB. The bound `o < size` is needed (`SeaMTest.Pointer.Index.StrideNoWrap`). -/
theorem index_ne_entry_in_object {n : Nat} (obj : Obj n) (hf : obj.fits)
    (b : Term n .ptr) (xs : Indices n) (c k o g : Int) (f : IndexFlag)
    (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hb : (b.eval ρ).addr = obj.base)
    (hk : (obj.base.toNat : Int) + obj.size - ((2^n : Nat) : Int) ≤ k ∧
      k ≤ obj.base.toNat)
    (ho : 0 ≤ o ∧ o < obj.size)
    (hg : g ∣ xs.integerSum f ρ) (hd : ¬ g ∣ o-c-k) :
    ((.index b xs c k f : Term n .ptr).eval ρ).addr ≠
      (b.eval ρ).addr + BitVec.ofInt n o := by
  have h3 := hp.address
  unfold Obj.fits at hf
  have hfi : ((obj.base.toNat : Nat) : Int) + obj.size ≤ ((2^n : Nat) : Int) := by
    exact_mod_cast hf
  rw [hb] at h3
  apply index_ne_entry_of_window b xs c k o g f ρ _ _ hg hd
  · rw [hb]; omega
  · omega

/-- The StoreMap form of `index_ne_entry_in_object`: a byte read skips the
newest entry. -/
theorem Term.smap_stride_skip_entry_in_object {n : Nat} (obj : Obj n) (hf : obj.fits)
    (m : Term n .memory) (b : Term n .ptr) (xs : Indices n)
    (c k o g : Int) (f : IndexFlag) (v : Term n (.bv 8)) (tail : Entries n)
    (ho : 0 ≤ o ∧ o < obj.size) (hd : ¬ g ∣ o-c-k) :
    Term.ObsEquiv (fun ρ =>
      IndexPromise b xs c f ρ ∧
      (b.eval ρ).addr = obj.base ∧
      ((obj.base.toNat : Int) + obj.size - ((2^n : Nat) : Int) ≤ k ∧
        k ≤ obj.base.toNat) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c k f))
      (.select (.smap m b tail) (.index b xs c k f)) := by
  intro ρ ⟨hp, hb, hk, hg⟩
  have hne := index_ne_entry_in_object obj hf b xs c k o g f ρ hp hb hk ho hg hd
  have hkey : ((.index b xs c k f : Term n .ptr).eval ρ).addr -
      (b.eval ρ).addr ≠ BitVec.ofInt n o := by
    intro hk'
    apply hne
    have h := BitVec.sub_eq_iff_eq_add.mp hk'
    simpa [BitVec.add_comm] using h
  simp only [Term.eval, Value.addr_add] at hkey
  simp [observe, Term.eval, Entries.lookup, hkey]

/-- The read at a node, as an access of an access set: its address is the
node's address, its provenance base is the node's base, and its integer offset
is `O + K` (the convention on `Access.off`). -/
structure IndexAccess {n : Nat} (R : Registry n) (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) (ρ : Environment n) (a : Access n) : Prop where
  width : 0 < a.width
  base : (R a.prov).base = (b.eval ρ).addr
  addr : a.addr = ((Term.index b xs c k f).eval ρ).addr
  off : a.off = xs.integerSum f ρ + c + k

/-- An `IndexAccess` is `Decomposed`: `DecomposedSet` adds nothing for it. -/
theorem IndexAccess.decomposed {n : Nat} {R : Registry n} {b : Term n .ptr}
    {xs : Indices n} {c k : Int} {f : IndexFlag} {ρ : Environment n} {a : Access n}
    (h : IndexAccess R b xs c k f ρ a) : Decomposed R a := by
  unfold Decomposed
  rw [h.addr, h.base, h.off, Term.index_address_bits]
  simp only [indexAddress]
  have hb : (b.eval ρ).addr = BitVec.ofInt n ((b.eval ρ).addr.toNat : Int) := by simp
  conv => rhs; rw [hb]
  rw [← BitVec.ofInt_add]
  congr 1
  omega

/-- Integer A-NOWRAP of the read gives the node's exact integer address. -/
theorem IndexAccess.bounds {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnw : ANoWrap R S) {b : Term n .ptr} {xs : Indices n} {c k : Int}
    {f : IndexFlag} {ρ : Environment n} {a : Access n} (ha : S a)
    (h : IndexAccess R b xs c k f ρ a) :
    0 ≤ indexAddress b xs c k f ρ ∧
      indexAddress b xs c k f ρ + a.width ≤ (2^n : Nat) := by
  have hn := hnw a ha h.width
  unfold NoWrap at hn
  rw [h.base, h.off] at hn
  have hc : ((2^n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
  simp only [indexAddress]
  omega

/-- **R-STRIDE as C++ fires it today, under integer A-NOWRAP.** No `o < size`
and no K window. The entry is exact (`0 ≤ o`, `b + o < 2^n`: C++ `numVal`
and the guard at `SeaMRules.hh:1004`). At `K = 0`, P3 is enough. At `K ≠ 0`,
the read is an `IndexAccess` of an access set satisfying `ANoWrap`, the premise
C++ records as `PremANoWrap`. The C++ window is stronger than needed here. -/
theorem index_ne_entry_cpp {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k o g : Int) (f : IndexFlag) (ρ : Environment n)
    (hp : IndexPromise b xs c f ρ)
    (he : 0 ≤ o ∧ ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat))
    (hnw : k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
      ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a)
    (hg : g ∣ xs.integerSum f ρ) (hd : ¬ g ∣ o-c-k) :
    ((.index b xs c k f : Term n .ptr).eval ρ).addr ≠
      (b.eval ρ).addr + BitVec.ofInt n o := by
  apply index_ne_entry b xs c k o g f ρ _ ⟨by omega, he.2⟩ hg hd
  by_cases hk : k = 0
  · subst hk
    simpa [indexAddress] using hp.address
  · obtain ⟨R, S, a, hnw, ha, hia⟩ := hnw hk
    have := hia.bounds hnw ha
    have := hia.width
    omega

/-- The StoreMap form of `index_ne_entry_cpp`. -/
theorem Term.smap_stride_skip_cpp {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c k o g : Int) (f : IndexFlag) (v : Term n (.bv 8))
    (tail : Entries n) (ho : 0 ≤ o) (hd : ¬ g ∣ o-c-k) :
    Term.ObsEquiv (fun ρ =>
      IndexPromise b xs c f ρ ∧
      ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat) ∧
      (k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
        ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m b (.cons o v tail)) (.index b xs c k f))
      (.select (.smap m b tail) (.index b xs c k f)) := by
  intro ρ ⟨hp, he, hnw, hg⟩
  have hne := index_ne_entry_cpp b xs c k o g f ρ hp ⟨ho, he⟩ hnw hg hd
  have hkey : ((.index b xs c k f : Term n .ptr).eval ρ).addr -
      (b.eval ρ).addr ≠ BitVec.ofInt n o := by
    intro hk'
    apply hne
    have h := BitVec.sub_eq_iff_eq_add.mp hk'
    simpa [BitVec.add_comm] using h
  simp only [Term.eval, Value.addr_add] at hkey
  simp [observe, Term.eval, Entries.lookup, hkey]

/-! ## The Ackermann stride pair -/

/-- Two nodes over one base, each with an exact integer address, are never at
one address when `g` divides the difference of their index sums and not
`D = (c_b + K_b) - (c_a + K_a)`. For `g = 0`, `¬ 0 ∣ D` is `D ≠ 0`, the C++
`g == 0` case. This is `index_spans_separate` at width 1. -/
theorem index_ne_index_nowrap {n : Nat} (b : Term n .ptr) (xs ys : Indices n)
    (c k d l g : Int) (f h : IndexFlag) (ρ : Environment n)
    (hx : 0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ < (2^n : Nat))
    (hy : 0 ≤ indexAddress b ys d l h ρ ∧ indexAddress b ys d l h ρ < (2^n : Nat))
    (hg : g ∣ xs.integerSum f ρ - ys.integerSum h ρ)
    (hd : ¬ g ∣ (d + l) - (c + k)) :
    ((Term.index b xs c k f).eval ρ).addr ≠ ((Term.index b ys d l h).eval ρ).addr := by
  intro he
  have ax := Term.index_address_exact b xs c k f ρ hx
  have ay := Term.index_address_exact b ys d l h ρ hy
  rw [he] at ax
  apply hd
  have hs : xs.integerSum f ρ - ys.integerSum h ρ = (d + l) - (c + k) := by
    simp only [indexAddress] at ax ay
    omega
  exact hs ▸ hg

/-- The exact integer address of a node from P3 (`K = 0`) or from integer
A-NOWRAP of its read (`K ≠ 0`), the premise C++ records for a `K ≠ 0` stride
pair (`StridePrem::noWrap`). -/
theorem index_bounds_cpp {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) (ρ : Environment n) (hp : IndexPromise b xs c f ρ)
    (hnw : k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
      ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a) :
    0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ < (2^n : Nat) := by
  by_cases hk : k = 0
  · subst hk
    simpa [indexAddress] using hp.address
  · obtain ⟨R, S, a, hnw, ha, hia⟩ := hnw hk
    have := hia.bounds hnw ha
    have := hia.width
    omega

/-- **Ackermann stride pair as C++ applies it** (`strideApartNodes` with
neither base of size 0): both nodes over the same base with their promises,
and each `K ≠ 0` node an `IndexAccess` of an `ANoWrap` access set. The node's
base must be the provenance base of its read: for a node over a base term that
is not an object base, `IndexAccess` does not apply. -/
theorem index_ne_index_cpp {n : Nat} (b : Term n .ptr) (xs ys : Indices n)
    (c k d l g : Int) (f h : IndexFlag) (ρ : Environment n)
    (hpx : IndexPromise b xs c f ρ) (hpy : IndexPromise b ys d h ρ)
    (hnx : k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
      ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a)
    (hny : l ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
      ANoWrap R S ∧ S a ∧ IndexAccess R b ys d l h ρ a)
    (hg : g ∣ xs.integerSum f ρ - ys.integerSum h ρ)
    (hd : ¬ g ∣ (d + l) - (c + k)) :
    ((Term.index b xs c k f).eval ρ).addr ≠ ((Term.index b ys d l h).eval ρ).addr :=
  index_ne_index_nowrap b xs ys c k d l g f h ρ
    (index_bounds_cpp b xs c k f ρ hpx hnx) (index_bounds_cpp b ys d l h ρ hpy hny) hg hd

/-- The `size0Base` branch of `strideApartNodes` (`cmp.size0-vacuous` for a
pair): under A-NULL, an execution makes no positive-width access through an
object of size 0, so a read at such a node is not made and the pair is
vacuous. -/
theorem ANull.no_read {n : Nat} {R : Registry n} {S : AccessSet n} (hn : ANull R S)
    {a : Access n} (ha : S a) (hw : 0 < a.width) : (R a.prov).size ≠ 0 := by
  intro h0
  have := hn a ha h0
  omega

end SeaM.Pointer
