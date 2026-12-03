-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Syntax

/-! Production-shaped byte selection and alignment facts.
`byteIn` has a strict-width domain; `byteInFixed` also handles full-circle writes.
Metadata is not evidence: the alignment theorem takes its truth as a premise. -/
namespace SeaM

/-- Trusted frontend alignment, expressed as address divisibility. -/
def Aligned {n : Nat} (a : Address n) (alignment : Nat) : Prop :=
  a.toNat % alignment = 0

theorem aligned_one {n : Nat} (a : Address n) : Aligned a 1 := by
  exact Nat.mod_one _

theorem aligned_of_dvd {n : Nat} (a : Address n) (w al : Nat)
    (hdiv : w ∣ al) (ha : Aligned a al) : Aligned a w := by
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero ha))

/-- For powers of two, a numerically stronger promise implies width alignment. -/
theorem aligned_pow2_of_le {n p q : Nat} (a : Address n)
    (hle : 2 ^ p ≤ 2 ^ q) (ha : Aligned a (2 ^ q)) : Aligned a (2 ^ p) := by
  apply aligned_of_dvd a (2 ^ p) (2 ^ q) _ ha
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

/-- Unchanged evaluated addresses preserve their own promise. This does not
transfer a destination promise to a different copy-source address. -/
theorem aligned_same_address {n : Nat} (a b : Address n) (al : Nat)
    (heq : a = b) (ha : Aligned a al) : Aligned b al := by
  simpa only [← heq] using ha

/-- Constant extracts in ascending offset order, with the final byte as default.
This recursive construction is the same ITE tree as byteOf's reverse loop. -/
def Expr.byteOfFrom {n w : Nat} (v : Expr n (.bv (8 * w)))
    (k : Expr n (.bv n)) (start : Nat) : Nat → Expr n (.bv 8)
  | 0 => .extract (8 * start) 8 v
  | remaining + 1 => .ite (.eq k (.bv (BitVec.ofNat n start)))
      (.extract (8 * start) 8 v) (byteOfFrom v k (start + 1) remaining)

/-- The numeral fast path is a single extract. In the admitted width domain,
byteOf's min(w-1, 2^n-1) is simply w-1. -/
def Expr.byteOf {n : Nat} (w : Width n) (v : Expr n (.bv (8 * w.bytes)))
    (k : Expr n (.bv n)) : Expr n (.bv 8) :=
  match k with
  | .bv c => .extract (8 * c.toNat) 8 v
  | _ => byteOfFrom v k 0 (w.bytes - 1)

theorem Expr.eval_byteOfFrom {n w : Nat} (ρ : Env n)
    (v : Expr n (.bv (8 * w))) (k : Expr n (.bv n)) (start remaining : Nat)
    (hlo : start ≤ (k.eval ρ).toNat)
    (hhi : (k.eval ρ).toNat ≤ start + remaining)
    (hbound : start + remaining < 2 ^ n) :
    (byteOfFrom v k start remaining).eval ρ = byte (v.eval ρ) (k.eval ρ).toNat := by
  induction remaining generalizing start with
  | zero =>
    have he : (k.eval ρ).toNat = start := by omega
    simp only [byteOfFrom, eval, byte, he]
  | succ remaining ih =>
    have hs : start < 2 ^ n := by omega
    by_cases he : (k.eval ρ).toNat = start
    · have hval : k.eval ρ = BitVec.ofNat n start := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, he]
      simp only [byteOfFrom, eval, hval, beq_self_eq_true, ↓reduceIte]
      simp only [byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    · have hval : k.eval ρ ≠ BitVec.ofNat n start := by
        intro h
        have hh := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at hh
        exact he hh
      simp only [byteOfFrom, eval, beq_iff_eq, hval, ↓reduceIte]
      exact ih (start + 1) (by omega) (by omega) (by omega)

theorem Expr.eval_byteOf {n : Nat} (ρ : Env n) (w : Width n)
    (v : Expr n (.bv (8 * w.bytes))) (k : Expr n (.bv n))
    (hk : (k.eval ρ).toNat < w.bytes) :
    (byteOf w v k).eval ρ = byte (v.eval ρ) (k.eval ρ).toNat := by
  unfold byteOf
  split
  · rfl
  · apply eval_byteOfFrom
    · omega
    · have := w.positive; omega
    · have := w.positive; have := w.bounded; omega

/-- Strict-width byte fallback; w is encoded in n bits.
Consequently its equivalence theorem below needs the strict bound w < 2^n. -/
def Expr.byteIn {n : Nat} (w : Width n) (m : Expr n .memory)
    (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) : Expr n (.bv 8) :=
  let k := .sub j i
  .ite (.ult k (.bv (BitVec.ofNat n w.bytes))) (byteOf w v k) (.select m j)

/-- At full-circle width, the strict-width expression always reads old
memory, independently of the addresses, environment, or stored value. -/
theorem Expr.eval_byteIn_full_circle {n : Nat} (ρ : Env n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hfull : w.bytes = 2 ^ n) :
    (byteIn w m i j v).eval ρ = m.eval ρ (j.eval ρ) := by
  change (if decide (distance (i.eval ρ) (j.eval ρ) < (BitVec.ofNat n w.bytes).toNat)
    then (byteOf w v (.sub j i)).eval ρ else m.eval ρ (j.eval ρ)) = _
  simp only [hfull, BitVec.toNat_ofNat, Nat.mod_self, Nat.not_lt_zero,
    decide_false, Bool.false_eq_true, ↓reduceIte]

theorem Expr.eval_byteIn {n : Nat} (ρ : Env n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hstrict : w.bytes < 2 ^ n) :
    (byteIn w m i j v).eval ρ = writeWide (m.eval ρ) (i.eval ρ) (v.eval ρ) (j.eval ρ) := by
  change (if decide (distance (i.eval ρ) (j.eval ρ) < (BitVec.ofNat n w.bytes).toNat)
    then (byteOf w v (.sub j i)).eval ρ else m.eval ρ (j.eval ρ)) = _
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstrict, decide_eq_true_eq]
  by_cases h : distance (i.eval ρ) (j.eval ρ) < w.bytes
  · simp only [writeWide, h, ↓reduceIte]
    exact eval_byteOf ρ w v (.sub j i) h
  · simp only [writeWide, h, ↓reduceIte]

/-- Full-circle-aware builder: full-circle writes cover every address.
The strict-width `byteIn` supplies a boundary counterexample. -/
def Expr.byteInFixed {n : Nat} (w : Width n) (m : Expr n .memory)
    (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) : Expr n (.bv 8) :=
  if w.bytes = 2 ^ n then byteOf w v (.sub j i) else byteIn w m i j v

theorem Expr.byteInFixed_full_circle {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hfull : w.bytes = 2 ^ n) :
    byteInFixed w m i j v = byteOf w v (.sub j i) := by
  simp only [byteInFixed, hfull, ↓reduceIte]

theorem Expr.byteInFixed_strict {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hstrict : w.bytes < 2 ^ n) :
    byteInFixed w m i j v = byteIn w m i j v := by
  simp only [byteInFixed, Nat.ne_of_lt hstrict, ↓reduceIte]

/-- Full admitted-domain correctness: no extra strict-width hypothesis. -/
theorem Expr.eval_byteInFixed {n : Nat} (ρ : Env n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) :
    (byteInFixed w m i j v).eval ρ =
      writeWide (m.eval ρ) (i.eval ρ) (v.eval ρ) (j.eval ρ) := by
  by_cases hfull : w.bytes = 2 ^ n
  · rw [byteInFixed_full_circle w m i j v hfull]
    have hk : ((Expr.sub j i).eval ρ).toNat < w.bytes := by
      rw [hfull]
      exact ((Expr.sub j i).eval ρ).isLt
    rw [eval_byteOf ρ w v (.sub j i) hk]
    have hd : distance (i.eval ρ) (j.eval ρ) < w.bytes := hk
    change byte (v.eval ρ) (distance (i.eval ρ) (j.eval ρ)) = _
    simp only [writeWide, hd, ↓reduceIte]
  · have hstrict : w.bytes < 2 ^ n := by have := w.bounded; omega
    rw [byteInFixed_strict w m i j v hstrict]
    exact eval_byteIn ρ w m i j v hstrict

/-- Production stores byte width in uint64_t, so w < 2^64. With this
construction bound, the C++ guarded shift test is exactly full-circle width. -/
theorem Width.productionFullCircle_iff {n : Nat} (w : Width n)
    (hhost : w.bytes < 2 ^ 64) :
    (n < 64 ∧ 2 ^ n ≤ w.bytes) ↔ w.bytes = 2 ^ n := by
  constructor
  · intro h
    exact Nat.le_antisymm w.bounded h.2
  · intro hfull
    constructor
    · by_cases h : n < 64
      · exact h
      · have h64 : 64 ≤ n := by omega
        have hp : 2 ^ 64 ≤ 2 ^ n :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr h64
        omega
    · omega

/-- The production branch predicate, with machine integers represented
by naturals. Its agreement requires the explicit uint64 construction bound. -/
def Expr.byteInProduction {n : Nat} (w : Width n) (m : Expr n .memory)
    (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) : Expr n (.bv 8) :=
  if n < 64 ∧ 2 ^ n ≤ w.bytes then byteOf w v (.sub j i) else byteIn w m i j v

theorem Expr.byteInProduction_eq_fixed {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hhost : w.bytes < 2 ^ 64) :
    byteInProduction w m i j v = byteInFixed w m i j v := by
  simp only [byteInProduction, byteInFixed, w.productionFullCircle_iff hhost]

theorem Expr.eval_byteInProduction {n : Nat} (ρ : Env n) (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) (hhost : w.bytes < 2 ^ 64) :
    (byteInProduction w m i j v).eval ρ =
      writeWide (m.eval ρ) (i.eval ρ) (v.eval ρ) (j.eval ρ) := by
  rw [byteInProduction_eq_fixed w m i j v hhost]
  exact eval_byteInFixed ρ w m i j v

/-- The A-ALIGN discharge assertion is the alignment premise: sea-mlir cfe9cc3
lib/Transforms/CheckAlign.cpp:80-87 asserts `(addr & (a - 1)) == 0` in the
address width n for a power of two a = 2^k (SeaOps.cpp:606-611). For k ≤ n
this is `Aligned addr a`, the premise of `Term.wide_row_aligned`; for every k
see `aligned_iff_mask_any`. -/
theorem aligned_iff_mask {n k : Nat} (a : Address n) (hk : k ≤ n) :
    Aligned a (2 ^ k) ↔ a &&& BitVec.ofNat n (2 ^ k - 1) = 0 := by
  unfold Aligned
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  have h1 : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.mod_eq_of_lt (a := 2 ^ k - 1) (b := 2 ^ n) (by omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem two_pow_sub_one_mod {n k : Nat} (h : n ≤ k) : (2 ^ k - 1) % 2 ^ n = 2 ^ n - 1 := by
  have hk : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (k - n) := Nat.two_pow_pos _
  have hn : 0 < 2 ^ n := Nat.two_pow_pos _
  rw [hk]
  have : 2 ^ n * 2 ^ (k - n) - 1 = (2 ^ n - 1) + 2 ^ n * (2 ^ (k - n) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : 2 ^ n ≤ 2 ^ n * 2 ^ (k - n) := Nat.le_mul_of_pos_right _ hp
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **The alignment mask at the address width, for every power of two.** The
mask `a - 1` taken modulo `2^n` (`BitVec.ofNat` truncates) tests alignment for
every `a = 2^k`: for `k > n` it is all ones, and only address `0` is a
multiple of `2^k`. sea-mlir cfe9cc3 builds this mask in both places that state
A-ALIGN: the discharge job (`CheckAlign.cpp:80-87`, `APInt` with implicit
truncation) and the `--seam-check` firing premise (`OpSem.cpp:394-402`, the
mask reduced to the address width). At sea-mlir 5d4c546 the job's
`APInt(n, a - 1)` aborted a Debug build for `k > n`, and the firing premise
emitted the numeral `a - 1` unreduced. -/
theorem aligned_iff_mask_any {n k : Nat} (a : Address n) :
    Aligned a (2 ^ k) ↔ a &&& BitVec.ofNat n (2 ^ k - 1) = 0 := by
  by_cases hk : k ≤ n
  · exact aligned_iff_mask a hk
  · have hlt : n ≤ k := by omega
    unfold Aligned
    have ha : a.toNat < 2 ^ k := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hlt)
    rw [Nat.mod_eq_of_lt ha]
    have hm : BitVec.ofNat n (2 ^ k - 1) = BitVec.allOnes n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, two_pow_sub_one_mod hlt]
    rw [hm, BitVec.and_allOnes]
    constructor
    · intro h
      have : a = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp [this]
    · intro h
      simp [h]

end SeaM
