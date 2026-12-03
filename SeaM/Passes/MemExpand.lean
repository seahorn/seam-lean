-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Basic

/-! # Range-op expansions before the VC

Executable models of three sea-mlir cfe9cc3 passes that replace one range
operation by single-cell operations, each proved equal to the range
semantics of `SeaM.MemOps.Basic` (`rangeSet`, `rangeCopy`, `rangeHavoc`).
Memories are placed byte memories; `offset d i` is the C++ `offsetIndex`
(addition modulo `2^n`).

* sea-expand-small-memmove (`lib/Transforms/ExpandSmallMemMove.cpp`): a
  memmove of constant length `len ≤ K` becomes `len` loads from the source
  version, then `len` stores. `expandSmallMemMove_eq`: exact for
  `len < 2^n`, overlap included.
* sea-expand-memset (`lib/Transforms/ExpandMemSet.cpp:161-233`): a memset of
  symbolic length `len` becomes `assume(len ≤ K)` and a chain of `K` guarded
  stores (`i < len`, unsigned at the index width). `expandMemSet_eq`: exact
  when `len ≤ K`. The C++ clamps `K ≤ 2^w - 1` (:177-179) so every `i` is
  representable; the model reads `i < len` on naturals, which is the C++
  unsigned compare under that clamp (`hK`). Executions with `len > K` are cut
  by the assume, which sea-vc reports (assume.memset-bound).
* the memmove branch of sea-expand-memset (:235-314): all `K` source cells
  are read first, at `i < len ? i : 0`, then guarded stores.
  `expandMemMove_eq`: exact when `len ≤ K`.
* sea-guard-null-memhavoc (`lib/Transforms/GuardNullMemHavoc.cpp`): a
  memhavoc whose pointer may be null runs only when it is not.
  `guardNull_eq`: equal to the interpreter's rule (Interpreter.cpp:1597-1608:
  a no-op iff the pointer is null itself and the length is nonzero). -/
namespace SeaM.Passes

/-! ## sea-expand-small-memmove -/

/-- `len` stores `m[d + i] := v i`, in increasing `i`. -/
def copyStores {n : Nat} (m : Memory n) (d : Address n) (v : Nat → Byte) : Nat → Memory n
  | 0 => m
  | k + 1 => storeByte (copyStores m d v k) (offset d k) (v k)

theorem copyStores_apply {n : Nat} (m : Memory n) (d : Address n) (v : Nat → Byte)
    (k : Nat) (hk : k ≤ 2 ^ n) (x : Address n) :
    copyStores m d v k x = if distance d x < k then v (distance d x) else m x := by
  induction k with
  | zero => simp [copyStores]
  | succ k ih =>
    have hk' : k < 2 ^ n := by omega
    simp only [copyStores, storeByte, ih (by omega)]
    by_cases he : x = offset d k
    · have hd := (eq_offset_iff_distance d x k hk').mp he
      rw [ite_eq_left he, ite_eq_left (by omega), hd]
    · have hd : distance d x ≠ k := fun h => he ((eq_offset_iff_distance d x k hk').mpr h)
      have hc : distance d x < k + 1 ↔ distance d x < k := by omega
      simp [he, hc]

/-- The source cell a copy at distance `k` from `d` reads. -/
theorem src_offset_distance {n : Nat} (d s x : Address n) :
    s + (x - d) = offset s (distance d x) := by
  simp only [offset, distance, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **sea-expand-small-memmove is exact.** The loads read the source version
before any store (`v i = ms (s + i)`), so overlap is harmless. -/
theorem expandSmallMemMove_eq {n : Nat} (m ms : Memory n) (d s : Address n) (len : Nat)
    (hlen : len < 2 ^ n) :
    copyStores m d (fun i => ms (offset s i)) len = rangeCopy m ms d s (BitVec.ofNat n len) := by
  funext x
  rw [copyStores_apply m d _ len (by omega) x]
  simp only [rangeCopy, inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
    src_offset_distance]

/-! ## sea-expand-memset (memset) -/

/-- The chain `^c0 .. ^cK`: step `i` stores `v` at `p + i` if `i < len`. Once
`i ≥ len` the C++ jumps to the join; storing nothing for the remaining steps
is the same, since `i < len` stays false. -/
def guardedSet {n : Nat} (m : Memory n) (p : Address n) (len : Nat) (v : Byte) :
    Nat → Memory n
  | 0 => m
  | i + 1 => if i < len then storeByte (guardedSet m p len v i) (offset p i) v
    else guardedSet m p len v i

theorem guardedSet_apply {n : Nat} (m : Memory n) (p : Address n) (len : Nat) (v : Byte)
    (k : Nat) (hk : k ≤ 2 ^ n) (x : Address n) :
    guardedSet m p len v k x =
      if distance p x < min k len then v else m x := by
  induction k with
  | zero => simp [guardedSet]
  | succ k ih =>
    have hk' : k < 2 ^ n := by omega
    simp only [guardedSet]
    split
    · next hl =>
      simp only [storeByte, ih (by omega)]
      by_cases he : x = offset p k
      · have hd := (eq_offset_iff_distance p x k hk').mp he
        rw [ite_eq_left he, ite_eq_left (by omega)]
      · have hd : distance p x ≠ k := fun h => he ((eq_offset_iff_distance p x k hk').mpr h)
        have hc : distance p x < min (k + 1) len ↔ distance p x < min k len := by omega
        simp [he, hc]
    · next hl =>
      rw [ih (by omega)]
      have hc : distance p x < min (k + 1) len ↔ distance p x < min k len := by omega
      simp [hc]

/-- **sea-expand-memset is exact under its bound.** With `len ≤ K` (the
emitted assume) and `K < 2^n` (the C++ clamp), the chain is the memset. -/
theorem expandMemSet_eq {n : Nat} (m : Memory n) (p : Address n) (len : Address n) (v : Byte)
    (K : Nat) (hle : len.toNat ≤ K) (hK : K < 2 ^ n) :
    guardedSet m p len.toNat v K = rangeSet m p len v := by
  funext x
  rw [guardedSet_apply m p len.toNat v K (by omega) x, Nat.min_eq_right hle]
  rfl

/-! ## sea-expand-memset (memmove) -/

/-- The `K` loads, all from the source version first: cell `i` reads
`s + (i < len ? i : 0)`. -/
def movedCells {n : Nat} (ms : Memory n) (s : Address n) (len : Nat) : Nat → Byte :=
  fun i => ms (offset s (if i < len then i else 0))

/-- The guarded stores of the loaded cells. -/
def guardedCopy {n : Nat} (m : Memory n) (d : Address n) (len : Nat) (v : Nat → Byte) :
    Nat → Memory n
  | 0 => m
  | i + 1 => if i < len then storeByte (guardedCopy m d len v i) (offset d i) (v i)
    else guardedCopy m d len v i

theorem guardedCopy_apply {n : Nat} (m : Memory n) (d : Address n) (len : Nat)
    (v : Nat → Byte) (k : Nat) (hk : k ≤ 2 ^ n) (x : Address n) :
    guardedCopy m d len v k x =
      if distance d x < min k len then v (distance d x) else m x := by
  induction k with
  | zero => simp [guardedCopy]
  | succ k ih =>
    have hk' : k < 2 ^ n := by omega
    simp only [guardedCopy]
    split
    · next hl =>
      simp only [storeByte, ih (by omega)]
      by_cases he : x = offset d k
      · have hd := (eq_offset_iff_distance d x k hk').mp he
        rw [ite_eq_left he, ite_eq_left (by omega), hd]
      · have hd : distance d x ≠ k := fun h => he ((eq_offset_iff_distance d x k hk').mpr h)
        have hc : distance d x < min (k + 1) len ↔ distance d x < min k len := by omega
        simp [he, hc]
    · next hl =>
      rw [ih (by omega)]
      have hc : distance d x < min (k + 1) len ↔ distance d x < min k len := by omega
      simp [hc]

/-- **The memmove expansion is exact under its bound.** The clamped reads
(`i ≥ len` reads `s + 0`) are never stored. The `len = 0` branch of the C++
skips the reads and is the identity, as `rangeCopy_zero`. -/
theorem expandMemMove_eq {n : Nat} (m ms : Memory n) (d s len : Address n) (K : Nat)
    (hle : len.toNat ≤ K) (hK : K < 2 ^ n) :
    guardedCopy m d len.toNat (movedCells ms s len.toNat) K = rangeCopy m ms d s len := by
  funext x
  rw [guardedCopy_apply m d len.toNat _ K (by omega) x, Nat.min_eq_right hle]
  simp only [rangeCopy, inRange, movedCells, src_offset_distance]
  split
  · simp
  · rfl

/-! ## sea-guard-null-memhavoc -/

/-- An abstract pointer (object, offset); null is object 0 at offset 0. -/
structure AbsPtr where
  obj : Nat
  off : Int
  deriving DecidableEq

def AbsPtr.null : AbsPtr := ⟨0, 0⟩

/-- The interpreter's memhavoc under `memhavocNullNoop` (Interpreter.cpp:1603-1608):
a no-op iff the length is nonzero and the pointer is null itself; otherwise
the range havoc `hv` (which is the identity on length 0). -/
def interpHavoc {M : Type} (hv : AbsPtr → Nat → M → M) (p : AbsPtr) (len : Nat) (m : M) : M :=
  if len ≠ 0 ∧ p = AbsPtr.null then m else hv p len m

/-- The guarded program: `cond_br (p == null), ^j(m), ^h; ^h: memhavoc`. -/
def guardedHavoc {M : Type} (hv : AbsPtr → Nat → M → M) (p : AbsPtr) (len : Nat) (m : M) : M :=
  if p = AbsPtr.null then m else hv p len m

/-- **sea-guard-null-memhavoc is exact** (abstract level), given that a
length-0 havoc is the identity (`rangeHavoc_zero`). -/
theorem guardNull_eq {M : Type} (hv : AbsPtr → Nat → M → M)
    (hzero : ∀ p m, hv p 0 m = m) (p : AbsPtr) (len : Nat) (m : M) :
    guardedHavoc hv p len m = interpHavoc hv p len m := by
  unfold guardedHavoc interpHavoc
  by_cases hp : p = AbsPtr.null
  · by_cases hl : len = 0
    · subst hl; simp [hp, hzero]
    · simp [hp, hl]
  · simp [hp]

end SeaM.Passes
