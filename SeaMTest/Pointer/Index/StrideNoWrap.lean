-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideNoWrap
import SeaMTest.Core.Premises
import SeaMTest.Pointer.Index.Stride

/-! Controls for `SeaM.Pointer.Index.StrideNoWrap`.

(i) R-STRIDE justified by the header's signed A-NOWRAP (`validation/fuzz/regress/rstride-oob-entry.mlir`; sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:996-1041`): n = 8,
object base 16, size 16, entry `o = 120`, node `ptr.index b [x] strides [24]
offset 8 nusw` with `x = -1` and byte offset `K = -120`. Every check of the
current C++ guard passes, the header's A-NOWRAP holds, and the node is at the
entry: the firing is wrong. Only `o < size` (option (b)) fails, so
`index_ne_entry_in_object` needs it; the integer `ANoWrap` of
`index_ne_entry_cpp` also fails.

(ii) The Ackermann stride pair needs no-wrap at `K ≠ 0`. -/
namespace SeaM.Pointer.StrideNoWrapExamples
open SeaM.Premises SeaM.PremisesExamples StrideExamples

def oobEntryObj : Obj 8 := ⟨16, 16⟩
def oobEntryBase : Term 8 .ptr := .fromBits (.bv 16)
def oobEntryXs : Indices 8 := .cons (.bv 255) 24 .nil
def oobEntryNode : Term 8 .ptr := .index oobEntryBase oobEntryXs 8 (-120) .nusw

theorem oobEntry_promise : IndexPromise oobEntryBase oobEntryXs 8 .nusw env := by
  constructor <;> simp [oobEntryBase, oobEntryXs, Indices.productsFit, indexFits,
    Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]

theorem oobEntry_layout : (oobEntryBase.eval env).addr = oobEntryObj.base ∧ oobEntryObj.fits := by
  refine ⟨by decide, by unfold Obj.fits; decide⟩

/-- C++: `kLo = b + size - 2^n ≤ 0` and `kLo ≤ K ≤ kHi = b`. -/
theorem oobEntry_window :
    (oobEntryObj.base.toNat : Int) + oobEntryObj.size - ((2^8 : Nat) : Int) ≤ -120 ∧
      (-120 : Int) ≤ oobEntryObj.base.toNat := by decide

/-- C++: `bv + o < 2^n`, with `o = numVal ≥ 0`. -/
theorem oobEntry_entry : (0 : Int) ≤ 120 ∧ ((oobEntryBase.eval env).addr.toNat : Int) + 120 < (2^8 : Nat) := by
  decide

/-- The gcd test: `g = 24` divides the index sum and not `o - c - K = 232`. -/
theorem oobEntry_gcd : (24 : Int) ∣ oobEntryXs.integerSum .nusw env ∧ ¬ (24 : Int) ∣ 120 - 8 - (-120) :=
  ⟨Indices.integerSum_dvd oobEntryXs 24 (by simp [oobEntryXs, Indices.stridesDivisible]) .nusw env,
    by decide⟩

/-- The one hypothesis of option (b) that fails. -/
theorem oobEntry_not_in_object : ¬ ((120 : Int) < oobEntryObj.size) := by decide

/-- The node is at the entry `b + 120`. -/
theorem oobEntry_hits : (oobEntryNode.eval env).addr = (oobEntryBase.eval env).addr + BitVec.ofInt 8 120 := by
  decide

/-- So skipping the entry changes the value read (7 vs 0). -/
theorem oobEntry_skip_wrong :
    (Term.select (.smap (.constMem (.bv 0)) oobEntryBase (.cons 120 (.bv 7) .nil)) oobEntryNode).eval env ≠
      (Term.select (.smap (.constMem (.bv 0)) oobEntryBase .nil) oobEntryNode).eval env := by
  decide

/-- Option (b) without `o < size` is false: all its other hypotheses hold here. -/
theorem in_object_needs_entry_bound :
    ¬ (∀ (obj : Obj 8) (b : Term 8 .ptr) (xs : Indices 8) (c k o g : Int) (f : IndexFlag)
        (ρ : Environment 8), obj.fits → IndexPromise b xs c f ρ →
        (b.eval ρ).addr = obj.base →
        ((obj.base.toNat : Int) + obj.size - ((2^8 : Nat) : Int) ≤ k ∧ k ≤ obj.base.toNat) →
        0 ≤ o → g ∣ xs.integerSum f ρ → ¬ g ∣ o-c-k →
        ((Term.index b xs c k f).eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt 8 o) := by
  intro h
  exact h oobEntryObj oobEntryBase oobEntryXs 8 (-120) 120 24 .nusw env oobEntry_layout.2 oobEntry_promise oobEntry_layout.1
    oobEntry_window (by decide) oobEntry_gcd.1 oobEntry_gcd.2 oobEntry_hits

/-- The read at the node is `cxA` of `SeaMTest.Core.Premises` (iv): integer
offset `O + K = -16 + -120`. The header's no-wrap holds for it, the integer
`ANoWrap` does not, so `index_ne_entry_cpp` does not apply. -/
theorem oobEntry_read_access : IndexAccess cxR oobEntryBase oobEntryXs 8 (-120) .nusw env cxA := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [cxA, oobEntryXs, Indices.integerSum, indexInteger, Term.eval]

theorem oobEntry_header_not_integer : HeaderNoWrap cxR cxA ∧ ¬ ANoWrap cxR cxS :=
  ⟨cx_header, cx_not_ANoWrap⟩

/-- Positive case: the same node against the in-object entry `o = 9`
(`o - c - K = 121`, not a multiple of 24) is apart by option (b). -/
theorem oobEntry_in_object_ok :
    (oobEntryNode.eval env).addr ≠ (oobEntryBase.eval env).addr + BitVec.ofInt 8 9 :=
  index_ne_entry_in_object oobEntryObj oobEntry_layout.2 oobEntryBase oobEntryXs 8 (-120) 9 24 .nusw env
    oobEntry_promise oobEntry_layout.1 oobEntry_window (by decide) oobEntry_gcd.1 (by decide)

/-! ## (ii) Ackermann: a `K ≠ 0` pair needs no-wrap

Two nodes over base 0 with no indices: `c = 0, K = -1` (address 255) and
`c = 255, K = 0` (address 255, `nuw`). With `g = 0` the C++ test asks
`D = 256 ≠ 0` and calls them apart. P3 holds for both, so without no-wrap of
the `K ≠ 0` node the rule is wrong. -/

def zeroBase : Term 8 .ptr := .fromBits (.bv 0)

theorem ack_promises :
    IndexPromise zeroBase .nil 0 .nuw env ∧ IndexPromise zeroBase .nil 255 .nuw env := by
  constructor <;> constructor <;> simp [zeroBase, Indices.productsFit, indexFits,
    Indices.integerSum, Term.eval, fromRaw, Value.addr]

theorem ack_gcd_test : (0 : Int) ∣ Indices.integerSum .nuw env (.nil : Indices 8) -
      Indices.integerSum .nuw env .nil ∧ ¬ (0 : Int) ∣ (255 + 0) - (0 + -1) := by
  decide

theorem ack_same_address :
    ((Term.index zeroBase .nil 0 (-1) .nuw).eval env).addr =
      ((Term.index zeroBase .nil 255 0 .nuw).eval env).addr := by decide

/-- The `K ≠ 0` node's integer address is negative: no no-wrap. -/
theorem ack_wraps : indexAddress zeroBase .nil 0 (-1) .nuw env < 0 := by decide

end SeaM.Pointer.StrideNoWrapExamples
