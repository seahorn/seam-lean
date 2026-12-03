-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Matchers
import SeaM.Pointer.Decide.WideRelation
import SeaM.Pointer.Index.StrideCollector
import SeaM.Pointer.Decide.Witnesses

/-! Tests and negative controls for the matcher models (`offsetDiff`,
`wideRelation`'s numerals, R-STRIDE's gcd collector). -/
namespace SeaM.Pointer.MatcherExamples

open SeaM.Pointer

/-! ### `wideRelation` numerals at 4-bit addresses -/

-- read 2 bytes at +1 inside a 4-byte write at +0: Sub at byte 1
example : wideRelNum 4 4 2 0 1 = (.sub, 1) := by decide
-- the same span: Hit
example : wideRelNum 4 4 4 3 3 = (.hit, 0) := by decide
-- write [14, 16) and read [0, 2): kk = 2 >= 2, back = 14 >= 2: Skip
example : wideRelNum 4 2 2 14 0 = (.skip, 0) := by decide
-- write [15, 17) wraps onto 0 and overlaps the read [0, 4) only partly:
-- kk = 1 (kk + r = 5 > w, kk < w), back = 15 (back + w = 17 > r): Unknown
example : wideRelNum 4 2 4 15 0 = (.unknown, 0) := by decide
-- the write of 2 at +3 inside the read of 4 at +1: Super at byte 2
example : wideRelNum 4 2 4 3 1 = (.super, 2) := by decide

/-- Pin of the C++ answer: Skip needs both circular bounds. Write [14, 16), read
[0, 16) at 4 bits: `kk = 2 ≥ w = 2` holds, but the read covers the write
(`back = 14 < r = 16`); the C++ answers Super at byte 14, not Skip. -/
example : wideRelNum 4 2 16 14 0 = (.super, 14) := by decide

/-! ### The gcd collector needs one key per term (`KeySound`) -/

/-- A key that merges every index term (one key for `x` and `y`). -/
def mergeKey : Term 8 (.bv 8) → Nat := fun _ => 0

abbrev mx : Term 8 (.bv 8) := .var (.bv 8) 1
abbrev my : Term 8 (.bv 8) := .var (.bv 8) 2
def mBase : Term 8 .ptr := .fromBits (.bv 16)
/-- `b[2x + 3y]`, nusw. -/
def mNode : Term 8 .ptr := .index mBase (.cons mx 2 (.cons my 3 .nil)) 0 0 .nusw

/-- `x = 1`, `y = 0`. -/
def mEnv : Environment 8
  | .bv w, 1 => BitVec.ofNat w 1
  | .bv w, _ => BitVec.ofNat w 0
  | .bool, _ => false
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

/-- The collector with the merging key sums the strides of `x` and `y` into
one coefficient: `g = 5`. -/
example : coefGcd (collectCoef mergeKey (.cons mx 2 (.cons my 3 .nil))) = 5 := by decide

/-- **Negative control: the gcd collector needs one key per term**
(`KeySound`). With the merging key, R-STRIDE fires for the entry `b + 2`
(`g = 5 ∤ 2`), yet in `mEnv` the read is at `16 + 2 * 1 + 3 * 0 = b + 2`, with
the node's promise holding there. The C++ map is keyed by the term node, so
this cannot happen there. -/
theorem merged_keys_wrong (maxLeaves : Nat) (hm : 1 ≤ maxLeaves) (ap : Bool) :
    strideApartEntry mergeKey ptrCodeEq maxLeaves ap mBase 16 16 2 (.leaf mNode) = some false ∧
      (mNode.eval mEnv).addr = (mBase.eval mEnv).addr + BitVec.ofInt 8 2 ∧
      IndexPromise mBase (.cons mx 2 (.cons my 3 .nil)) 0 .nusw mEnv := by
  have : ¬ maxLeaves < 1 := by omega
  refine ⟨?_, by decide, ?_⟩
  · simp [strideApartEntry, strideLeaf, ATree.leaves, mNode, Indices.isNil, ptrCodeEq_self,
      collectCoef, addCoef, coefGcd, mergeKey, this]
  · constructor <;> simp [mBase, mEnv, Indices.productsFit, indexFits,
      Indices.integerSum, indexInteger, Term.eval, fromRaw, Value.addr]

/-- The merging key is not `KeySound`: `x` and `y` differ in `mEnv`. -/
theorem mergeKey_not_sound : ¬ KeySound mergeKey := by
  intro h
  have := h mx my rfl mEnv
  revert this
  decide

/-- The collector on distinct keys keeps the strides apart: `gcd(2, 3) = 1`,
which divides everything, so R-STRIDE does not fire. -/
example : Nat.gcd (2 : Int).natAbs (Nat.gcd (3 : Int).natAbs 0) = 1 := by decide

/-- Strides of one term are summed (C++ `coef[x] += s`): `x*4 + x*(-2)` has the
coefficient 2, and `g = 2` excludes odd `d`. -/
example : Nat.gcd ((4 : Int) + -2).natAbs 0 = 2 := by decide

/-! ### `mem.in-exact`: the numeral difference is reduced once, mod `2^n` -/

/-- `modPow2Sub` of the numerals 1 and 15 at 4 bits is 2 (`1 - 15 = -14`). -/
example : modPow2Sub 4 1 15 = 2 := by decide
example : (BitVec.ofNat 4 1 : Address 4) - BitVec.ofNat 4 15 = BitVec.ofInt 4 ((1 - 15) % 2 ^ 4) := by
  decide

end SeaM.Pointer.MatcherExamples
