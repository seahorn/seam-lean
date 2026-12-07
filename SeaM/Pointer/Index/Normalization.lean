-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Promises

/-! Index normalization preserves addresses. Retaining a flag through constant
folding additionally preserves its IndexPromise. These equations do not certify
a C++ recognizer or its representation of integer constants. -/
namespace SeaM.Pointer.IndexNormalization


/-- Production's "pairs inner first": concatenation of index lists. -/
def Indices.append {n : Nat} : Indices n → Indices n → Indices n
  | .nil, ys => ys
  | .cons x s xs, ys => .cons x s (Indices.append xs ys)

theorem Indices.eval_append {n : Nat} (xs ys : Indices n) (ρ : Environment n) :
    (Indices.append xs ys).eval ρ = xs.eval ρ + ys.eval ρ := by
  cases xs with
  | nil => simp [Indices.append, Indices.eval]
  | cons x s xs => simp [Indices.append, Indices.eval, Indices.eval_append xs ys ρ, BitVec.add_assoc]
termination_by xs

theorem Indices.integerSum_append {n : Nat} (f : IndexFlag) (ρ : Environment n)
    (xs ys : Indices n) :
    (Indices.append xs ys).integerSum f ρ = xs.integerSum f ρ + ys.integerSum f ρ := by
  cases xs with
  | nil => simp [Indices.append, Indices.integerSum]
  | cons x s xs => simp [Indices.append, Indices.integerSum, Indices.integerSum_append f ρ xs ys, Int.add_assoc]
termination_by xs

theorem Indices.productsFit_append {n : Nat} (f : IndexFlag) (ρ : Environment n)
    (xs ys : Indices n) :
    (Indices.append xs ys).productsFit f ρ ↔ xs.productsFit f ρ ∧ ys.productsFit f ρ := by
  cases xs with
  | nil => simp [Indices.append, Indices.productsFit]
  | cons x s xs => simp [Indices.append, Indices.productsFit, Indices.productsFit_append f ρ xs ys, and_assoc]
termination_by xs

/-- ptrindex.fold, address side: a numeral index `v` at any position, read as any
integer `z` with `ofInt z = v` (signed for nusw/plain, unsigned for nuw: both
readings satisfy the hypothesis), folds into c as c + s*z. Flags inert. -/
theorem index_fold {n : Nat} (b : Term n .ptr) (pre post : Indices n)
    (v : BitVec n) (z s c k : Int) (f g : IndexFlag) (hv : BitVec.ofInt n z = v) :
    Term.ObsEquiv (fun _ => True)
      (.index b (Indices.append pre (.cons (.bv v) s post)) c k f)
      (.index b (Indices.append pre post) (c + s * z) k g) := by
  intro ρ _
  subst hv
  simp only [observe, Term.eval, Value.addr_add, Indices.eval_append, Indices.eval,
    BitVec.ofInt_add, BitVec.ofInt_mul]
  ac_rfl

/-- The modPow2 reduction of c on an unflagged node (and of c+K elsewhere):
a constant is read modulo 2^n. -/
theorem index_constant_mod {n : Nat} (b : Term n .ptr) (xs : Indices n) (c k : Int)
    (f : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (.index b xs c k f) (.index b xs (c % (2 ^ n : Nat)) k f) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, Int.emod_emod_of_dvd]

/-- ptrindex.fold, promise side: the old node's promise implies the folded node's
promise when the numeral is read with the flag's own interpretation
(signed for nusw, unsigned for nuw). The representability check production
applies to c' (fold-dropped-flags) is about the n-bit storage of c, not about
this implication: with c : Int unbounded, the promise transfers without it. -/
theorem indexPromise_fold {n : Nat} (b : Term n .ptr) (pre post : Indices n)
    (v : BitVec n) (s c : Int) (f : IndexFlag) (ρ : Environment n)
    (h : IndexPromise b (Indices.append pre (.cons (.bv v) s post)) c f ρ) :
    IndexPromise b (Indices.append pre post) (c + s * indexInteger f v) f ρ := by
  have hsum : (Indices.append pre post).integerSum f ρ + (c + s * indexInteger f v) =
      (Indices.append pre (.cons (.bv v) s post)).integerSum f ρ + c := by
    simp only [Indices.integerSum_append, Indices.integerSum, Term.eval]
    rw [Int.mul_comm (indexInteger f v) s]
    ac_rfl
  refine ⟨h.positive_width, ?_, ?_, ?_⟩
  · have hp := (Indices.productsFit_append f ρ _ _).mp h.products
    simp only [Indices.productsFit] at hp
    exact (Indices.productsFit_append f ρ _ _).mpr ⟨hp.1, hp.2.2⟩
  · rw [hsum]; exact h.total
  · rw [hsum]; exact h.address

/-- ptrindex.merge: an (unflagged) node over an (unflagged) node is one node,
pairs inner first, c and K summed. Address equation; valid for any flags, so the
production restriction to unflagged nodes is about promises, not addresses
(PointerIndexChainExamples.folded_promise_invalid shows a merged flagged
promise can be false). -/
theorem index_merge {n : Nat} (b : Term n .ptr) (xs ys : Indices n)
    (c1 k1 c2 k2 : Int) (f1 f2 g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index (.index b xs c1 k1 f1) ys c2 k2 f2)
      (.index b (Indices.append xs ys) (c1 + c2) (k1 + k2) g) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add, Indices.eval_append, BitVec.ofInt_add]
  ac_rfl

/-- ptrindex.base-num, flat-sum form (a bit-vector base, the unit-driver shape):
the numeral addend of the base goes into c. -/
theorem index_base_num {n : Nat} (r : Term n (.bv n)) (v : BitVec n) (xs : Indices n)
    (c k : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index (.fromBits (.add r (.bv v))) xs c k f)
      (.index (.fromBits r) xs (c + v.toNat) k g) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add, addr_fromRaw, BitVec.ofInt_add]
  have : BitVec.ofInt n (v.toNat : Int) = v := by simp
  rw [this]
  ac_rfl

/-- ptrindex.base-num, pointer form: under the pointer sort a flat pointer sum
`b + v` is a constant-only node, so base-num is merge with an empty inner list. -/
theorem index_base_num_node {n : Nat} (b : Term n .ptr) (v : Int) (xs : Indices n)
    (c k : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index (.index b .nil v 0 f) xs c k g)
      (.index b xs (c + v) k g) := by
  have h := index_merge b .nil xs v 0 c k f g g
  simpa [Indices.append, Int.add_comm] using h

/-- ptrindex.trivial: a node that adds nothing (c + K = 0 mod 2^n, no index) is its
base. Here even the Value (base, displacement, metadata) is unchanged. -/
theorem index_trivial {n : Nat} (b : Term n .ptr) (c k : Int) (f : IndexFlag)
    (h : BitVec.ofInt n (c + k) = 0) :
    ∀ ρ : Environment n, (Term.index b .nil c k f).eval ρ = b.eval ρ := by
  intro ρ
  have h1 : BitVec.ofInt n c + BitVec.ofInt n k = 0 := by rw [← BitVec.ofInt_add, h]
  simp [Term.eval, Indices.eval, Value.add, h1]

theorem index_trivial_obs {n : Nat} (b : Term n .ptr) (c k : Int) (f : IndexFlag)
    (h : BitVec.ofInt n (c + k) = 0) :
    Term.ObsEquiv (fun _ => True) (.index b .nil c k f) b := by
  intro ρ _
  rw [index_trivial b c k f h ρ]

/-- `y * s + (m + ((0 - y) * s + p)) = m + p`, and the mirrored order. -/
private theorem cancel_neg_sum {n : Nat} (X S M P : BitVec n) :
    X * S + (M + ((0 - X) * S + P)) = M + P ∧ (0 - X) * S + (M + (X * S + P)) = M + P := by
  have h0 : (0 : BitVec n) - X = -X := by simp
  rw [h0, BitVec.neg_mul]
  generalize X * S = Y
  constructor
  · rw [← BitVec.add_assoc, BitVec.add_comm Y M, BitVec.add_assoc M, ← BitVec.add_assoc Y,
      BitVec.add_right_neg, BitVec.zero_add]
  · rw [← BitVec.add_assoc, BitVec.add_comm (-Y) M, BitVec.add_assoc M, ← BitVec.add_assoc (-Y),
      BitVec.add_left_neg, BitVec.zero_add]

/-- ptrindex.cancel-neg (sea-mlir ad732ed `include/sea/Expr/SeaMRules.hh`,
`ptrIndex`): the pairs `(x, s)` and `(0 - x, s)` of one node, with the same
stride, add `x * s - x * s = 0` modulo `2^n`; both are dropped, the other pairs
keep their order, `c` and `K` are unchanged. Address equation for any flags; the
C++ fires only on an unflagged node with more than one pair and keeps it
unflagged (a promise reads the integer sum, which the drop changes by a
multiple of `2^n`). The C++ matches the term `x` itself and removes one pair at
a time. Control: `SeaM.Pointer.IndexChainExamples.cancelNeg_stride_needed`
(the strides must agree). -/
theorem index_cancel_neg {n : Nat} (b : Term n .ptr) (pre mid post : Indices n)
    (x : Term n (.bv n)) (s c k : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index b (Indices.append pre (.cons x s (Indices.append mid (.cons (.sub (.bv 0) x) s post))))
        c k f)
      (.index b (Indices.append pre (Indices.append mid post)) c k g) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add, Indices.eval_append, Indices.eval]
  rw [(cancel_neg_sum _ _ _ _).1]

/-- ptrindex.cancel-neg with `(0 - x, s)` before `(x, s)`. -/
theorem index_cancel_neg_rev {n : Nat} (b : Term n .ptr) (pre mid post : Indices n)
    (x : Term n (.bv n)) (s c k : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index b (Indices.append pre (.cons (.sub (.bv 0) x) s (Indices.append mid (.cons x s post))))
        c k f)
      (.index b (Indices.append pre (Indices.append mid post)) c k g) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add, Indices.eval_append, Indices.eval]
  rw [(cancel_neg_sum _ _ _ _).2]


end SeaM.Pointer.IndexNormalization
