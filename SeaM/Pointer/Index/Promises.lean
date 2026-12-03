-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer

/-- Integer interpretation of an already address-width index. Plain has no
promise; unsigned interpretation is merely a choice for its modular bridge. -/
def indexInteger {n : Nat} (f : IndexFlag) (x : BitVec n) : Int :=
  match f with
  | .nusw => x.toInt
  | _ => x.toNat

@[simp] theorem indexInteger_bits {n : Nat} (f : IndexFlag) (x : BitVec n) :
    BitVec.ofInt n (indexInteger f x) = x := by
  cases f <;> simp [indexInteger]

def Indices.integerSum {n : Nat} (f : IndexFlag) (ρ : Environment n) : Indices n → Int
  | .nil => 0
  | .cons x s xs => indexInteger f (x.eval ρ) * s + xs.integerSum f ρ

/-- Integer expressions reduce to the existing modular evaluator. -/
theorem Indices.integerSum_bits {n : Nat} (xs : Indices n) (f : IndexFlag)
    (ρ : Environment n) : BitVec.ofInt n (xs.integerSum f ρ) = xs.eval ρ := by
  cases xs with
  | nil => rfl
  | cons x s xs =>
      simp only [integerSum, BitVec.ofInt_add, BitVec.ofInt_mul, indexInteger_bits, Indices.integerSum_bits xs f ρ,
        Indices.eval]

/-- Products and total offset use signed bounds for nusw, unsigned bounds for nuw.
Plain is intentionally not an eligible promise. -/
def indexFits (n : Nat) (f : IndexFlag) (z : Int) : Prop :=
  match f with
  | .plain => False
  | .nusw => -(2 ^ (n-1) : Int) ≤ z ∧ z < 2 ^ (n-1)
  | .nuw => 0 ≤ z ∧ z < (2^n : Nat)

def Indices.productsFit {n : Nat} (f : IndexFlag) (ρ : Environment n) : Indices n → Prop
  | .nil => True
  | .cons x s xs => indexFits n f (indexInteger f (x.eval ρ) * s) ∧ xs.productsFit f ρ

/-- The frontend's order-free promises. K is deliberately absent: a derived byte
address needs its own in-space fact. These are assumptions on an executed access,
never consequences of merely having a flag in the syntax. -/
structure IndexPromise {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c : Int) (f : IndexFlag) (ρ : Environment n) : Prop where
  positive_width : 0 < n
  products : xs.productsFit f ρ
  total : indexFits n f (xs.integerSum f ρ + c)
  address : 0 ≤ ((b.eval ρ).addr.toNat : Int) + (xs.integerSum f ρ + c) ∧
    ((b.eval ρ).addr.toNat : Int) + (xs.integerSum f ρ + c) < (2^n : Nat)

/-- Integer address including the derived byte offset K. -/
def indexAddress {n : Nat} (b : Term n .ptr) (xs : Indices n) (c k : Int)
    (f : IndexFlag) (ρ : Environment n) : Int :=
  (b.eval ρ).addr.toNat + (xs.integerSum f ρ + c) + k

theorem Term.index_address_bits {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) (ρ : Environment n) :
    ((.index b xs c k f : Term n .ptr).eval ρ).addr =
      BitVec.ofInt n (indexAddress b xs c k f ρ) := by
  simp [Term.eval, Value.addr_add, indexAddress, BitVec.ofInt_add,
    Indices.integerSum_bits, BitVec.add_assoc]

/-- Exact unsigned interpretation requires both bounds, including when K is negative. -/
theorem Term.index_address_exact {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) (ρ : Environment n)
    (h : 0 ≤ indexAddress b xs c k f ρ ∧ indexAddress b xs c k f ρ < (2^n : Nat)) :
    (((.index b xs c k f : Term n .ptr).eval ρ).addr.toNat : Int) =
      indexAddress b xs c k f ρ := by
  rw [Term.index_address_bits, BitVec.toNat_ofInt, Int.emod_eq_of_lt h.1 h.2]
  exact Int.toNat_of_nonneg h.1

theorem IndexPromise.address_exact {n : Nat} {b : Term n .ptr} {xs : Indices n}
    {c : Int} {f : IndexFlag} {ρ : Environment n} (h : IndexPromise b xs c f ρ) :
    (((.index b xs c 0 f : Term n .ptr).eval ρ).addr.toNat : Int) =
      indexAddress b xs c 0 f ρ := by
  apply Term.index_address_exact
  simpa [indexAddress] using h.address

end SeaM.Pointer
