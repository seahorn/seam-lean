-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Consumers

namespace SeaM.Pointer.CompanionExpr

/-- Transport any observed consumer equation through the extended compiler. -/
theorem consumer_compiled {n : Nat} {s : PTy} (a b : CompanionExpr n s)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (h : observe s (a.eval ρ κ) = observe s (b.eval ρ κ)) :
    a.compile.eval σ (eraseKeyedEnv κ) = b.compile.eval σ (eraseKeyedEnv κ) := by
  rw [compile_correct _ ρ σ hρ κ, compile_correct _ ρ σ hρ κ, h]

theorem unitOverlap_eq_ptrEq {n : Nat} (p q : CompanionExpr n .ptr)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (unitOverlap p q).eval ρ κ = (ptrEq p q).eval ρ κ := rfl

/-- Index flags remain promises, not premises silently asserted by evaluation. -/
theorem index_exact_address {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (xs : Indices n) (c k : Int) (flag : IndexFlag)
    (ρ : Environment n) (κ : KeyedEnv n) :
    ((index (exactLoad m key bits) xs c k flag).eval ρ κ).addr =
      bits.eval ρ + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k) := by
  simp only [eval, Value.addr_add, exact_address]

theorem index_exactLoad_ite {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (xs : Indices n) (c k : Int) (flag : IndexFlag)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (index (exactLoad m key bits) xs c k flag).eval ρ κ =
      (ite (guard m key bits) (index (.read m key) xs c k flag)
        (index (.fromBits (.bvTerm bits)) xs c k flag)).eval ρ κ := by
  cases hg : (guard m key bits).eval ρ κ <;> simp [exactLoad, eval, hg]

theorem index_exact_cell {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (xs : Indices n) (c k : Int) (flag : IndexFlag)
    (ρ : Environment n) (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true) :
    (index (exactLoad m key bits) xs c k flag).eval ρ κ =
      (index (.read m key) xs c k flag).eval ρ κ := by
  simp only [eval]
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem select_exactLoad_ite {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select data (exactLoad m key bits)).eval ρ κ =
      (ite (guard m key bits) (select data (.read m key))
        (select data (.fromBits (.bvTerm bits)))).eval ρ κ := by
  cases hg : (guard m key bits).eval ρ κ <;> simp [exactLoad, eval, hg]

/-- Exact-mode data reads always use the data address, even with a stale cell. -/
theorem select_exact_is_bits {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select data (exactLoad m key bits)).eval ρ κ = data.eval ρ κ (bits.eval ρ) := by
  simp only [eval, exact_address]

theorem store_exact_is_bits {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (v : CompanionExpr n (.bv 8)) (ρ : Environment n) (κ : KeyedEnv n) :
    (store data (exactLoad m key bits) v).eval ρ κ =
      storeByte (data.eval ρ κ) (bits.eval ρ) (v.eval ρ κ) := by
  simp only [eval, exact_address]

theorem select_exact_cell {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true) :
    (select data (exactLoad m key bits)).eval ρ κ = (select data (.read m key)).eval ρ κ := by
  simp only [eval]
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem store_exact_cell {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (v : CompanionExpr n (.bv 8)) (ρ : Environment n) (κ : KeyedEnv n)
    (hg : (guard m key bits).eval ρ κ = true) :
    (store data (exactLoad m key bits) v).eval ρ κ = (store data (.read m key) v).eval ρ κ := by
  simp only [eval]
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

/-- Preserve the guard through both indexing and the access; do not assert it. -/
theorem select_index_exact_ite {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (xs : Indices n) (c k : Int) (flag : IndexFlag)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select data (index (exactLoad m key bits) xs c k flag)).eval ρ κ =
      (ite (guard m key bits) (select data (index (.read m key) xs c k flag))
        (select data (index (.fromBits (.bvTerm bits)) xs c k flag))).eval ρ κ := by
  change data.eval ρ κ ((index (exactLoad m key bits) xs c k flag).eval ρ κ).addr = _
  rw [index_exactLoad_ite]
  cases hg : (guard m key bits).eval ρ κ <;> simp only [eval, hg] <;> rfl

theorem select_index_exact_compiled {n : Nat} (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (xs : Indices n) (c k : Int) (flag : IndexFlag)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (select data (index (exactLoad m key bits) xs c k flag)).compile.eval σ (eraseKeyedEnv κ) =
      data.eval ρ κ (bits.eval ρ + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k)) := by
  rw [compile_correct _ ρ σ hρ κ]
  change data.eval ρ κ ((index (exactLoad m key bits) xs c k flag).eval ρ κ).addr = _
  rw [index_exact_address]

/-- Data ROW keeps its alias test explicit; no object disjointness is assumed. -/
theorem row_unit {n : Nat} (data : CompanionExpr n .memory)
    (p q : CompanionExpr n .ptr) (v : CompanionExpr n (.bv 8))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select (store data p v) q).eval ρ κ =
      (ite (unitOverlap p q) v (select data q)).eval ρ κ := by
  change storeByte (data.eval ρ κ) (p.eval ρ κ).addr (v.eval ρ κ) (q.eval ρ κ).addr =
    (if Pointer.ptrEq (p.eval ρ κ) (q.eval ρ κ) then v.eval ρ κ else data.eval ρ κ (q.eval ρ κ).addr)
  by_cases h : (p.eval ρ κ).addr = (q.eval ρ κ).addr
  · simp [storeByte, Pointer.ptrEq, h]
  · simp [storeByte, Pointer.ptrEq, h, Ne.symm h]

theorem row_unit_compiled {n : Nat} (data : CompanionExpr n .memory)
    (p q : CompanionExpr n .ptr) (v : CompanionExpr n (.bv 8))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (select (store data p v) q).compile.eval σ (eraseKeyedEnv κ) =
      (ite (unitOverlap p q) v (select data q)).compile.eval σ (eraseKeyedEnv κ) :=
  consumer_compiled _ _ ρ σ hρ κ (row_unit data p q v ρ κ)

/-- The bounds are on the actual access addresses, including any indexing. -/
theorem row_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (data : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv 8)) (ρ : Environment n) (κ : KeyedEnv n)
    (hp : rangeCond A.base (p.eval ρ κ).addr A.size 1)
    (hq : rangeCond B.base (q.eval ρ κ).addr B.size 1) :
    (select (store data p v) q).eval ρ κ = (select data q).eval ρ κ := by
  rw [row_unit]
  have h := ptrEq_objects A B hreg p q ρ κ hp hq
  change (if (unitOverlap p q).eval ρ κ then v.eval ρ κ else _) = _
  rw [unitOverlap_eq_ptrEq, h]
  rfl

theorem row_objects_compiled {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (data : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv 8)) (ρ : Environment n) (σ : Env n)
    (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (hp : rangeCond A.base (p.eval ρ κ).addr A.size 1)
    (hq : rangeCond B.base (q.eval ρ κ).addr B.size 1) :
    (select (store data p v) q).compile.eval σ (eraseKeyedEnv κ) =
      (select data q).compile.eval σ (eraseKeyedEnv κ) :=
  consumer_compiled _ _ ρ σ hρ κ (row_objects A B hreg data p q v ρ κ hp hq)

end SeaM.Pointer.CompanionExpr
