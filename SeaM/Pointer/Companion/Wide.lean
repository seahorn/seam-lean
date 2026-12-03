-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Access

namespace SeaM.Pointer.CompanionExpr

theorem wselect_exact_is_bits {n : Nat} (w : Width n) (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n)) (al : Nat)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (wselect w data (exactLoad m key bits) al).eval ρ κ =
      readWide (data.eval ρ κ) (bits.eval ρ) w.bytes := by
  simp only [eval, exact_address]

theorem wstore_exact_is_bits {n : Nat} (w : Width n) (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (v : CompanionExpr n (.bv (8*w.bytes))) (al : Nat) (ρ : Environment n) (κ : KeyedEnv n) :
    (wstore w data (exactLoad m key bits) v al).eval ρ κ =
      writeWide (data.eval ρ κ) (bits.eval ρ) (v.eval ρ κ) := by
  simp only [eval, exact_address]

theorem wselect_exact_cell {n : Nat} (w : Width n) (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n)) (al : Nat)
    (ρ : Environment n) (κ : KeyedEnv n) (hg : (guard m key bits).eval ρ κ = true) :
    (wselect w data (exactLoad m key bits) al).eval ρ κ =
      (wselect w data (.read m key) al).eval ρ κ := by
  simp only [eval]
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem wstore_exact_cell {n : Nat} (w : Width n) (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (v : CompanionExpr n (.bv (8*w.bytes))) (al : Nat) (ρ : Environment n) (κ : KeyedEnv n)
    (hg : (guard m key bits).eval ρ κ = true) :
    (wstore w data (exactLoad m key bits) v al).eval ρ κ =
      (wstore w data (.read m key) v al).eval ρ κ := by
  simp only [eval]
  rw [(modes_agree_iff_guard m key bits ρ κ).mpr hg]
  rfl

theorem wselect_index_exact_compiled {n : Nat} (w : Width n) (data : CompanionExpr n .memory)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (xs : Indices n) (c k : Int) (flag : IndexFlag) (al : Nat)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (wselect w data (index (exactLoad m key bits) xs c k flag) al).compile.eval σ (eraseKeyedEnv κ) =
      readWide (data.eval ρ κ) (bits.eval ρ + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k)) w.bytes := by
  rw [compile_correct _ ρ σ hρ κ]
  change readWide _ ((index (exactLoad m key bits) xs c k flag).eval ρ κ).addr _ = _
  rw [index_exact_address]

/-- Both whole-span bounds concern the evaluated access addresses. -/
theorem wide_skip_objects {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (w r : Width n) (m : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n)
    (hp : rangeCond A.base (p.eval ρ κ).addr A.size w.bytes)
    (hq : rangeCond B.base (q.eval ρ κ).addr B.size r.bytes) :
    (wselect r (wstore w m p v wal) q ral).eval ρ κ = (wselect r m q ral).eval ρ κ :=
  read_write_separate _ _ _ _ (separate_of_rangeCond A B _ _ w r hreg hp hq)

theorem wide_row_congruent {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : (p.eval ρ κ).addr.toNat % w.bytes = (q.eval ρ κ).addr.toNat % w.bytes) :
    (wselect w (wstore w m p v wal) q ral).eval ρ κ =
      (ite (unitOverlap p q) v (wselect w m q ral)).eval ρ κ := by
  simpa only [eval, Pointer.ptrEq, beq_iff_eq] using
    read_write_congruent (m.eval ρ κ) (p.eval ρ κ).addr (q.eval ρ κ).addr (v.eval ρ κ)
      w.positive w.bounded hd h

theorem wide_row_aligned {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (hw : w.bytes ∣ wal) (hr : w.bytes ∣ ral) (ρ : Environment n) (κ : KeyedEnv n)
    (hp : Aligned (p.eval ρ κ).addr wal) (hq : Aligned (q.eval ρ κ).addr ral) :
    (wselect w (wstore w m p v wal) q ral).eval ρ κ =
      (ite (unitOverlap p q) v (wselect w m q ral)).eval ρ κ :=
  wide_row_congruent w hd m p q v wal ral ρ κ
    ((aligned_of_dvd _ _ _ hw hp).trans (aligned_of_dvd _ _ _ hr hq).symm)

/-- Direct circular byte-in semantics includes a full-circle write without
encoding its length in an address-sized numeral. -/
theorem wide_byte_in {n : Nat} (w : Width n) (m : CompanionExpr n .memory)
    (p q : CompanionExpr n .ptr) (v : CompanionExpr n (.bv (8*w.bytes))) (al : Nat)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select (wstore w m p v al) q).eval ρ κ =
      if distance (p.eval ρ κ).addr (q.eval ρ κ).addr < w.bytes
      then byte (v.eval ρ κ) (distance (p.eval ρ κ).addr (q.eval ρ κ).addr)
      else (select m q).eval ρ κ := rfl

theorem wide_hit {n : Nat} (w : Width n) (m : CompanionExpr n .memory)
    (p : CompanionExpr n .ptr) (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (wselect w (wstore w m p v wal) p ral).eval ρ κ = v.eval ρ κ :=
  read_write_hit _ _ _ w.bounded

theorem wide_sub {n : Nat} (w r : Width n) (m : CompanionExpr n .memory)
    (p q : CompanionExpr n .ptr) (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : distance (p.eval ρ κ).addr (q.eval ρ κ).addr + r.bytes ≤ w.bytes) :
    (wselect r (wstore w m p v wal) q ral).eval ρ κ =
      (v.eval ρ κ).extractLsb' (8 * distance (p.eval ρ κ).addr (q.eval ρ κ).addr) (8*r.bytes) :=
  read_write_sub _ _ _ _ w.bounded h

theorem wide_skip_circular {n : Nat} (w r : Width n) (m : CompanionExpr n .memory)
    (p q : CompanionExpr n .ptr) (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n)
    (hf : w.bytes ≤ distance (p.eval ρ κ).addr (q.eval ρ κ).addr)
    (hb : r.bytes ≤ distance (q.eval ρ κ).addr (p.eval ρ κ).addr) :
    (wselect r (wstore w m p v wal) q ral).eval ρ κ = (wselect r m q ral).eval ρ κ :=
  read_write_skip _ _ _ _ w.positive hf hb

end SeaM.Pointer.CompanionExpr
