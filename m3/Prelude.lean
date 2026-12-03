-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Syntax
import Std.Tactic.BVDecide
import Lean

/-! Replay prelude: rewriting lemmas that turn `Term.eval` of a concrete term
into a bit-vector formula for `bv_decide`. The generated replay files paste this
text after their imports. -/
namespace SeaM.Pointer.Replay

/-- A memory over 8-bit addresses read from a 2048-bit vector: cell `a` is
bits `8a .. 8a+7`. -/
def memOf (M : BitVec 2048) : Memory 8 :=
  fun a => (M >>> ((a.setWidth 2048) <<< 3)).setWidth 8

/-- The 2048-bit image of a memory: cell `k` in bits `8k .. 8k+7`. -/
def bitsOf (m : Memory 8) : BitVec 2048 :=
  packLE (fun k => m (BitVec.ofNat 8 k)) 256

theorem shift_toNat {W : Nat} (h : 11 ≤ W) (a : BitVec 8) :
    ((a.setWidth W) <<< 3).toNat = 8 * a.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by omega), Nat.shiftLeft_eq]
  have h11 : 2 ^ 11 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h
  have : a.toNat * 2 ^ 3 < 2 ^ W := by
    have : a.toNat * 2 ^ 3 < 2 ^ 11 := by omega
    omega
  rw [Nat.mod_eq_of_lt this]; omega

theorem memOf_apply (M : BitVec 2048) (a : BitVec 8) :
    memOf M a = M.extractLsb' (8 * a.toNat) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [memOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    shift_toNat (W := 2048) (by decide)]

theorem memOf_bitsOf (m : Memory 8) : memOf (bitsOf m) = m := by
  funext a
  have h := byte_packLE (fun k => m (BitVec.ofNat 8 k)) 256 a.toNat a.isLt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [memOf_apply, ← h]
  rfl

/-- Every memory over 8-bit addresses is the image of a 2048-bit vector, so
quantifying over the vector loses no memory. -/
theorem memory_cases (m : Memory 8) : ∃ M, m = memOf M :=
  ⟨bitsOf m, (memOf_bitsOf m).symm⟩

theorem addr_ite {n : Nat} (c : Prop) [Decidable c] (p q : Value n) :
    (if c then p else q).addr = if c then p.addr else q.addr := by
  split <;> rfl

/-- StoreMap lookup with a default, as a chain of conditionals. -/
def lookupD {n : Nat} (ρ : Environment n) (k : Address n) (d : Byte) : Entries n → Byte
  | .nil => d
  | .cons off v es => if k = BitVec.ofInt n off then v.eval ρ else lookupD ρ k d es

theorem lookup_match {n : Nat} (ρ : Environment n) (k : Address n) (d : Byte) (es : Entries n) :
    (match es.lookup ρ k with | some v => v | none => d) = lookupD ρ k d es :=
  match es with
  | .nil => rfl
  | .cons off v es => by
    have ih := lookup_match ρ k d es
    simp only [Entries.lookup, lookupD]
    by_cases hk : k = BitVec.ofInt n off <;> simp only [hk, ↓reduceIte, ih]
termination_by structural es

theorem eval_smap {n : Nat} (ρ : Environment n) (m : Term n .memory) (b : Term n .ptr)
    (es : Entries n) :
    (Term.smap m b es).eval ρ = fun a => lookupD ρ (a - (b.eval ρ).addr) (m.eval ρ a) es := by
  funext a
  simp only [Term.eval]
  exact lookup_match ρ _ _ es

/-! Introduction rules for `Term.ObsEquiv`, one per sort. They state the
observation equality at `Bool` and `BitVec` types, which `bv_decide` reads,
rather than at `Ty.Value`. -/
theorem of_bool {n : Nat} {P : Environment n → Prop} {a b : Term n .bool}
    (h : ∀ ρ, P ρ → @Eq Bool (a.eval ρ) (b.eval ρ)) : Term.ObsEquiv P a b := h
theorem of_bv {n w : Nat} {P : Environment n → Prop} {a b : Term n (.bv w)}
    (h : ∀ ρ, P ρ → @Eq (BitVec w) (a.eval ρ) (b.eval ρ)) : Term.ObsEquiv P a b := h
theorem of_ptr {n : Nat} {P : Environment n → Prop} {a b : Term n .ptr}
    (h : ∀ ρ, P ρ → @Eq (BitVec n) (a.eval ρ).addr (b.eval ρ).addr) : Term.ObsEquiv P a b := h
theorem of_memory {n : Nat} {P : Environment n → Prop} {a b : Term n .memory}
    (h : ∀ ρ, P ρ → ∀ x : BitVec n, @Eq (BitVec 8) (a.eval ρ x) (b.eval ρ x)) :
    Term.ObsEquiv P a b := fun ρ hp => funext (h ρ hp)

theorem writeWide_storeBytes {n w : Nat} (m : Memory n) (a : Address n)
    (v : BitVec (8 * w)) (hw : w ≤ 2 ^ n) :
    writeWide m a v = storeBytes m a v w :=
  (storeBytes_eq_writeWide m a v hw).symm

end SeaM.Pointer.Replay

namespace SeaM.Pointer.Replay
open Lean Elab Command

/-- `replay_firing i in theorem holds ...` elaborates the theorem and prints one
line `REPLAY {json}` with the firing index, `proved` or `error`, the elapsed
milliseconds, the error messages and the axioms of the proved theorem. -/
elab "replay_firing " i:num " in " c:command : command => do
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  let t0 ← IO.monoNanosNow
  elabCommand c
  let t1 ← IO.monoNanosNow
  let fresh := (← get).messages
  modify fun s => { s with messages := saved ++ fresh }
  let mut errors : Array String := #[]
  let mut sorried := false
  for m in fresh.toList do
    let text ← m.data.toString
    if m.severity == .error then errors := errors.push text
    if (text.splitOn "declaration uses `sorry`").length > 1 then sorried := true
  let name := (← getCurrNamespace) ++ `holds
  let env ← getEnv
  let mut axioms : Array String := #[]
  if errors.isEmpty && !sorried && env.contains name then
    let axs ← liftCoreM (Lean.collectAxioms name)
    axioms := axs.map toString
  let status := if errors.isEmpty && !sorried && env.contains name then "proved" else "error"
  let errs := if sorried then errors.push "declaration uses sorry" else errors
  let j := Json.mkObj [("index", toJson i.getNat), ("status", toJson status),
    ("ms", toJson ((t1 - t0) / 1000000)), ("errors", toJson errs), ("axioms", toJson axioms)]
  IO.println s!"REPLAY {j.compress}"

end SeaM.Pointer.Replay
