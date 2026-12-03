-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Syntax

/-! Congruence for every term constructor and the two recursive operand lists.
All relations compare observable values; metadata is never inspected. -/
namespace SeaM.Pointer

def Entries.ObsEquiv {n : Nat} (P : Environment n → Prop) (a b : Entries n) : Prop :=
  ∀ ρ, P ρ → ∀ k, a.lookup ρ k = b.lookup ρ k

def Indices.ObsEquiv {n : Nat} (P : Environment n → Prop) (a b : Indices n) : Prop :=
  ∀ ρ, P ρ → a.eval ρ = b.eval ρ

theorem Term.ObsEquiv.refl {n : Nat} {s : PTy} (P : Environment n → Prop)
    (a : Term n s) : Term.ObsEquiv P a a := fun _ _ => rfl

theorem Term.ObsEquiv.symm {n : Nat} {s : PTy} {P : Environment n → Prop}
    {a b : Term n s} (h : Term.ObsEquiv P a b) : Term.ObsEquiv P b a :=
  fun ρ hp => (h ρ hp).symm

theorem Term.ObsEquiv.trans {n : Nat} {s : PTy} {P Q : Environment n → Prop}
    {a b c : Term n s} (h1 : Term.ObsEquiv P a b) (h2 : Term.ObsEquiv Q b c) :
    Term.ObsEquiv (fun ρ => P ρ ∧ Q ρ) a c :=
  fun ρ h => (h1 ρ h.1).trans (h2 ρ h.2)

theorem Term.ObsEquiv.weaken {n : Nat} {s : PTy} {P Q : Environment n → Prop}
    {a b : Term n s} (h : Term.ObsEquiv P a b) (hp : ∀ ρ, Q ρ → P ρ) :
    Term.ObsEquiv Q a b := fun ρ hq => h ρ (hp ρ hq)

theorem Term.ObsEquiv.ite_congr {n : Nat} {s : PTy} {P : Environment n → Prop}
    {c c' : Term n .bool} {t t' e e' : Term n s}
    (hc : Term.ObsEquiv P c c') (ht : Term.ObsEquiv P t t') (he : Term.ObsEquiv P e e') :
    Term.ObsEquiv P (.ite c t e) (.ite c' t' e') := by
  intro ρ h
  have hc' := hc ρ h
  have ht' := ht ρ h
  have he' := he ρ h
  simp only [observe] at hc'
  simp only [Term.eval, hc', observe_ite, ht', he']

theorem Term.ObsEquiv.eq_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.eq a b) (.eq a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.ult_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.ult a b) (.ult a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.add_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.add a b) (.add a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sub_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.sub a b) (.sub a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.mul_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.mul a b) (.mul a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.udiv_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.udiv a b) (.udiv a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sdiv_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.sdiv a b) (.sdiv a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.urem_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.urem a b) (.urem a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.srem_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.srem a b) (.srem a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.bvAnd_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.bvAnd a b) (.bvAnd a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.bvOr_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.bvOr a b) (.bvOr a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.bvXor_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.bvXor a b) (.bvXor a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.shl_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.shl a b) (.shl a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.lshr_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.lshr a b) (.lshr a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.ashr_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.ashr a b) (.ashr a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sext_congr {n : Nat} {P : Environment n → Prop} {bits : Nat} (k : Nat)
    {v v' : Term n (.bv bits)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.sext k v) (.sext k v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_v']

theorem Term.ObsEquiv.zext_congr {n : Nat} {P : Environment n → Prop} {bits : Nat} (k : Nat)
    {v v' : Term n (.bv bits)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.zext k v) (.zext k v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_v']

theorem Term.ObsEquiv.ne_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.ne a b) (.ne a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.ule_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.ule a b) (.ule a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.ugt_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.ugt a b) (.ugt a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.uge_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.uge a b) (.uge a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.slt_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.slt a b) (.slt a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sle_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.sle a b) (.sle a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sgt_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.sgt a b) (.sgt a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.sge_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.sge a b) (.sge a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.umulNoOverflow_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.umulNoOverflow a b) (.umulNoOverflow a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.smulNoOverflow_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.smulNoOverflow a b) (.smulNoOverflow a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.smulNoUnderflow_congr {n : Nat} {P : Environment n → Prop} {bits : Nat}
    {a a' : Term n (.bv bits)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv bits)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.smulNoUnderflow a b) (.smulNoUnderflow a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.boolNot_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    : Term.ObsEquiv P (.boolNot a) (.boolNot a') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  simp only [observe, Term.eval, h_a']

theorem Term.ObsEquiv.boolAnd_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n .bool} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.boolAnd a b) (.boolAnd a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.boolOr_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n .bool} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.boolOr a b) (.boolOr a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.boolImpl_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n .bool} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.boolImpl a b) (.boolImpl a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.boolEq_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n .bool} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.boolEq a b) (.boolEq a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.boolNe_congr {n : Nat} {P : Environment n → Prop}
    {a a' : Term n .bool} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n .bool} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.boolNe a b) (.boolNe a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.extract_congr {n : Nat} {P : Environment n → Prop} {bits : Nat} (start len : Nat)
    {v v' : Term n (.bv bits)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.extract start len v) (.extract start len v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_v']

theorem Term.ObsEquiv.concat_congr {n : Nat} {P : Environment n → Prop} {hi lo : Nat}
    {a a' : Term n (.bv hi)} (h_a : Term.ObsEquiv P a a')
    {b b' : Term n (.bv lo)} (h_b : Term.ObsEquiv P b b')
    : Term.ObsEquiv P (.concat a b) (.concat a' b') := by
  intro ρ h
  have h_a' := h_a ρ h
  simp only [observe] at h_a'
  have h_b' := h_b ρ h
  simp only [observe] at h_b'
  simp only [observe, Term.eval, h_a', h_b']

theorem Term.ObsEquiv.cast_congr {n : Nat} {P : Environment n → Prop} {bits bits' : Nat} (castEq : bits = bits')
    {v v' : Term n (.bv bits)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.cast castEq v) (.cast castEq v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_v']

theorem Term.ObsEquiv.addr_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    : Term.ObsEquiv P (.addr p) (.addr p') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_p']

theorem Term.ObsEquiv.toInt_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    : Term.ObsEquiv P (.toInt p) (.toInt p') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_p']

theorem Term.ObsEquiv.toBits_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    : Term.ObsEquiv P (.toBits p) (.toBits p') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_p']

theorem Term.ObsEquiv.fromInt_congr {n : Nat} {P : Environment n → Prop}
    {v v' : Term n (.bv n)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.fromInt v) (.fromInt v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, addr_fromRaw, h_v']

theorem Term.ObsEquiv.fromBits_congr {n : Nat} {P : Environment n → Prop}
    {v v' : Term n (.bv n)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.fromBits v) (.fromBits v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, addr_fromRaw, h_v']

theorem Term.ObsEquiv.ptrEq_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {q q' : Term n .ptr} (h_q : Term.ObsEquiv P q q')
    : Term.ObsEquiv P (.ptrEq p q) (.ptrEq p' q') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_q' := h_q ρ h
  simp only [observe] at h_q'
  simp only [observe, Term.eval, Pointer.ptrEq, h_p', h_q']

theorem Term.ObsEquiv.unitOverlap_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {q q' : Term n .ptr} (h_q : Term.ObsEquiv P q q')
    : Term.ObsEquiv P (.unitOverlap p q) (.unitOverlap p' q') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_q' := h_q ρ h
  simp only [observe] at h_q'
  simp only [observe, Term.eval, Pointer.ptrEq, h_p', h_q']

theorem Term.ObsEquiv.diff_congr {n : Nat} {P : Environment n → Prop}
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {q q' : Term n .ptr} (h_q : Term.ObsEquiv P q q')
    : Term.ObsEquiv P (.diff p q) (.diff p' q') := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_q' := h_q ρ h
  simp only [observe] at h_q'
  simp only [observe, Term.eval, h_p', h_q']

theorem Term.ObsEquiv.index_congr {n : Nat} {P : Environment n → Prop} (c k : Int) (flag : IndexFlag)
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {xs xs' : Indices n} (h_xs : Indices.ObsEquiv P xs xs')
    : Term.ObsEquiv P (.index p xs c k flag) (.index p' xs' c k flag) := by
  intro ρ h
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_xs' := h_xs ρ h
  simp only [observe, Term.eval, Value.addr_add, h_p', h_xs']

theorem Term.ObsEquiv.offset_congr {n : Nat} {P : Environment n → Prop} (c k : Int)
    {xs xs' : Indices n} (h_xs : Indices.ObsEquiv P xs xs')
    : Term.ObsEquiv P (.offset xs c k) (.offset xs' c k) := by
  intro ρ h
  have h_xs' := h_xs ρ h
  simp only [observe, Term.eval, h_xs']

theorem Term.ObsEquiv.constMem_congr {n : Nat} {P : Environment n → Prop}
    {v v' : Term n (.bv 8)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.constMem v) (.constMem v') := by
  intro ρ h
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_v']

theorem Term.ObsEquiv.select_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    : Term.ObsEquiv P (.select m p) (.select m' p') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_m', h_p']

theorem Term.ObsEquiv.store_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {v v' : Term n (.bv 8)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.store m p v) (.store m' p' v') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_m', h_p', h_v']

theorem Term.ObsEquiv.mset_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {l l' : Term n (.bv n)} (h_l : Term.ObsEquiv P l l')
    {v v' : Term n (.bv 8)} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.mset m p l v) (.mset m' p' l' v') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_l' := h_l ρ h
  simp only [observe] at h_l'
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_m', h_p', h_l', h_v']

theorem Term.ObsEquiv.mcopy_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {ms ms' : Term n .memory} (h_ms : Term.ObsEquiv P ms ms')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {q q' : Term n .ptr} (h_q : Term.ObsEquiv P q q')
    {l l' : Term n (.bv n)} (h_l : Term.ObsEquiv P l l')
    : Term.ObsEquiv P (.mcopy m ms p q l) (.mcopy m' ms' p' q' l') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_ms' := h_ms ρ h
  simp only [observe] at h_ms'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_q' := h_q ρ h
  simp only [observe] at h_q'
  have h_l' := h_l ρ h
  simp only [observe] at h_l'
  simp only [observe, Term.eval, h_m', h_ms', h_p', h_q', h_l']

theorem Term.ObsEquiv.mhavoc_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {mh mh' : Term n .memory} (h_mh : Term.ObsEquiv P mh mh')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {l l' : Term n (.bv n)} (h_l : Term.ObsEquiv P l l')
    : Term.ObsEquiv P (.mhavoc m mh p l) (.mhavoc m' mh' p' l') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_mh' := h_mh ρ h
  simp only [observe] at h_mh'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_l' := h_l ρ h
  simp only [observe] at h_l'
  simp only [observe, Term.eval, h_m', h_mh', h_p', h_l']


/-- Congruence for `mfill`: the memory and the destination may be replaced. -/
theorem Term.ObsEquiv.mfill_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p') (data : List Byte)
    : Term.ObsEquiv P (.mfill m p data) (.mfill m' p' data) := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_m', h_p']
theorem Term.ObsEquiv.smap_congr {n : Nat} {P : Environment n → Prop}
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {es es' : Entries n} (h_es : Entries.ObsEquiv P es es')
    : Term.ObsEquiv P (.smap m p es) (.smap m' p' es') := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_es' := h_es ρ h
  simp only [observe, Term.eval, h_m', h_p', h_es']

theorem Term.ObsEquiv.wselect_congr {n : Nat} {P : Environment n → Prop} (w : Width n) (al : Nat)
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    : Term.ObsEquiv P (.wselect w m p al) (.wselect w m' p' al) := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  simp only [observe, Term.eval, h_m', h_p']

theorem Term.ObsEquiv.wstore_congr {n : Nat} {P : Environment n → Prop} (w : Width n) (al : Nat)
    {m m' : Term n .memory} (h_m : Term.ObsEquiv P m m')
    {p p' : Term n .ptr} (h_p : Term.ObsEquiv P p p')
    {v v' : Term n (.bv (8*w.bytes))} (h_v : Term.ObsEquiv P v v')
    : Term.ObsEquiv P (.wstore w m p v al) (.wstore w m' p' v' al) := by
  intro ρ h
  have h_m' := h_m ρ h
  simp only [observe] at h_m'
  have h_p' := h_p ρ h
  simp only [observe] at h_p'
  have h_v' := h_v ρ h
  simp only [observe] at h_v'
  simp only [observe, Term.eval, h_m', h_p', h_v']

theorem Entries.ObsEquiv.nil {n : Nat} (P : Environment n → Prop) :
    Entries.ObsEquiv P (.nil : Entries n) .nil := fun _ _ _ => rfl

theorem Entries.ObsEquiv.cons {n : Nat} {P : Environment n → Prop} (off : Int)
    {v v' : Term n (.bv 8)} {es es' : Entries n}
    (hv : Term.ObsEquiv P v v') (hes : Entries.ObsEquiv P es es') :
    Entries.ObsEquiv P (.cons off v es) (.cons off v' es') := by
  intro ρ h k
  have hv' := hv ρ h
  simp only [observe] at hv'
  simp only [Entries.lookup, hv', hes ρ h k]

theorem Indices.ObsEquiv.nil {n : Nat} (P : Environment n → Prop) :
    Indices.ObsEquiv P (.nil : Indices n) .nil := fun _ _ => rfl

theorem Indices.ObsEquiv.cons {n : Nat} {P : Environment n → Prop} (stride : Int)
    {v v' : Term n (.bv n)} {xs xs' : Indices n}
    (hv : Term.ObsEquiv P v v') (hxs : Indices.ObsEquiv P xs xs') :
    Indices.ObsEquiv P (.cons v stride xs) (.cons v' stride xs') := by
  intro ρ h
  have hv' := hv ρ h
  simp only [observe] at hv'
  simp only [Indices.eval, hv', hxs ρ h]

end SeaM.Pointer
