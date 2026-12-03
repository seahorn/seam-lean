-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Guards

namespace SeaM.Pointer.IndexGuardExamples

theorem selected_promise (ρ : Environment 8) :
    IndexPromise (.ite (.bool true) (.fromBits (.bv 0)) (.fromBits (.bv 255)))
      .nil 1 .nusw ρ := by
  constructor <;> simp [Indices.productsFit, indexFits, Indices.integerSum,
    Term.eval, fromRaw, Value.addr]

theorem unselected_promise_false (ρ : Environment 8) :
    ¬ IndexPromise (.fromBits (.bv 255)) .nil 1 .nusw ρ := by
  intro h
  have ha := h.address
  simp [Indices.integerSum, Term.eval, fromRaw, Value.addr] at ha

theorem plain_has_no_promise {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c : Int) (ρ : Environment n) : ¬ IndexPromise b xs c .plain ρ := by
  intro h
  exact h.total

theorem pull_compiled {n : Nat} (cond : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) (ρ : Environment n) :
    (Term.index (.ite cond p q) xs c k f).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.ite cond (.index p xs c k f) (.index q xs c k f)).erase.expand.lower.eval (eraseEnv ρ) :=
  (Term.index_base_ite cond p q xs c k f).compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) trivial

end SeaM.Pointer.IndexGuardExamples
