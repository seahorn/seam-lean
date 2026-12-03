-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer.Term

theorem toInt_ite {n : Nat} (c : Term n .bool) (p q : Term n .ptr) :
    ObsEquiv (fun _ => True) (.toInt (.ite c p q)) (.ite c (.toInt p) (.toInt q)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem addr_ite {n : Nat} (c : Term n .bool) (p q : Term n .ptr) :
    ObsEquiv (fun _ => True) (.addr (.ite c p q)) (.ite c (.addr p) (.addr q)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem toBits_ite {n : Nat} (c : Term n .bool) (p q : Term n .ptr) :
    ObsEquiv (fun _ => True) (.toBits (.ite c p q)) (.ite c (.toBits p) (.toBits q)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

end SeaM.Pointer.Term
