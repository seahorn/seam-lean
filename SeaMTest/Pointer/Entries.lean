-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Entries

namespace SeaM.Pointer.EntryExamples

/-- A skipped newest entry exposes the older hit, retaining both premises. -/
theorem skip_then_hit {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (k j : Int) (v u : Term n (.bv 8)) (tail : Entries n) :
    Term.ObsEquiv (fun ρ =>
      (q.eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt n k ∧
      (q.eval ρ).addr = (b.eval ρ).addr + BitVec.ofInt n j)
      (.select (.smap m b (.cons k v (.cons j u tail))) q) u := by
  intro ρ h
  exact (Term.smap_entry_skip m b q k v (.cons j u tail) ρ h.1).trans
    (Term.smap_entry_hit m b q j u tail ρ h.2)

theorem skip_compiled {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (k : Int) (v : Term n (.bv 8)) (tail : Entries n) (ρ : Environment n)
    (h : (q.eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt n k) :
    (Term.select (.smap m b (.cons k v tail)) q).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.select (.smap m b tail) q).erase.expand.lower.eval (eraseEnv ρ) :=
  (Term.smap_entry_skip m b q k v tail).compiled _ _ rfl rfl ρ
    (eraseEnv ρ) (eraseEnv_related ρ) h

/-- Raw offsets 1 and 257 collide; the newest value, not the older one, wins. -/
theorem modular_priority :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap (.constMem (.bv 0)) (.fromBits (.bv 0))
        (.cons 257 (.bv 9) (.cons 1 (.bv 7) .nil))) (.fromBits (.bv 1)))
      (.bv 9 : Term 8 (.bv 8)) := by
  intro ρ _
  exact Term.smap_entry_hit _ _ _ _ _ _ ρ (by change (1 : BitVec 8) = 0 + BitVec.ofInt 8 257; decide)

end SeaM.Pointer.EntryExamples
