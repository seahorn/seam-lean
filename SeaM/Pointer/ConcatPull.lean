-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Reassembly

/-! # `ptr.load-resolve-concat`: the spine substitution

C++ `loadResolveConcat` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:4807-4936`)
splits a loaded pointer `from_bits(concat(b_1, ..., b_k))` on a condition `c`:
on each side every `ite(c, ., .)` along a byte's ite spine takes its branch
(`under`, `SeaMRules.hh:4891-4906`), other ites are rebuilt over the
substituted branches, a non-ite is kept. The result is
`ite(c, from_bits(concat(under(b, true))), from_bits(concat(under(b, false))))`,
then `storedPointer` reassembles a side (`SliceAssembly.resolve`).

`Under c v x x'` is that substitution as a certificate (congruent through
ite and concat); `Under.sound` says it preserves the value whenever
`c = v`, and `Term.concat_pull` is the split. Address-exact, no premise. -/
namespace SeaM.Pointer

inductive Under {n : Nat} (c : Term n .bool) (v : Bool) : {s : PTy} → Term n s → Term n s → Prop where
  | keep {s} (x : Term n s) : Under c v x x
  | takeThen {s} {t e t' : Term n s} : v = true → Under c v t t' → Under c v (.ite c t e) t'
  | takeElse {s} {t e e' : Term n s} : v = false → Under c v e e' → Under c v (.ite c t e) e'
  | ite {s} (d : Term n .bool) {t e t' e' : Term n s} :
      Under c v t t' → Under c v e e' → Under c v (.ite d t e) (.ite d t' e')
  | concat {hi lo} {a a' : Term n (.bv hi)} {b b' : Term n (.bv lo)} :
      Under c v a a' → Under c v b b' → Under c v (.concat a b) (.concat a' b')

theorem Under.sound {n : Nat} {c : Term n .bool} {v : Bool} {s : PTy} {x x' : Term n s}
    (h : Under c v x x') (ρ : Environment n) (hc : c.eval ρ = v) :
    x.eval ρ = x'.eval ρ := by
  induction h with
  | keep => rfl
  | takeThen hv _ ih => simp [Term.eval, hc, hv, ih]
  | takeElse hv _ ih => simp [Term.eval, hc, hv, ih]
  | ite d _ _ iht ihe => simp [Term.eval, iht, ihe]
  | concat _ _ iha ihb => simp [Term.eval, iha, ihb]

theorem Term.concat_pull {n : Nat} (c : Term n .bool) (x xt xe : Term n (.bv n))
    (ht : Under c true x xt) (he : Under c false x xe) :
    Term.ObsEquiv (fun _ => True) (.fromBits x) (.ite c (.fromBits xt) (.fromBits xe)) := by
  intro ρ _
  cases hc : c.eval ρ
  · simp [observe, Term.eval, hc, he.sound ρ hc]
  · simp [observe, Term.eval, hc, ht.sound ρ hc]

end SeaM.Pointer
