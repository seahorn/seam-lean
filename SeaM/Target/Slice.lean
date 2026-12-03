-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv

/-! Canonical erased-target scalar equations. -/
namespace SeaM.Target

theorem slice_literal {n w : Nat} (x : BitVec w) (start len : Nat) :
    Equiv (fun _ => True) (.extract start len (.bv x) : Target n (.bv len))
      (.bv (x.extractLsb' start len)) := by
  intro ρ _
  rfl

theorem slice_full {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.extract 0 w x) x := by
  intro ρ _
  simp [Target.eval]

/-- Without this containment premise, the inner slice's padding is observable. -/
theorem slice_nested {n w : Nat} (x : Target n (.bv w))
    (base inner start len : Nat) (h : start + len ≤ inner) :
    Equiv (fun _ => True) (.extract start len (.extract base inner x))
      (.extract (base + start) len x) := by
  intro ρ _
  change ((x.eval ρ).extractLsb' base inner).extractLsb' start len =
    (x.eval ρ).extractLsb' (base + start) len
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  simp [show start + i < inner by omega, Nat.add_assoc]

theorem slice_concat_low {n hi lo : Nat} (a : Target n (.bv hi)) (b : Target n (.bv lo))
    (start len : Nat) (h : start + len ≤ lo) :
    Equiv (fun _ => True) (.extract start len (.concat a b))
      (.extract start len b) := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_of_add_le h

theorem slice_concat_high {n hi lo : Nat} (a : Target n (.bv hi)) (b : Target n (.bv lo))
    (start len : Nat) (h : lo ≤ start) :
    Equiv (fun _ => True) (.extract start len (.concat a b))
      (.extract (start - lo) len a) := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_of_le h

/-- A slice crossing the join takes the low suffix and high prefix. -/
theorem slice_concat_cross {n hi lo : Nat} (a : Target n (.bv hi)) (b : Target n (.bv lo))
    (start len : Nat) (hs : start < lo) (hl : lo < start + len) :
    Equiv (fun _ => True) (.extract start len (.concat a b))
      (.cast (by omega) (.concat (.extract 0 (len - (lo - start)) a)
        (.extract start (lo - start) b))) := by
  intro ρ _
  change (a.eval ρ ++ b.eval ρ).extractLsb' start len = _
  rw [BitVec.extractLsb'_append_eq_ite]
  simp [hs, show ¬ start + len ≤ lo by omega, show start - lo = 0 by omega,
    Target.eval]

theorem concat_literal {n hi lo : Nat} (a : BitVec hi) (b : BitVec lo) :
    Equiv (fun _ => True) (.concat (.bv a) (.bv b) : Target n (.bv (hi+lo)))
      (.bv (a ++ b)) := by
  intro ρ _
  rfl

theorem concat_associate {n a b c : Nat}
    (x : Target n (.bv a)) (y : Target n (.bv b)) (z : Target n (.bv c)) :
    Equiv (fun _ => True) (.concat (.concat x y) z)
      (.cast (by omega) (.concat x (.concat y z))) := by
  intro ρ _
  exact BitVec.append_assoc

theorem concat_adjacent_slices {n w : Nat} (x : Target n (.bv w))
    (start lowLen highLen : Nat) :
    Equiv (fun _ => True)
      (.concat (.extract (start + lowLen) highLen x) (.extract start lowLen x))
      (.extract start (highLen + lowLen) x) := by
  intro ρ _
  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl

/-- Dropping nested containment would change a padded zero into an actual bit. -/
theorem nested_containment_needed :
    ¬ (∀ (x : BitVec 8), (x.extractLsb' 0 1).extractLsb' 1 1 = x.extractLsb' 1 1) := by
  intro h
  have he := h 2
  exact absurd he (by decide)

/-- Inclusive high/low syntax as emitted by production. -/
def prodExtract {n w : Nat} (high low : Nat) (x : Target n (.bv w)) :
    Target n (.bv (high-low+1)) := .extract low (high-low+1) x

theorem prod_extract_extract {n w : Nat} (x : Target n (.bv w))
    (high low innerHigh innerLow : Nat)
    (horder : low ≤ high) (hcontained : high ≤ innerHigh-innerLow) :
    Equiv (fun _ => True) (prodExtract high low (prodExtract innerHigh innerLow x))
      (.extract (low+innerLow) (high-low+1) x) := by
  simpa [prodExtract, Nat.add_comm] using
    slice_nested x innerLow (innerHigh-innerLow+1) low (high-low+1) (by omega)

end SeaM.Target
