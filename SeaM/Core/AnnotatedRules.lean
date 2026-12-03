-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Rewrite

/-! Derived annotated result shapes. Bridges manipulate mathematical metadata;
they do not authorize a production pass to invent a trusted fact. -/
namespace SeaM

theorem Derivation.annotatedHit {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (readAlign writeAlign : Nat) :
    Derivation n (fun ρ => distance (i.eval ρ) (j.eval ρ) = 0)
      (.awselect w (.awstore w m i v writeAlign) j readAlign) v := by
  apply Derivation.assuming (fun _ h => And.intro True.intro (And.intro True.intro h))
  exact .trans (.rule (.eraseReadAlign w _ j readAlign))
    (.trans (.under (.wselectMem w j) (.rule (.eraseWriteAlign w m i v writeAlign)))
      (.rule (.hitEqual w m i j v)))

theorem Derivation.annotatedSub {n : Nat} (w r : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (k : Nat) (hk : k + r.bytes ≤ w.bytes) (readAlign writeAlign : Nat) :
    Derivation n (fun ρ => distance (i.eval ρ) (j.eval ρ) = k)
      (.awselect r (.awstore w m i v writeAlign) j readAlign)
      (.extract (8 * k) (8 * r.bytes) v) := by
  apply Derivation.assuming (fun _ h => And.intro True.intro (And.intro True.intro h))
  exact .trans (.rule (.eraseReadAlign r _ j readAlign))
    (.trans (.under (.wselectMem r j) (.rule (.eraseWriteAlign w m i v writeAlign)))
      (.rule (.sub w r m i j v k hk)))

/-- Congruence proves ROW independently of annotation truth, preserving metadata. -/
theorem Derivation.annotatedCongruent {n : Nat} (w : Width n) (hd : w.bytes ∣ 2 ^ n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (readAlign writeAlign : Nat) :
    Derivation n (fun ρ => (i.eval ρ).toNat % w.bytes = (j.eval ρ).toNat % w.bytes)
      (.awselect w (.awstore w m i v writeAlign) j readAlign)
      (.ite (.eq i j) v (.awselect w m j readAlign)) := by
  apply Derivation.assuming
    (fun _ h => And.intro True.intro (And.intro True.intro (And.intro h True.intro)))
  exact .trans (.rule (.eraseReadAlign w _ j readAlign))
    (.trans (.under (.wselectMem w j) (.rule (.eraseWriteAlign w m i v writeAlign)))
      (.trans (.rule (.congruent w hd m i j v))
        (.under (.iteElse (.eq i j) v) (.rule (.attachReadAlign w m j readAlign)))))

/-- Skipping a writer preserves the read's own alignment; no writer promise is copied. -/
theorem Derivation.annotatedSkip {n : Nat} (w r : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (readAlign writeAlign : Nat) :
    Derivation n (fun ρ => w.bytes ≤ distance (i.eval ρ) (j.eval ρ) ∧
      r.bytes ≤ distance (j.eval ρ) (i.eval ρ))
      (.awselect r (.awstore w m i v writeAlign) j readAlign)
      (.awselect r m j readAlign) := by
  apply Derivation.assuming (fun _ h => And.intro True.intro (And.intro True.intro (And.intro h True.intro)))
  exact .trans (.rule (.eraseReadAlign r _ j readAlign))
    (.trans (.under (.wselectMem r j) (.rule (.eraseWriteAlign w m i v writeAlign)))
      (.trans (.rule (.skip w r m i j v)) (.rule (.attachReadAlign r m j readAlign))))

/-- The same read address occurs in both arms, so each receives its own promise. -/
theorem Derivation.annotatedReadIte {n : Nat} (w : Width n)
    (c : Expr n .bool) (m₁ m₂ : Expr n .memory) (a : Expr n (.bv n)) (al : Nat) :
    Derivation n (fun _ => True) (.awselect w (.ite c m₁ m₂) a al)
      (.ite c (.awselect w m₁ a al) (.awselect w m₂ a al)) := by
  apply Derivation.assuming (fun _ _ => And.intro True.intro (And.intro True.intro (And.intro True.intro True.intro)))
  exact .trans (.rule (.eraseReadAlign w _ a al))
    (.trans (.rule (.readIte w c m₁ m₂ a))
      (.trans (.under (.iteThen c (.wselect w m₂ a)) (.rule (.attachReadAlign w m₁ a al)))
        (.under (.iteElse c (.awselect w m₁ a al)) (.rule (.attachReadAlign w m₂ a al)))))

/-- Byte fragments carry no promise from the wide parent access. -/
theorem Derivation.annotatedSplitRead {n : Nat} (w : Width n)
    (m : Expr n .memory) (a : Expr n (.bv n)) (al : Nat) :
    Derivation n (fun _ => True) (.awselect w m a al) (Expr.readBytes m a w.bytes) := by
  apply Derivation.assuming (fun _ _ => And.intro True.intro True.intro)
  exact .trans (.rule (.eraseReadAlign w m a al)) (.rule (.splitRead w m a))

/-- The disabled/ineligible W-BYTE-IN branch still expands the annotated writer. -/
theorem Derivation.annotatedExpandWrite {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (al : Nat) :
    Derivation n (fun _ => True) (.select (.awstore w m i v al) j)
      (.select (Expr.writeBytes m i v w.bytes) j) := by
  apply Derivation.assuming (fun _ _ => And.intro True.intro True.intro)
  exact .trans (.under (.selectMem j) (.rule (.eraseWriteAlign w m i v al)))
    (.under (.selectMem j) (.rule (.expandWrite w m i v)))

/-- The corrected W-BYTE-IN rule covers strict and full-circle widths. -/
theorem Derivation.fixedByteIn {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (al : Nat) :
    Derivation n (fun _ => True) (.select (.awstore w m i v al) j)
      (Expr.byteInFixed w m i j v) :=
  .rule (.byteInFixed w m i j v al)

/-- The result shape using the production branch test, on host-admitted widths. -/
theorem Derivation.productionByteIn {n : Nat} (w : Width n)
    (m : Expr n .memory) (i j : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes)))
    (al : Nat) (hhost : w.bytes < 2 ^ 64) :
    Derivation n (fun _ => True) (.select (.awstore w m i v al) j)
      (Expr.byteInProduction w m i j v) := by
  rw [Expr.byteInProduction_eq_fixed w m i j v hhost]
  exact fixedByteIn w m i j v al

end SeaM
