-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Overlap
import SeaM.Core.PremiseUses
import SeaM.MemOps.Wide

/-! # Reads of an `mfill` term at the pointer level

sea-mlir v0.6.1 (cfe9cc3) keeps a fill of a byte memory as one term under
`--seam`, `mfill(M, d, n, data)` (`Term.mfill`, `docs/design/MemFill.md`,
section "SeaM"), and reads through it by these rules
(`include/sea/Expr/SeaMRules.hh`):

| rule | C++ | theorem |
|---|---|---|
| `row.mfill-hit` | `rowFill`, `:6062-6093` | `Term.mfill_hit` |
| `row.mfill-skip` | `rowFill` | `Term.mfill_skip` |
| `row.mfill-skip-disjoint` | `rowFill`, `decideInPair` `:5779-5852` | `Term.mfill_skip_disjoint`, `Term.mfill_skip_ASep`, `Term.mfill_skip_ANull_range`, `Term.mfill_skip_ANull_read` |
| `row.mfill-split` | `rowFillLeaves`, `:6103-6156` | `Term.mfill_split_dst`, `Term.mfill_split_read` |
| `row.mfill-expand` | `rowFill`; `fillStores`, `include/sea/Expr/MemOps.hh:95-119` | `Term.mfill_eq_fillStores`; at the C++ addresses `Term.mfill_eq_fillAddr` (`SeaM.Pointer.MemFillReading`) |
| `wide.mfill-hit` | `rowWideMemOp`, `:2789-2880` | `Term.wselect_mfill_hit` |
| `wide.mfill-skip` | `rowWideMemOp` | `Term.wselect_mfill_skip` |
| `wide.mfill-skip-disjoint` | `rowWideMemOp` | `Term.wselect_mfill_skip_disjoint`, `Term.wselect_mfill_skip_ASep`, `Term.wselect_mfill_skip_ANull_range`, `Term.wselect_mfill_skip_ANull_read` |
| `mem.fill-replicate` | `memOp`, `:6217-6229` | `Term.mfill_replicate`, `Term.mfill_splat` |
| boundary | `MemOpTranslator`, `MemOps.hh:602-617` | `Term.select_mfill_readEq` |

Every decided rule takes the decision as a hypothesis on the evaluated
addresses: the read at `d + k` for a numeral `k` (`decideIn`'s exact offset,
by same-base cancellation or by `mem.in-layout`, the layout fact of an erased
segment), or the read outside the fill's range. The skips under A-SEP and
A-NULL state the decisions `cmp.diff-base`, `arm.skip` and
`cmp.size0-vacuous` through `Covered`, as `Term.mset_skip_ASep` does. The
length bounds are the op verifier's `0 < n < 2^w` (`sea::verifyMemFillData`),
which the rules rely on and the exporter checks (`fillLengthOk`). `rowFill` and
the mem.fill-replicate rule check `fillLengthOk`; `rowWideMemOp`
(`include/sea/Expr/SeaMRules.hh:2789-2880` at sea-mlir cfe9cc3) does not. The wide
rules rely on the term invariant that the fill length is `data.length`, and
`Term.mfill` has no separate length. -/
namespace SeaM.Pointer
open SeaM.Premises

variable {n : Nat}

/-! ## Byte reads (`rowFill`) -/

/-- `row.mfill-hit`: a read at `d + k` with `k` below the length is data byte `k`
(`rangeFill_offset_hit`; RangeExpr form `RangeFill.hit_sound` with one byte). -/
theorem Term.mfill_hit (m : Term n .memory) (d j : Term n .ptr) (data : List Byte) (k : Nat)
    (hk : k < data.length) (hn : k < 2 ^ n) :
    Term.ObsEquiv (fun ρ => (j.eval ρ).addr = SeaM.offset (d.eval ρ).addr k)
      (.select (.mfill m d data) j) (.bv data[k]) := by
  intro ρ hj
  simp only [observe, Term.eval, hj]
  exact rangeFill_offset_hit _ _ data k hk hn

/-- `row.mfill-skip`: a read at `d + k` with `k` at or past the length, `k < 2^n`,
reads the memory below (`RangeFill.skip_sound` with one byte). -/
theorem Term.mfill_skip (m : Term n .memory) (d j : Term n .ptr) (data : List Byte) (k : Nat)
    (hk : data.length ≤ k) (hn : k < 2 ^ n) :
    Term.ObsEquiv (fun ρ => (j.eval ρ).addr = SeaM.offset (d.eval ρ).addr k)
      (.select (.mfill m d data) j) (.select m j) := by
  intro ρ hj
  simp only [observe, Term.eval, hj]
  apply rangeFill_skip
  rw [distance_offset_self _ _ hn]
  omega

/-- `row.mfill-skip-disjoint`: a read outside the circular range of the fill reads
the memory below (`RangeFill.skip_disjoint_sound` with one byte). The decision is
the hypothesis; the premise-based ones are below. -/
theorem Term.mfill_skip_disjoint (m : Term n .memory) (d j : Term n .ptr) (data : List Byte)
    (hl : data.length < 2 ^ n) :
    Term.ObsEquiv
      (fun ρ => ¬ inRange (d.eval ρ).addr (BitVec.ofNat n data.length) (j.eval ρ).addr)
      (.select (.mfill m d data) j) (.select m j) := by
  intro ρ hj
  exact rangeFill_skip_inRange _ _ _ data hl hj

/-- `row.mfill-skip-disjoint` by `cmp.diff-base` or `arm.skip` under A-SEP: the fill
writes its range through provenance `pd`, the read is through `pj ≠ pd`. -/
theorem Term.mfill_skip_ASep (S : Environment n → AccessSet n) (pd pj : Nat) (hne : pd ≠ pj)
    (m : Term n .memory) (d j : Term n .ptr) (data : List Byte) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧
        Covered (S ρ) pd (some .write) (d.eval ρ).addr data.length ∧
        ∃ k, Covered (S ρ) pj k (j.eval ρ).addr 1)
      (.select (.mfill m d data) j) (.select m j) := by
  intro ρ ⟨hsep, hd, k, hj⟩
  have hs := hsep.separate hd hj hne
  simp only [observe, Term.eval]
  apply rangeFill_skip
  have := hs 0 (by decide)
  rwa [offset_zero] at this

/-- `row.mfill-skip-disjoint` by `cmp.size0-vacuous` under A-NULL, range side: a
fill range through an object of size `0` is empty. -/
theorem Term.mfill_skip_ANull_range (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (pd : Nat) (m : Term n .memory) (d j : Term n .ptr)
    (data : List Byte) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ (R ρ pd).size = 0 ∧
        ∃ k, Covered (S ρ) pd k (d.eval ρ).addr data.length)
      (.select (.mfill m d data) j) (.select m j) := by
  intro ρ ⟨hnull, h0, k, hd⟩
  have := hnull.covered_width_zero hd h0
  simp only [observe, Term.eval]
  apply rangeFill_skip
  omega

/-- `row.mfill-skip-disjoint` by `cmp.size0-vacuous` under A-NULL, read side: a
read through an object of size `0` is not executed (vacuous). -/
theorem Term.mfill_skip_ANull_read (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (pj : Nat) (m : Term n .memory) (d j : Term n .ptr)
    (data : List Byte) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ (R ρ pj).size = 0 ∧
        ∃ k, Covered (S ρ) pj k (j.eval ρ).addr 1)
      (.select (.mfill m d data) j) (.select m j) := by
  intro ρ ⟨hnull, h0, k, hj⟩
  exact (hnull.not_covered hj h0 (by decide)).elim

/-- `row.mfill-split`, destination side: a read of a fill at an ite destination is
the ite of the reads (exact). Each leaf is then decided by the rules above. -/
theorem Term.mfill_split_dst {P : Environment n → Prop} (m : Term n .memory)
    (c : Term n .bool) (d₁ d₂ j : Term n .ptr) (data : List Byte) :
    Term.ObsEquiv P (.select (.mfill m (.ite c d₁ d₂) data) j)
      (.ite c (.select (.mfill m d₁ data) j) (.select (.mfill m d₂ data) j)) := by
  intro ρ _
  simp only [observe, Term.eval]
  split <;> rfl

/-- `row.mfill-split`, read side: a read at an ite address is the ite of the reads. -/
theorem Term.mfill_split_read {P : Environment n → Prop} (m : Term n .memory)
    (c : Term n .bool) (d j₁ j₂ : Term n .ptr) (data : List Byte) :
    Term.ObsEquiv P (.select (.mfill m d data) (.ite c j₁ j₂))
      (.ite c (.select (.mfill m d data) j₁) (.select (.mfill m d data) j₂)) := by
  intro ρ _
  simp only [observe, Term.eval]
  split <;> rfl

/-! ## Wide reads (`rowWideMemOp`) -/

/-- `wide.mfill-hit`: a wide read of `r` bytes at `d + k` inside the data is the
little-endian numeral of data bytes `k … k + r - 1` (`RangeFill.hit_sound`). -/
theorem Term.wselect_mfill_hit (r : Width n) (al : Nat) (m : Term n .memory) (d j : Term n .ptr)
    (data : List Byte) (k : Nat) (hk : k + r.bytes ≤ data.length) (hn : k + r.bytes ≤ 2 ^ n) :
    Term.ObsEquiv (fun ρ => (j.eval ρ).addr = SeaM.offset (d.eval ρ).addr k)
      (.wselect r (.mfill m d data) j al) (.bv (fillValue data k r.bytes)) := by
  intro ρ hj
  simp only [observe, Term.eval, hj]
  exact wide_fill_hit _ _ data k r.bytes hk hn

/-- `wide.mfill-skip`: a wide read at `d + k` past the data that does not wrap reads
the memory below (`RangeFill.skip_sound`). -/
theorem Term.wselect_mfill_skip (r : Width n) (al : Nat) (m : Term n .memory) (d j : Term n .ptr)
    (data : List Byte) (k : Nat) (hk : data.length ≤ k) (hn : k + r.bytes ≤ 2 ^ n) :
    Term.ObsEquiv (fun ρ => (j.eval ρ).addr = SeaM.offset (d.eval ρ).addr k)
      (.wselect r (.mfill m d data) j al) (.wselect r m j al) := by
  intro ρ hj
  simp only [observe, Term.eval, hj]
  exact wide_fill_skip _ _ data k r.bytes hk hn

/-- `wide.mfill-skip-disjoint`: a wide read whose span misses the fill's range
reads the memory below (`RangeFill.skip_disjoint_sound`). -/
theorem Term.wselect_mfill_skip_disjoint (r : Width n) (al : Nat) (m : Term n .memory)
    (d j : Term n .ptr) (data : List Byte) (hl : data.length < 2 ^ n) :
    Term.ObsEquiv
      (fun ρ => RangeDisjoint (d.eval ρ).addr (BitVec.ofNat n data.length) (j.eval ρ).addr r.bytes)
      (.wselect r (.mfill m d data) j al) (.wselect r m j al) := by
  intro ρ hj
  exact wide_fill_skip_of_disjoint _ _ _ data r.bytes hl hj

/-- Footprint separation from the fill is a skip of the whole read. -/
theorem readWide_fill_separate (m : Memory n) (d a : Address n) (data : List Byte) (r : Nat)
    (h : Separate d data.length a r) : readWide (rangeFill m d data) a r = readWide m a r :=
  packLE_congr _ _ r fun i hi => rangeFill_skip m d _ data (h i hi)

/-- `wide.mfill-skip-disjoint` under A-SEP: the whole read span is covered through
`pj ≠ pd`. -/
theorem Term.wselect_mfill_skip_ASep (S : Environment n → AccessSet n) (pd pj : Nat)
    (hne : pd ≠ pj) (r : Width n) (al : Nat) (m : Term n .memory) (d j : Term n .ptr)
    (data : List Byte) :
    Term.ObsEquiv (fun ρ => ASep (S ρ) ∧
        Covered (S ρ) pd (some .write) (d.eval ρ).addr data.length ∧
        ∃ k, Covered (S ρ) pj k (j.eval ρ).addr r.bytes)
      (.wselect r (.mfill m d data) j al) (.wselect r m j al) := by
  intro ρ ⟨hsep, hd, k, hj⟩
  exact readWide_fill_separate _ _ _ data r.bytes (hsep.separate hd hj hne)

/-- `wide.mfill-skip-disjoint` under A-NULL, range side. -/
theorem Term.wselect_mfill_skip_ANull_range (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (pd : Nat) (r : Width n) (al : Nat) (m : Term n .memory)
    (d j : Term n .ptr) (data : List Byte) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ (R ρ pd).size = 0 ∧
        ∃ k, Covered (S ρ) pd k (d.eval ρ).addr data.length)
      (.wselect r (.mfill m d data) j al) (.wselect r m j al) := by
  intro ρ ⟨hnull, h0, k, hd⟩
  have hz := hnull.covered_width_zero hd h0
  exact readWide_fill_separate _ _ _ data r.bytes fun i _ => by omega

/-- `wide.mfill-skip-disjoint` under A-NULL, read side (vacuous). -/
theorem Term.wselect_mfill_skip_ANull_read (R : Environment n → Registry n)
    (S : Environment n → AccessSet n) (pj : Nat) (r : Width n) (al : Nat) (m : Term n .memory)
    (d j : Term n .ptr) (data : List Byte) :
    Term.ObsEquiv (fun ρ => ANull (R ρ) (S ρ) ∧ (R ρ pj).size = 0 ∧
        ∃ k, Covered (S ρ) pj k (j.eval ρ).addr r.bytes)
      (.wselect r (.mfill m d data) j al) (.wselect r m j al) := by
  intro ρ ⟨hnull, h0, k, hj⟩
  exact (hnull.not_covered hj h0 r.positive).elim

/-! ## The store expansion (`row.mfill-expand`) -/

/-- The stores a fill expands into (`fillStores`, `include/sea/Expr/MemOps.hh:95-119` at
sea-mlir cfe9cc3): byte `i` of the data stored at `addr i`, in order, the first innermost.
The C++ address of byte `i` is `d` for `i = 0` and `addressPlus(d, i)` otherwise; `addr` is
any family of pointer terms with those addresses (`Term.mfill_eq_fillStores`). Start at `0`. -/
def Term.fillStores (m : Term n .memory) (addr : Nat → Term n .ptr) :
    Nat → List Byte → Term n .memory
  | _, [] => m
  | i, b :: bs => Term.fillStores (.store m (addr i) (.bv b)) addr (i + 1) bs

theorem Term.eval_fillStores (ρ : Environment n) (m : Term n .memory) (addr : Nat → Term n .ptr)
    (d : Address n) (i : Nat) (data : List Byte)
    (ha : ∀ k, i ≤ k → k < i + data.length → ((addr k).eval ρ).addr = SeaM.offset d k) :
    (Term.fillStores m addr i data).eval ρ = SeaM.fillStores (m.eval ρ) d i data := by
  induction data generalizing m i with
  | nil => rfl
  | cons b bs ih =>
    simp only [Term.fillStores, SeaM.fillStores]
    rw [ih]
    · simp only [Term.eval, ha i (Nat.le_refl _) (by simp)]
    · intro k hk hk'; exact ha k (by omega) (by simp at hk' ⊢; omega)

/-- **`row.mfill-expand`**: a fill is the in-order chain of its byte stores whenever byte
`i`'s address is `d + i` (`RangeExpr.eval_mfill_eq_fillStores` at the pointer level). The
bound `data.length ≤ 2 ^ n` holds under the verifier's. -/
theorem Term.mfill_eq_fillStores (m : Term n .memory) (d : Term n .ptr)
    (addr : Nat → Term n .ptr) (data : List Byte) (h : data.length ≤ 2 ^ n) :
    Term.ObsEquiv
      (fun ρ => ∀ i, i < data.length → ((addr i).eval ρ).addr = SeaM.offset (d.eval ρ).addr i)
      (.mfill m d data) (Term.fillStores m addr 0 data) := by
  intro ρ ha
  simp only [observe]
  rw [Term.eval_fillStores ρ m addr (d.eval ρ).addr 0 data (fun k _ hk => ha k (by omega))]
  exact rangeFill_eq_fillStores _ _ data h

/-- A read of the expansion: what `row.mfill-expand` rewrites the read to. -/
theorem Term.select_mfill_expand (m : Term n .memory) (d j : Term n .ptr)
    (addr : Nat → Term n .ptr) (data : List Byte) (h : data.length ≤ 2 ^ n) :
    Term.ObsEquiv
      (fun ρ => ∀ i, i < data.length → ((addr i).eval ρ).addr = SeaM.offset (d.eval ρ).addr i)
      (.select (.mfill m d data) j) (.select (Term.fillStores m addr 0 data) j) :=
  Term.ObsEquiv.select_congr (Term.mfill_eq_fillStores m d addr data h) (Term.ObsEquiv.refl _ j)

/-! ## Replicate (`mem.fill-replicate`) -/

/-- **`mem.fill-replicate`**: a fill of `k` copies of byte `v` is
`mset(M, d, k, v)` (`rangeFill_replicate`; `k < 2^n`). -/
theorem Term.mfill_replicate {P : Environment n → Prop} (m : Term n .memory) (d : Term n .ptr)
    (k : Nat) (v : Byte) (hk : k < 2 ^ n) :
    Term.ObsEquiv P (.mfill m d (List.replicate k v)) (.mset m d (.bv (BitVec.ofNat n k)) (.bv v)) := by
  intro ρ _
  simp only [observe, Term.eval]
  exact rangeFill_replicate _ _ k v hk

/-- The replicate rule as the C++ tests it (`fillSplat` and `fillLengthOk`): every byte
of the data is `v`, and the length is the data's. -/
theorem Term.mfill_splat {P : Environment n → Prop} (m : Term n .memory) (d : Term n .ptr)
    (data : List Byte) (v : Byte) (hv : ∀ b ∈ data, b = v) (h : data.length < 2 ^ n) :
    Term.ObsEquiv P (.mfill m d data) (.mset m d (.bv (BitVec.ofNat n data.length)) (.bv v)) := by
  have hd : data = List.replicate data.length v := List.eq_replicate_iff.mpr ⟨rfl, hv⟩
  intro ρ hp
  have := Term.mfill_replicate (P := P) m d data.length v h ρ hp
  rwa [← hd] at this

/-! ## The boundary (`MemOpTranslator`) -/

/-- `lookup(k)` (`fillLookup`, `include/sea/Expr/MemOps.hh:176-194` at sea-mlir cfe9cc3)
as a pointer-level term over the offset `k`. -/
def Term.fillLookup (k : Term n (.bv n)) : Nat → List Byte → Term n (.bv 8)
  | _, [] => .bv 0
  | _, [b] => .bv b
  | i, b :: bs => .ite (.eq k (.bv (BitVec.ofNat n i))) (.bv b) (Term.fillLookup k (i + 1) bs)

theorem Term.eval_fillLookup (ρ : Environment n) (k : Term n (.bv n)) (i : Nat)
    (data : List Byte) : (Term.fillLookup k i data).eval ρ = SeaM.fillLookup (k.eval ρ) i data := by
  induction data generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs => simp only [Term.fillLookup, Term.eval, ih, SeaM.fillLookup, beq_iff_eq]

/-- **The boundary of a fill read** (`MemOpTranslator`, `include/sea/Expr/MemOps.hh:602-617`
at sea-mlir cfe9cc3): with `k = PTR_DIFF(j, d)`, a read of the fill is
`ite(k <u n, lookup(k), select(M, j))` (`rangeFill_readEq`). -/
theorem Term.select_mfill_readEq {P : Environment n → Prop} (m : Term n .memory)
    (d j : Term n .ptr) (data : List Byte) (h : data.length < 2 ^ n) :
    Term.ObsEquiv P (.select (.mfill m d data) j)
      (.ite (.ult (.diff j d) (.bv (BitVec.ofNat n data.length)))
        (Term.fillLookup (.diff j d) 0 data) (.select m j)) := by
  intro ρ _
  simp only [observe, Term.eval, Term.eval_fillLookup]
  rw [rangeFill_readEq _ _ _ _ h]
  simp

end SeaM.Pointer
