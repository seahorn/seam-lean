-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.Ackermann
import SeaM.Boundary.Subst

/-! # Which arrays the Ackermann lowering may lower: `analyze`

sea-mlir cfe9cc3, `include/sea/Expr/Ackermann.hh`, `Ackermannizer::analyze`
(`:608-654`): an array constant is lowered iff every occurrence of it is the
array operand of a `select` (`:635`: an array constant that is a kid of any
other node, or at another position, or the root, is `bad`); the array must be
`bv → bv` and the query binder-free (`:641-649`). `Target` memories are
`bv n → bv 8` and `Target` has no binders, so the check here is `bad`.

`SeaM.Boundary.Ackermann` states its results over an abstract query meaning
`φ σ ν` of the scalar model `σ` and the read values `ν`: it assumes that the
query depends on a lowered array only through its reads. This file discharges
that assumption for `Target` queries:

* `lowEval`: the meaning of the lowered query (`lower`, `:683-741`): a select of
  a lowered array is its read constant, keyed by the array and the index
  term (hash-consing; merging reads with equal linear forms is exact,
  `SeaM.Boundary.Linear.shared_eq`).
* `lowEval_of_solution`: with the read constants equal to the reads of the
  model, the lowered meaning is the original one (no premise).
* `eval_updLow_of_solution`: **if `analyze` lowers only arrays that are not
  `bad`**, the original query with *any* arrays `α` that agree with the read
  constants at the lowered indices has the lowered meaning: the arrays matter
  only through their reads. Without the check it fails
  (`SeaMTest.Boundary.AckermannAnalyze.shape_needs_analyze`).
* `orig_iff_origSat`: hence the original query is satisfiable iff
  `Ackermann.OrigSat` of the read table holds, and `equisat_target`,
  `unsat_sound_target`, `sat_of_checked_target` are `Ackermann.equisat`,
  `unsat_sound`, `sat_of_checked` for `Target` queries under `analyze`. -/
namespace SeaM.Boundary.AckermannAnalyze

open SeaM SeaM.Boundary.Ackermann

variable {n : Nat}

/-- The array operand of a select is a constant. -/
def isVar : Target n .memory → Bool
  | .var _ _ => true
  | _ => false

/-- An occurrence of memory constant `b` that is not the array of a `select`
(`analyze`'s `bad`). -/
def bad (b : Nat) : {s : Ty} → Target n s → Bool
  | _, .var s c => isMem s && c == b
  | _, .bool _ => false
  | _, .bv _ => false
  | _, .ite c t e => bad b c || bad b t || bad b e
  | _, .eq x y => bad b x || bad b y
  | _, .ne x y => bad b x || bad b y
  | _, .boolNe x y => bad b x || bad b y
  | _, .boolNot x => bad b x
  | _, .boolAnd x y => bad b x || bad b y
  | _, .boolOr x y => bad b x || bad b y
  | _, .boolImpl x y => bad b x || bad b y
  | _, .boolEq x y => bad b x || bad b y
  | _, .ult x y => bad b x || bad b y
  | _, .add x y => bad b x || bad b y
  | _, .sub x y => bad b x || bad b y
  | _, .mul x y => bad b x || bad b y
  | _, .bvAnd x y => bad b x || bad b y
  | _, .bvOr x y => bad b x || bad b y
  | _, .bvXor x y => bad b x || bad b y
  | _, .udiv x y => bad b x || bad b y
  | _, .sdiv x y => bad b x || bad b y
  | _, .urem x y => bad b x || bad b y
  | _, .srem x y => bad b x || bad b y
  | _, .shl x y => bad b x || bad b y
  | _, .lshr x y => bad b x || bad b y
  | _, .ashr x y => bad b x || bad b y
  | _, .sext _ x => bad b x
  | _, .zext _ x => bad b x
  | _, .ule x y => bad b x || bad b y
  | _, .ugt x y => bad b x || bad b y
  | _, .uge x y => bad b x || bad b y
  | _, .slt x y => bad b x || bad b y
  | _, .sle x y => bad b x || bad b y
  | _, .sgt x y => bad b x || bad b y
  | _, .sge x y => bad b x || bad b y
  | _, .umulNoOverflow x y => bad b x || bad b y
  | _, .smulNoOverflow x y => bad b x || bad b y
  | _, .smulNoUnderflow x y => bad b x || bad b y
  | _, .extract _ _ x => bad b x
  | _, .concat x y => bad b x || bad b y
  | _, .cast _ x => bad b x
  | _, .constMem x => bad b x
  | _, .select m i => (!isVar m && bad b m) || bad b i
  | _, .store m i v => bad b m || bad b i || bad b v

/-- `analyze`: the arrays it lowers (of the candidates `cand`, the not-`bad` ones). -/
def analyze (t : Target n .bool) (cand : Nat → Bool) : Nat → Bool :=
  fun b => cand b && !bad b t

/-- The lowered array a select reads, if any. -/
def readArr (low : Nat → Bool) : Target n .memory → Option Nat
  | .var _ b => if low b then some b else none
  | _ => none

theorem readArr_some {low : Nat → Bool} {m : Target n .memory} {b : Nat}
    (h : readArr low m = some b) : m = .var .memory b ∧ low b = true := by
  cases m with
  | var s c =>
      simp only [readArr] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨rfl, hc⟩
      · cases h
  | _ => simp [readArr] at h

/-- The lowered query's meaning: a read of a lowered array is its constant
`ν b i` (array `b`, index term `i`). -/
def lowEval (low : Nat → Bool) (ρ : Env n) (ν : Nat → Target n (.bv n) → BitVec 8) :
    {s : Ty} → Target n s → s.Value n
  | _, .var s b => ρ s b
  | _, .bool b => b
  | _, .bv v => v
  | _, .ite c t e => if lowEval low ρ ν c then lowEval low ρ ν t else lowEval low ρ ν e
  | _, .eq a b => lowEval low ρ ν a == lowEval low ρ ν b
  | _, .ne a b => !(lowEval low ρ ν a == lowEval low ρ ν b)
  | _, .boolNe a b => !(lowEval low ρ ν a == lowEval low ρ ν b)
  | _, .boolNot a => !(lowEval low ρ ν a)
  | _, .boolAnd a b => lowEval low ρ ν a && lowEval low ρ ν b
  | _, .boolOr a b => lowEval low ρ ν a || lowEval low ρ ν b
  | _, .boolImpl a b => !(lowEval low ρ ν a) || lowEval low ρ ν b
  | _, .boolEq a b => lowEval low ρ ν a == lowEval low ρ ν b
  | _, .ult a b => decide ((lowEval low ρ ν a).toNat < (lowEval low ρ ν b).toNat)
  | _, .add a b => lowEval low ρ ν a + lowEval low ρ ν b
  | _, .sub a b => lowEval low ρ ν a - lowEval low ρ ν b
  | _, .mul a b => lowEval low ρ ν a * lowEval low ρ ν b
  | _, .bvAnd a b => lowEval low ρ ν a &&& lowEval low ρ ν b
  | _, .bvOr a b => lowEval low ρ ν a ||| lowEval low ρ ν b
  | _, .bvXor a b => lowEval low ρ ν a ^^^ lowEval low ρ ν b
  | _, .udiv a b => BitVec.smtUDiv (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .sdiv a b => BitVec.smtSDiv (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .urem a b => BitVec.umod (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .srem a b => BitVec.srem (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .shl a b => bvShl (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .lshr a b => lowEval low ρ ν a >>> lowEval low ρ ν b
  | _, .ashr a b => BitVec.sshiftRight' (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .sext _ v => (lowEval low ρ ν v).signExtend _
  | _, .zext _ v => (lowEval low ρ ν v).setWidth _
  | _, .ule a b => decide ((lowEval low ρ ν a).toNat ≤ (lowEval low ρ ν b).toNat)
  | _, .ugt a b => decide ((lowEval low ρ ν a).toNat > (lowEval low ρ ν b).toNat)
  | _, .uge a b => decide ((lowEval low ρ ν a).toNat ≥ (lowEval low ρ ν b).toNat)
  | _, .slt a b => decide ((lowEval low ρ ν a).toInt < (lowEval low ρ ν b).toInt)
  | _, .sle a b => decide ((lowEval low ρ ν a).toInt ≤ (lowEval low ρ ν b).toInt)
  | _, .sgt a b => decide ((lowEval low ρ ν a).toInt > (lowEval low ρ ν b).toInt)
  | _, .sge a b => decide ((lowEval low ρ ν a).toInt ≥ (lowEval low ρ ν b).toInt)
  | _, .umulNoOverflow a b => bvUMulNoOverflow (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .smulNoOverflow a b => bvSMulNoOverflow (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .smulNoUnderflow a b => bvSMulNoUnderflow (lowEval low ρ ν a) (lowEval low ρ ν b)
  | _, .extract start len v => (lowEval low ρ ν v).extractLsb' start len
  | _, .concat a b => lowEval low ρ ν a ++ lowEval low ρ ν b
  | _, .cast h v => (lowEval low ρ ν v).cast h
  | _, .constMem v => fun _ => lowEval low ρ ν v
  | _, .select m a => match readArr low m with
      | some b => ν b a
      | none => lowEval low ρ ν m (lowEval low ρ ν a)
  | _, .store m a v => storeByte (lowEval low ρ ν m) (lowEval low ρ ν a) (lowEval low ρ ν v)

/-- The reads of lowered arrays (array, index term), indices' reads included. -/
def reads (low : Nat → Bool) : {s : Ty} → Target n s → List (Nat × Target n (.bv n))
  | _, .var _ _ => []
  | _, .bool _ => []
  | _, .bv _ => []
  | _, .ite c t e => reads low c ++ reads low t ++ reads low e
  | _, .eq x y => reads low x ++ reads low y
  | _, .ne x y => reads low x ++ reads low y
  | _, .boolNe x y => reads low x ++ reads low y
  | _, .boolNot x => reads low x
  | _, .boolAnd x y => reads low x ++ reads low y
  | _, .boolOr x y => reads low x ++ reads low y
  | _, .boolImpl x y => reads low x ++ reads low y
  | _, .boolEq x y => reads low x ++ reads low y
  | _, .ult x y => reads low x ++ reads low y
  | _, .add x y => reads low x ++ reads low y
  | _, .sub x y => reads low x ++ reads low y
  | _, .mul x y => reads low x ++ reads low y
  | _, .bvAnd x y => reads low x ++ reads low y
  | _, .bvOr x y => reads low x ++ reads low y
  | _, .bvXor x y => reads low x ++ reads low y
  | _, .udiv x y => reads low x ++ reads low y
  | _, .sdiv x y => reads low x ++ reads low y
  | _, .urem x y => reads low x ++ reads low y
  | _, .srem x y => reads low x ++ reads low y
  | _, .shl x y => reads low x ++ reads low y
  | _, .lshr x y => reads low x ++ reads low y
  | _, .ashr x y => reads low x ++ reads low y
  | _, .sext _ x => reads low x
  | _, .zext _ x => reads low x
  | _, .ule x y => reads low x ++ reads low y
  | _, .ugt x y => reads low x ++ reads low y
  | _, .uge x y => reads low x ++ reads low y
  | _, .slt x y => reads low x ++ reads low y
  | _, .sle x y => reads low x ++ reads low y
  | _, .sgt x y => reads low x ++ reads low y
  | _, .sge x y => reads low x ++ reads low y
  | _, .umulNoOverflow x y => reads low x ++ reads low y
  | _, .smulNoOverflow x y => reads low x ++ reads low y
  | _, .smulNoUnderflow x y => reads low x ++ reads low y
  | _, .extract _ _ x => reads low x
  | _, .concat x y => reads low x ++ reads low y
  | _, .cast _ x => reads low x
  | _, .constMem x => reads low x
  | _, .select m i => match readArr low m with
      | some b => (b, i) :: reads low i
      | none => reads low m ++ reads low i
  | _, .store m i v => reads low m ++ reads low i ++ reads low v

/-- `σ` with every lowered array `b` set to `α b`. -/
def updLow (ρ : Env n) (low : Nat → Bool) (α : Nat → Memory n) : Env n
  | .memory, b => if low b then α b else ρ .memory b
  | .bool, b => ρ .bool b
  | .bv w, b => ρ (.bv w) b

/-- **With the read constants equal to the model's reads, the lowered meaning
is the original one.** -/
theorem lowEval_of_solution (low : Nat → Bool) (ρ : Env n) (ν : Nat → Target n (.bv n) → BitVec 8)
    {s : Ty} (t : Target n s)
    (hν : ∀ p ∈ reads low t, ν p.1 p.2 = ρ .memory p.1 (p.2.eval ρ)) :
    lowEval low ρ ν t = t.eval ρ := by
  induction t with
  | select m i ihm ihi =>
      simp only [lowEval, reads, Target.eval] at hν ⊢
      split
      · rename_i b hb
        rw [hb] at hν
        obtain ⟨rfl, _⟩ := readArr_some hb
        rw [hν (b, i) (by simp)]
        rfl
      · rename_i hb
        rw [hb] at hν
        rw [ihm (fun p hp => hν p (by simp [hp])), ihi (fun p hp => hν p (by simp [hp]))]
  | _ => simp_all [lowEval, reads, Target.eval]

/-- A select whose array is not a lowered constant: its array has no bad
occurrence of a lowered constant. -/
theorem bad_array_of_readArr_none {low : Nat → Bool} {m : Target n .memory}
    {i : Target n (.bv n)} (hm : readArr low m = none)
    (h : ∀ b, low b = true → bad b (.select m i) = false) :
    ∀ b, low b = true → bad b m = false := by
  intro b hb
  have := h b hb
  cases m with
  | var s c =>
      simp only [readArr] at hm
      split at hm
      · simp at hm
      · rename_i hc
        simp only [bad, isMem, Bool.true_and, beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hc hb
  | _ => simp_all [bad, isVar]

theorem bad_index {low : Nat → Bool} {m : Target n .memory} {i : Target n (.bv n)}
    (h : ∀ b, low b = true → bad b (.select m i) = false) :
    ∀ b, low b = true → bad b i = false := by
  intro b hb
  have := h b hb
  cases m <;> simp_all [bad]

/-- **`analyze` makes the query depend on the lowered arrays only through their
reads**: any arrays `α` that agree with the read constants at the lowered
indices give the original query the lowered meaning. -/
theorem eval_updLow_of_solution (low : Nat → Bool) (ρ : Env n)
    (ν : Nat → Target n (.bv n) → BitVec 8) (α : Nat → Memory n) {s : Ty} (t : Target n s)
    (hbad : ∀ b, low b = true → bad b t = false)
    (hν : ∀ p ∈ reads low t, ν p.1 p.2 = α p.1 (lowEval low ρ ν p.2)) :
    t.eval (updLow ρ low α) = lowEval low ρ ν t := by
  induction t with
  | var s b =>
      cases s with
      | memory =>
          have := hbad b
          simp only [bad, isMem, beq_self_eq_true, Bool.and_true] at this
          simp only [Target.eval, updLow, lowEval]
          split
          · rename_i hb; exact absurd (this hb) (by simp)
          · rfl
      | _ => rfl
  | select m i ihm ihi =>
      have hi := ihi (bad_index hbad)
      simp only [lowEval, reads, Target.eval] at hν ⊢
      split
      · rename_i b hb
        rw [hb] at hν
        obtain ⟨rfl, hlb⟩ := readArr_some hb
        simp only [Target.eval, updLow, hlb, ite_true]
        rw [hi (fun p hp => hν p (by simp [hp])), hν (b, i) (by simp)]
      · rename_i hb
        rw [hb] at hν
        rw [ihm (bad_array_of_readArr_none hb hbad) (fun p hp => hν p (by simp [hp])),
          hi (fun p hp => hν p (by simp [hp]))]
  | _ =>
      simp only [bad, Bool.or_eq_false_iff] at hbad
      simp_all [lowEval, reads, Target.eval]

/-- The reads of a read's index are reads of the query. -/
theorem reads_closed (low : Nat → Bool) {s : Ty} (t : Target n s) :
    ∀ p ∈ reads low t, ∀ q ∈ reads low p.2, q ∈ reads low t := by
  induction t with
  | select m i ihm ihi =>
      simp only [reads]
      split
      · intro p hp q hq
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_cons_of_mem _ hq
        · exact List.mem_cons_of_mem _ (ihi p hp q hq)
      · intro p hp q hq
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_append_left _ (ihm p hp q hq)
        · exact List.mem_append_right _ (ihi p hp q hq)
  | _ =>
      intro p hp q hq
      simp only [reads, List.mem_append, List.not_mem_nil] at hp ⊢
      all_goals grind

/-! ## The bridge to `SeaM.Boundary.Ackermann` -/

/-- The read table: `L` lists the reads of `t` (each one once), `key` numbers them. -/
structure Table (low : Nat → Bool) (t : Target n .bool) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) : Prop where
  mem : ∀ p, p ∈ L ↔ p ∈ reads low t
  key : ∀ k (h : k < L.length), key L[k] = k

def entry (L : List (Nat × Target n (.bv n))) (k : Nat) : Nat × Target n (.bv n) :=
  L.getD k (0, .bv 0)

/-- The reads of `SeaM.Boundary.Ackermann`: read `k` is array `L[k].1` at the
lowered index `L[k].2`. -/
def tableReads (low : Nat → Bool) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) : Nat → Read n (Env n) (BitVec 8) :=
  fun k => ⟨(entry L k).1, fun σ ν => lowEval low σ (fun b i => ν (key (b, i))) (entry L k).2⟩

/-- The lowered query as `SeaM.Boundary.Ackermann`'s `φ`. -/
def tablePhi (low : Nat → Bool) (t : Target n .bool) (key : Nat × Target n (.bv n) → Nat) :
    Env n → (Nat → BitVec 8) → Prop :=
  fun σ ν => lowEval low σ (fun b i => ν (key (b, i))) t = true

theorem entry_eq {L : List (Nat × Target n (.bv n))} {k : Nat} (h : k < L.length) :
    entry L k = L[k] := by
  simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A read of the query is a table entry with its own key. -/
theorem table_entry {low : Nat → Bool} {t : Target n .bool} {L : List (Nat × Target n (.bv n))}
    {key : Nat × Target n (.bv n) → Nat} (hT : Table low t L key) {p : Nat × Target n (.bv n)}
    (hp : p ∈ reads low t) : key p < L.length ∧ entry L (key p) = p := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hT.mem p).mpr hp)
  rw [hT.key k hk]
  exact ⟨hk, entry_eq hk⟩

/-- **The original query is satisfiable iff `Ackermann.OrigSat` of its read table
holds**, when `analyze` lowered the arrays: the shape `SeaM.Boundary.Ackermann`
assumes. -/
theorem orig_iff_origSat (low : Nat → Bool) (t : Target n .bool)
    (hbad : ∀ b, low b = true → bad b t = false) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) (hT : Table low t L key) :
    (∃ ρ, t.eval ρ = true) ↔ OrigSat L.length (tableReads low L key) (tablePhi low t key) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    let ν : Nat → BitVec 8 := fun k => ρ .memory (entry L k).1 ((entry L k).2.eval ρ)
    have hsol : ∀ p ∈ reads low t, ν (key p) = ρ .memory p.1 (p.2.eval ρ) := by
      intro p hp
      simp only [ν, (table_entry hT hp).2]
    refine ⟨ρ, fun b => ρ .memory b, ν, fun k hk => ?_, ?_⟩
    · have hp : entry L k ∈ reads low t := (hT.mem _).mp (by rw [entry_eq hk]; simp)
      simp only [tableReads]
      rw [lowEval_of_solution low ρ _ _
        (fun q hq => hsol q (reads_closed low t _ hp q hq))]
    · simp only [tablePhi]
      rw [lowEval_of_solution low ρ _ _ (fun q hq => hsol q hq)]
      exact hρ
  · rintro ⟨σ, α, ν, hs, hφ⟩
    refine ⟨updLow σ low α, ?_⟩
    rw [eval_updLow_of_solution low σ _ α t hbad]
    · exact hφ
    · intro p hp
      obtain ⟨hk, he⟩ := table_entry hT hp
      have := hs (key p) hk
      simp only [tableReads, he] at this
      exact this

/-- **`Ackermann.equisat` for a `Target` query** whose lowered arrays pass `analyze`. -/
theorem equisat_target (low : Nat → Bool) (t : Target n .bool)
    (hbad : ∀ b, low b = true → bad b t = false) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) (hT : Table low t L key) (C : Nat → Nat → Prop)
    (hcov : Covered L.length (tableReads low L key) (tablePhi low t key) C (fun _ _ => False))
    (d : BitVec 8) :
    (∃ ρ, t.eval ρ = true) ↔ LowSat L.length (tableReads low L key) (tablePhi low t key) C :=
  (orig_iff_origSat low t hbad L key hT).trans (equisat _ _ _ C hcov d)

/-- **`Ackermann.unsat_sound` for a `Target` query** whose lowered arrays pass `analyze`. -/
theorem unsat_sound_target (low : Nat → Bool) (t : Target n .bool)
    (hbad : ∀ b, low b = true → bad b t = false) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) (hT : Table low t L key) (C : Nat → Nat → Prop)
    (h : ¬ LowSat L.length (tableReads low L key) (tablePhi low t key) C) :
    ¬ ∃ ρ, t.eval ρ = true :=
  fun ho => unsat_sound _ _ _ C h ((orig_iff_origSat low t hbad L key hT).mp ho)

/-- **`Ackermann.sat_of_checked` for a `Target` query**: a lowered model that passes
the stride probe is a model of the original query. -/
theorem sat_of_checked_target (low : Nat → Bool) (t : Target n .bool)
    (hbad : ∀ b, low b = true → bad b t = false) (L : List (Nat × Target n (.bv n)))
    (key : Nat × Target n (.bv n) → Nat) (hT : Table low t L key) (C D : Nat → Nat → Prop)
    (hcov : Covered L.length (tableReads low L key) (tablePhi low t key) C D) (σ : Env n)
    (ν : Nat → BitVec 8) (d : BitVec 8)
    (hl : Lowered L.length (tableReads low L key) (tablePhi low t key) C σ ν)
    (hk : Checked L.length (tableReads low L key) D σ ν) : ∃ ρ, t.eval ρ = true :=
  (orig_iff_origSat low t hbad L key hT).mpr (sat_of_checked _ _ _ C D hcov σ ν d hl hk)

end SeaM.Boundary.AckermannAnalyze
