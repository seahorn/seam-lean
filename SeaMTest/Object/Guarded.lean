-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Guarded
import SeaMTest.Object.Trail

/-! Controls for `SeaM.Object.Guarded`, on the layout of
`SeaMTest.Object.PathNotTaken` (n = 8; `a` on 16..19, `b` on 20..23; pointer
variable `0` is `obj.a`, `1` is `obj.b`; every bit-vector variable is `i`).
Boolean variable `k` is the guard of block `k`; except in `GE`, the entry
block `0` has guard `true`.

* **The path not taken** (`GP`, `vc1`). `if (i < 4) store(a + i, 7); x =
  load(b); assert x = load(m0, b)` in BMC form: entry `0` branches on
  `i < 4` to `1` (the store) or `2` (empty), both jump to the exit `3`. (The
  edge from `0` to `3` would be critical, which BMC form forbids.) The memory
  joined at `3` is `ite(g3 ∧ g2, m0, store(m0, a + i, 7))` (predecessors
  `[2, 1]`, so the store arm is the default). Positive: the VC is well formed
  (`vc1_wf`); at `i = 4` on the path through `2` it agrees (`vc1_agree_i4`),
  and with the assertion `x = 7` instead the VC is true there and agrees by
  `agree_vc` (`vc1s_agree_i4`); `guarded_unsat` refutes `vc1` under its
  records through `row.ite` and `row_skip_O` (`vc1_unsat`).
* **A diamond with a pointer phi** (`GD`, `vc2`). Entry `0` branches on
  `i = 0` to `1` or `2`; `p = phi(a from 1, b from 2)` at the exit `3`, i.e.
  `ite(g3 ∧ g1, a, b)`. Block `1` asserts `load(store(m0, a + i, 7), a) = 7`;
  block `3` asserts `load(store(m0, p, 5), p) = 5`. The trail is taken
  under the checker's context `P2` (the records and every side of `vc2`, not
  the negated guarantees; under `Inb ∧ vc2` every step premise would hold
  vacuously, `vc2` being refuted, and using that is circular), and the
  refutation is `guarded_unsat_of` (`vc2_unsat`). The first assertion's
  `row_hit` needs `a + i = a`, which `P2` gives only in block `1` (from the
  branch side and `g1`): `Trail.implP` rewrites it under `g1`
  (`vc2_trail`). `P2` alone does not give it (`vc2_rowHit_needs_block`), and
  the step is not a trail under `P2` (`vc2_plain_not_trail`: at `i = 1` on
  the path through `2` its start agrees and differs from its end), so the
  plain `Trail.boolImpl` form cannot rewrite the assertion. The VC agrees on
  both paths (`vc2_agree_then`, `vc2_agree_else`): the access through `p` is
  in `a` on one, in `b` on the other.
* **The entry as the C++ emits it** (`GE`, `vcE`). The path-not-taken
  program with every guard a fresh variable, the entry's too (VCGen.cpp:285),
  read by the edges out of the entry (:154); the entry's read of `b` is
  recorded under `true` and its assumption `i ≠ 5` is scoped by `true`
  (:286). Control flow forces the entry guard (`cfE_entry`), so `true` is a
  path condition of the entry and the exit uses the entry's read through
  dominance: well formed (`vcE_wf`) and refuted under its context
  (`vcE_unsat`).
* **Wide accesses and range operations** (`GP`, `vcW`, `vcS`, `vcR`). The
  2-byte store of `SeaMTest.Object.Straddle` under the branch `i < 4` (block
  `1`) and a 2-byte read of `b` after the join: `vcW` is well formed and
  agrees on the in-bounds paths (`i = 4` through `2`, the store not reached;
  `i = 2` through `1`, the store at 17, 18 in `a`). `vcS` asserts the read of
  `b` through the store inside block `1`; a `wideSkipO` step refutes it under
  its context, end to end (`vcS_unsat`); `vcW`, the read after the join, is
  refuted end to end too (`vcW_unsat`: `wideIte` pushes the read into the
  join's arms, `wideSkipO` skips the store). Negative:
  a byte record for the 2-byte store (`wstore_byte_record_not_agree`): `Inb`
  holds, `Agree` fails, and the store is not available under it
  (`wstore_byte_record_not_emits`). `vcR`: `mset` over an `mcopy`, a record
  per range (destination, source, set), well formed and agreeing
  (`vcR_agree`).
* **Negative** (all on `GP`, at `i = 4`):
  (a) `cf_needed`: the join guard true and no edge true violates `CF`; the
      records hold, the read of `b` is available in `3`, and it does not agree
      (the default arm, the store at `a + 4`, is reached).
  (b) `record_needed`: without the store's record, in an execution that
      satisfies `CF` and the remaining records, the read does not agree; so
      it is not available (`Emits`) under those records.
  (c) `record_pc_join`: with the store recorded under the join guard `g3`
      instead of `g1`, the records fail in a genuine execution (the path
      through `2`, every side of `vc1` true, every access in bounds, the VC
      agreeing).
  (d) `record_other_object`: a record for the store that carries `b` (address
      20, in `b`) instead of the program's pointer `a + i` (also 20,
      provenance `a`): the records hold, the read does not agree.
  (e) `unguarded_inb_needed`: `T` of `SeaMTest.Object.PathNotTaken` (the
      store unguarded, in the entry block): the VC is well formed and a trail
      refutes it, but at `i = 4` it is true and does not agree, and its records fail: without
      `Inb` the conclusion of `guarded_unsat` is false. -/
namespace SeaMTest.Object.Guarded
open SeaM SeaM.Pointer SeaM.Pointer.View SeaM.Pointer.Object SeaM.Premises

/-! ### Executions -/

/-- The execution with `i = i₀`, the guards `gs`, `m0` all zero, `obj.a = 16`,
`obj.b = 20`. -/
def ρw (i₀ : Nat) (gs : Nat → Bool) : Environment 8
  | .ptr, name => if name = 0 then fromRaw 16 else fromRaw 20
  | .memory, _ => fun _ => 0
  | .bv bits, _ => BitVec.ofNat bits i₀
  | .bool, name => gs name

/-- The guard of block `k`: `true` for the entry, Boolean variable `k`
otherwise. -/
def gk : Nat → Term 8 .bool
  | 0 => .bool true
  | k + 1 => .var .bool (k + 1)

theorem gk_free : ∀ k, AccessFree (gk k)
  | 0 => .bool true
  | k + 1 => .var (k + 1)

/-- A read of `b` (record `(g, b)`). -/
def recB (g : Term 8 .bool) : Rec 8 := ⟨g, pb, byteFp pb⟩

/-- `b` is in `b` in every execution of the family. -/
theorem pb_in (i₀ : Nat) (gs : Nat → Bool) :
    InObjectOn B0 R0 (ρw i₀ gs) pb (byteFp pb (ρw i₀ gs)) := by
  intro k hk X hX
  simp [provAt, sel, provO, B0] at hk
  subst hk
  have e : (pb.eval (ρw i₀ gs)).addr = 20 := rfl
  simp only [byteFp, e] at hX
  subst hX
  simp only [R0, Obj.contains, distance]
  decide

/-- `a + i` at `i = 4` is not in `a`. -/
theorem aPlusI_out {gs : Nat → Bool} : ¬ InObject B0 R0 (ρw 4 gs) aPlusI := by
  intro h
  have := h 0 (by simp [aPlusI, provAt, sel, provO, B0])
  have e : (aPlusI.eval (ρw 4 gs)).addr = 20 := rfl
  rw [e] at this
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-! ### The path not taken -/

def GP : Guards 8 where
  g := gk
  free := gk_free
  preds := fun b => if b = 1 ∨ b = 2 then [0] else if b = 3 then [2, 1] else []
  blocks := [1, 2, 3]
  exit := 3

/-- The store in block `1`. -/
def St1 : Term 8 .memory := .store m0 aPlusI (.bv 7)

/-- The memory joined at `3`: `ite(g3 ∧ g2, m0, St1)`. -/
def M3 : Term 8 .memory := GP.join 3 [(2, m0)] St1

/-- The read of `b` in block `3`. -/
def x1 : Term 8 (.bv 8) := .select M3 pb

/-- The branch sides: `(g1 ∧ true) => i < 4`, `(g2 ∧ true) => ¬(i < 4)`. -/
def br1 : Scoped 8 := ⟨GP.edge 1 0, 0, cI⟩
def br2 : Scoped 8 := ⟨GP.edge 2 0, 0, .boolNot cI⟩

/-- The sides of `vc1`: control flow, then the branch sides. -/
def cs1 : List (Term 8 .bool) := GP.cf ++ [br1.term, br2.term]

/-- The guarantee: `g3 => x = load(m0, b)`. -/
def goal1 : Scoped 8 := ⟨gk 3, 3, .eq x1 (.select m0 pb)⟩

def vc1 : Term 8 .bool := land (cs1 ++ [.boolNot (land [goal1.term])])

/-- The records: the store under `g1`, the reads of `b` under `g3`. -/
def A1 : List (Rec 8) := [⟨gk 1, aPlusI, byteFp aPlusI⟩, recB (gk 3)]

theorem Dom_entry (G : Guards 8) (hg : G.g 0 = .bool true) (b : Nat) : Dom G 0 b := by
  intro ρ _ _; rw [hg]; rfl

theorem emits_aPlusI (G : Guards 8) (A : List (Rec 8)) (b : Nat) : Emits G A b aPlusI :=
  .strict2 rfl (.strict0 rfl) (.strict0 rfl)

theorem emits_St1 : Emits GP A1 1 St1 :=
  .store (.strict0 rfl) (emits_aPlusI _ _ _) (.strict0 rfl) (by simp [A1, GP]) (Covers.self _ _)

theorem emits_M3 : Emits GP A1 3 M3 :=
  .join [(2, m0)] 1 St1 (by decide) rfl
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .strict0 rfl) emits_St1

theorem emits_x1 : Emits GP A1 3 x1 :=
  .select emits_M3 (.strict0 rfl) (by simp [A1, recB, GP]) (Covers.self _ _)

theorem goal1_wf : goal1.WF GP A1 :=
  ⟨.block 3, .strict2 rfl emits_x1 (.select (.strict0 rfl) (.strict0 rfl)
    (by simp [A1, recB, GP, goal1]) (Covers.self _ _))⟩

theorem br1_wf (A : List (Rec 8)) : br1.WF GP A :=
  ⟨.edge 1 0, .strict2 rfl (.strict0 rfl) (.strict0 rfl)⟩

theorem br2_wf (A : List (Rec 8)) : br2.WF GP A :=
  ⟨.edge 2 0, .strict1 rfl (.strict2 rfl (.strict0 rfl) (.strict0 rfl))⟩

/-- Every side of `cs1` is a control-flow conjunct or a well-formed branch
side. -/
theorem cs1_ok (A : List (Rec 8)) :
    ∀ c ∈ cs1, c ∈ GP.cf ∨ ∃ k : Scoped 8, k.WF GP A ∧ c = k.term := by
  intro c hc
  simp only [cs1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | rfl | rfl
  · exact Or.inl hc
  · exact Or.inr ⟨br1, br1_wf A, rfl⟩
  · exact Or.inr ⟨br2, br2_wf A, rfl⟩

/-- **`vc1` is well formed.** -/
theorem vc1_wf : WF GP A1 vc1 :=
  ⟨cs1, [goal1], fun c hc => List.mem_append_left _ hc, cs1_ok A1,
    by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact goal1_wf, rfl⟩

/-- `i = 4`, the path through `2`. -/
abbrev ρel : Environment 8 := ρw 4 (fun k => k = 2 || k = 3)

theorem cf_ρ1 : CF GP ρel := by
  unfold CF; decide

theorem inb_ρ1 : Inb B0 R0 A1 ρel := by
  intro r hr hpc
  simp only [A1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact absurd hpc (by decide)
  · exact pb_in _ _

/-- **At `i = 4` the VC agrees**: on the path through `2` the store is not
reached. (`vc1` is false there: the assertion holds.) -/
theorem vc1_agree_i4 : Agree B0 R0 ρel vc1 := agree_vc_of_cf vc1_wf cf_ρ1 inb_ρ1

example : vc1.eval ρel = false := by decide

/-- The same program asserting `x = 7`: true at `i = 4` (`x` is `0`). -/
def goal1s : Scoped 8 := ⟨gk 3, 3, .eq x1 (.bv 7)⟩

def vc1s : Term 8 .bool := land (cs1 ++ [.boolNot (land [goal1s.term])])

theorem vc1s_wf : WF GP A1 vc1s :=
  ⟨cs1, [goal1s], fun c hc => List.mem_append_left _ hc, cs1_ok A1,
    by
      intro k hk; simp only [List.mem_singleton] at hk; subst hk
      exact ⟨.block 3, .strict2 rfl emits_x1 (.strict0 rfl)⟩, rfl⟩

theorem vc1s_true : vc1s.eval ρel = true := by decide

/-- **`agree_vc` at `i = 4`.** -/
theorem vc1s_agree_i4 : Agree B0 R0 ρel vc1s := agree_vc vc1s_wf vc1s_true inb_ρ1

/-- The read of `b` after `row.ite` and `row_skip_O`. -/
def x1' : Term 8 (.bv 8) := .ite (GP.edge 3 2) (.select m0 pb) (.select m0 pb)

def u1 : Term 8 .bool :=
  land (cs1 ++ [.boolNot (.boolImpl (gk 3) (.eq x1' (.select m0 pb)))])

theorem x1_trail (P : Environment 8 → Prop) : Trail B0 R0 P x1 x1' :=
  .trans (.rowIte (GP.edge 3 2) m0 St1 pb)
    (.ite (.refl _) (.refl _)
      (.rowSkipO m0 aPlusI pb (.bv 7) 0 1 (by simp [aPlusI, provO, B0]) (by simp [provO, B0])
        (by decide)))

theorem vc1_trail (P : Environment 8 → Prop) : Trail B0 R0 P vc1 u1 := by
  have := Trail.land_pairs (B := B0) (R := R0) (P := P)
    (cs1.map (fun c => (c, c)) ++
      [(.boolNot (land [goal1.term]), .boolNot (.boolImpl (gk 3) (.eq x1' (.select m0 pb))))])
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact .refl _
      · exact .boolNot (.boolImpl (.refl _) (.eq (x1_trail P) (.refl _))))
  simp only [vc1, u1]
  simpa [List.map_append, List.map_map, Function.comp_def] using this

theorem u1_false : ∀ ρ, u1.eval ρ = false := by
  intro ρ
  rw [Bool.eq_false_iff]
  intro h
  have := (eval_land ρ _).mp h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [Term.eval, x1'] at this

/-- **The path not taken, end to end.** No execution keeps the recorded
accesses in their objects and makes `vc1` true. -/
theorem vc1_unsat : ¬ ∃ ρ, Inb B0 R0 A1 ρ ∧ vc1.eval ρ = true :=
  guarded_unsat layout0 vc1_wf (vc1_trail _) u1_false

/-! ### A diamond with a pointer phi -/

def GD : Guards 8 where
  g := gk
  free := gk_free
  preds := fun b => if b = 1 ∨ b = 2 then [0] else if b = 3 then [1, 2] else []
  blocks := [1, 2, 3]
  exit := 3

/-- `i = 0`. -/
abbrev c0 : Term 8 .bool := .eq (.var (.bv 8) 1) (.bv 0)

/-- `p = phi(a from 1, b from 2)`. -/
def pφ : Term 8 .ptr := GD.join 3 [(1, pa)] pb

def St2 : Term 8 .memory := .store m0 aPlusI (.bv 7)
def St3 : Term 8 .memory := .store m0 pφ (.bv 5)

def br21 : Scoped 8 := ⟨GD.edge 1 0, 0, c0⟩
def br22 : Scoped 8 := ⟨GD.edge 2 0, 0, .boolNot c0⟩
def cs2 : List (Term 8 .bool) := GD.cf ++ [br21.term, br22.term]

/-- Block `1`: `load(store(m0, a + i, 7), a) = 7`. -/
def goal21 : Scoped 8 := ⟨gk 1, 1, .eq (.select St2 pa) (.bv 7)⟩
/-- Block `3`: `load(store(m0, p, 5), p) = 5`. -/
def goal23 : Scoped 8 := ⟨gk 3, 3, .eq (.select St3 pφ) (.bv 5)⟩

def vc2 : Term 8 .bool := land (cs2 ++ [.boolNot (land [goal21.term, goal23.term])])

def A2 : List (Rec 8) :=
  [⟨gk 1, aPlusI, byteFp aPlusI⟩, ⟨gk 1, pa, byteFp pa⟩, ⟨gk 3, pφ, byteFp pφ⟩]

theorem emits_pφ : Emits GD A2 3 pφ :=
  .join [(1, pa)] 2 pb (by decide) rfl
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .strict0 rfl)
    (.strict0 rfl)

theorem goal21_wf : goal21.WF GD A2 :=
  ⟨.block 1, .strict2 rfl
    (.select (.store (.strict0 rfl) (emits_aPlusI _ _ _) (.strict0 rfl)
      (by simp [A2, GD, goal21]) (Covers.self _ _)) (.strict0 rfl)
      (by simp [A2, GD, goal21]) (Covers.self _ _))
    (.strict0 rfl)⟩

theorem goal23_wf : goal23.WF GD A2 :=
  ⟨.block 3, .strict2 rfl
    (.select (.store (.strict0 rfl) emits_pφ (.strict0 rfl) (by simp [A2, GD, goal23])
      (Covers.self _ _)) emits_pφ (by simp [A2, GD, goal23]) (Covers.self _ _))
    (.strict0 rfl)⟩

theorem vc2_wf : WF GD A2 vc2 := by
  refine ⟨cs2, [goal21, goal23], fun c hc => List.mem_append_left _ hc, ?_, ?_, rfl⟩
  · intro c hc
    simp only [cs2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl | rfl
    · exact Or.inl hc
    · exact Or.inr ⟨br21, ⟨.edge 1 0, .strict2 rfl (.strict0 rfl) (.strict0 rfl)⟩, rfl⟩
    · exact Or.inr ⟨br22, ⟨.edge 2 0, .strict1 rfl (.strict2 rfl (.strict0 rfl) (.strict0 rfl))⟩,
        rfl⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact goal21_wf
    · exact goal23_wf

/-- The checker's context for `vc2`: the records and every side (control flow
and the branch sides), not the negated guarantees. Satisfiable
(`vc2_rowHit_needs_block`). -/
def P2 (ρ : Environment 8) : Prop := Inb B0 R0 A2 ρ ∧ ∀ c ∈ cs2, c.eval ρ = true

/-- Where the sides of `vc2` hold and `g1` does, `a + i` is `a`: the branch
side `(g1 ∧ true) => i = 0`. -/
theorem vc2_then_addr (ρ : Environment 8) (hs : ∀ c ∈ cs2, c.eval ρ = true)
    (hg : (gk 1).eval ρ = true) : (aPlusI.eval ρ).addr = (pa.eval ρ).addr := by
  have hs := hs br21.term (by simp [cs2])
  simp only [br21, Scoped.term, Guards.edge, GD, gk, Term.eval] at hs hg
  simp only [hg, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hs
  simp [aPlusI, Term.eval, Indices.eval, Value.addr_add, hs]

def u2 : Term 8 .bool :=
  land (cs2 ++ [.boolNot (land [.boolImpl (gk 1) (.eq (.bv (7 : BitVec 8)) (.bv 7)),
    .boolImpl (gk 3) (.eq (.bv (5 : BitVec 8)) (.bv 5))])])

/-- The trail under the checker's context `P2`: block `1`'s `row_hit` is
discharged from the branch side and `g1` (`Trail.implP`). -/
theorem vc2_trail : Trail B0 R0 P2 vc2 u2 := by
  have := Trail.land_pairs (B := B0) (R := R0) (P := P2)
    (cs2.map (fun c => (c, c)) ++
      [(.boolNot (land [goal21.term, goal23.term]),
        .boolNot (land [.boolImpl (gk 1) (.eq (.bv (7 : BitVec 8)) (.bv 7)),
          .boolImpl (gk 3) (.eq (.bv (5 : BitVec 8)) (.bv 5))]))])
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact .refl _
      · refine .boolNot ?_
        have := Trail.land_pairs (B := B0) (R := R0) (P := P2)
          [(goal21.term, .boolImpl (gk 1) (.eq (.bv (7 : BitVec 8)) (.bv 7))),
            (goal23.term, .boolImpl (gk 3) (.eq (.bv (5 : BitVec 8)) (.bv 5)))]
          (by
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · -- the `row_hit` premise holds only in block `1`
              exact .implP (fun _ _ => trivial)
                (.eq (.rowHit m0 aPlusI pa (.bv 7)
                  (fun ρ hp => vc2_then_addr ρ hp.1.2 hp.2)) (.refl _))
            · exact .boolImpl (.refl _)
                (.eq (.rowHit m0 pφ pφ (.bv 5) (fun _ _ => rfl)) (.refl _)))
        simpa using this)
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.map_cons,
    List.map_nil] at this
  exact this

theorem u2_false : ∀ ρ, u2.eval ρ = false := by
  intro ρ
  rw [Bool.eq_false_iff]
  intro h
  have := (eval_land ρ _).mp h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [Term.eval, land] at this

/-- **The diamond, end to end**, through `guarded_unsat_of` under `P2`. -/
theorem vc2_unsat : ¬ ∃ ρ, Inb B0 R0 A2 ρ ∧ vc2.eval ρ = true :=
  guarded_unsat_of layout0 vc2_wf P2 (fun _ hinb hvc => ⟨hinb, land_append_sides hvc⟩)
    vc2_trail u2_false

/-- The records of `vc2` hold on the path through `2`, for any `i`. -/
theorem inb2_else (i₀ : Nat) : Inb B0 R0 A2 (ρw i₀ (fun k => k = 2 || k = 3)) := by
  intro r hr hpc
  simp only [A2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd hpc (by simp [gk, Term.eval, ρw])
  · exact absurd hpc (by simp [gk, Term.eval, ρw])
  · intro k hk X hX
    simp [pφ, GD, Guards.join, Guards.edge, gk, provAt, sel, provO, B0, Term.eval, ρw] at hk
    subst hk
    have e : (pφ.eval (ρw i₀ (fun k => k = 2 || k = 3))).addr = 20 := rfl
    simp only [byteFp, e] at hX
    subst hX
    simp only [R0, Obj.contains, distance]
    decide

/-- `P2` without the block guard does not give the `row_hit` premise: in the
run through `2` with `i = 4`, `P2` holds and `a + i` is not `a`. -/
theorem vc2_rowHit_needs_block :
    ¬ ∀ ρ, P2 ρ → (aPlusI.eval ρ).addr = (pa.eval ρ).addr := by
  intro h
  have := h _ ⟨inb2_else 4, by decide⟩
  revert this; decide

/-- **The plain form fails under `P2`.** `Trail.boolImpl` would need the
consequent's `row_hit` as a trail under `P2` alone; it is not one: in the run
through `2` with `i = 1` (`P2` holds), the start agrees (the store at `a + 1`
and the read of `a` are in `a`) and reads `0`, the end is `7`. -/
theorem vc2_plain_not_trail :
    ¬ Trail B0 R0 P2 (.eq (.select St2 pa) (.bv 7)) (.eq (.bv (7 : BitVec 8)) (.bv 7)) := by
  intro h
  have hp : P2 (ρw 1 (fun k => k = 2 || k = 3)) := ⟨inb2_else 1, by decide⟩
  have ha : Agree B0 R0 (ρw 1 (fun k => k = 2 || k = 3))
      (.eq (.select St2 pa) (.bv (7 : BitVec 8))) := by
    simp only [St2, aPlusI, Agree, AgreeIdx, and_true, true_and]
    refine ⟨?_, ?_⟩
    · intro k hk
      simp [provAt, sel, provO, B0] at hk
      subst hk
      have e : (aPlusI.eval (ρw 1 (fun k => k = 2 || k = 3))).addr = 17 := rfl
      simp only [aPlusI] at e
      rw [e]
      simp only [R0, Obj.contains, distance]
      decide
    · intro k hk
      simp [provAt, sel, provO, B0] at hk
      subst hk
      have e : (pa.eval (ρw 1 (fun k => k = 2 || k = 3))).addr = 16 := rfl
      rw [e]
      simp only [R0, Obj.contains, distance]
      decide
  have := ((h.sim owns0 _ hp) ha).2.1
  simp only [observe] at this
  revert this; decide

/-- On the then-path (`i = 0`) the access through `p` is in `a`. -/
theorem vc2_agree_then : Agree B0 R0 (ρw 0 (fun k => k = 1 || k = 3)) vc2 := by
  refine agree_vc_of_cf vc2_wf (by unfold CF; decide) ?_
  intro r hr hpc
  simp only [A2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> intro k hk X hX
  · simp [aPlusI, provAt, sel, provO, B0] at hk
    subst hk
    simp only [byteFp] at hX
    subst hX
    simp only [R0, Obj.contains, distance]
    decide
  · simp [provAt, sel, provO, B0] at hk
    subst hk
    simp only [byteFp] at hX
    subst hX
    simp only [R0, Obj.contains, distance]
    decide
  · simp [pφ, GD, Guards.join, Guards.edge, gk, provAt, sel, provO, B0, Term.eval, ρw] at hk
    subst hk
    simp only [byteFp] at hX
    subst hX
    simp only [R0, Obj.contains, distance]
    decide

/-- On the else-path (`i = 4`) the access through `p` is in `b`. -/
theorem vc2_agree_else : Agree B0 R0 (ρw 4 (fun k => k = 2 || k = 3)) vc2 := by
  refine agree_vc_of_cf vc2_wf (by unfold CF; decide) ?_
  intro r hr hpc
  simp only [A2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd hpc (by decide)
  · exact absurd hpc (by decide)
  · intro k hk X hX
    simp [pφ, GD, Guards.join, Guards.edge, gk, provAt, sel, provO, B0, Term.eval, ρw] at hk
    subst hk
    simp only [byteFp] at hX
    subst hX
    simp only [R0, Obj.contains, distance]
    decide

/-! ### Negative controls -/

/-- `i = 4`, the then-path: guards `1` and `3` (the branch side is false, but
control flow holds). -/
abbrev ρthen : Environment 8 := ρw 4 (fun k => k = 1 || k = 3)

/-- The store at `a + 4` is reached in `x1` wherever `g3 ∧ g2` is false. -/
theorem x1_not_agree (gs : Nat → Bool) (h2 : gs 2 = false) :
    ¬ Agree B0 R0 (ρw 4 gs) x1 := by
  intro h
  simp only [x1, M3, St1, GP, Guards.join, Guards.edge, gk, Agree, Term.eval, ρw, h2,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  exact aPlusI_out h.1.2.2.2.2

/-- **(a) `CF` is needed.** The join guard true and no edge true. -/
theorem cf_needed :
    ¬ CF GP (ρw 4 (fun k => k = 3)) ∧ Inb B0 R0 A1 (ρw 4 (fun k => k = 3)) ∧
      (GP.g 3).eval (ρw 4 (fun k => k = 3)) = true ∧ Emits GP A1 3 x1 ∧
      ¬ Agree B0 R0 (ρw 4 (fun k => k = 3)) x1 := by
  refine ⟨by unfold CF; decide, ?_, by decide, emits_x1, x1_not_agree _ rfl⟩
  intro r hr hpc
  simp only [A1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact absurd hpc (by decide)
  · exact pb_in _ _

/-- The records without the store's. -/
def A1b : List (Rec 8) := [recB (gk 3)]

/-- **(b) The store's record is needed.** -/
theorem record_needed :
    CF GP ρthen ∧ Inb B0 R0 A1b ρthen ∧ (GP.g 3).eval ρthen = true ∧
      ¬ Agree B0 R0 ρthen x1 := by
  refine ⟨by unfold CF; decide, ?_, by decide, x1_not_agree _ rfl⟩
  intro r hr _
  simp only [A1b, List.mem_singleton] at hr
  subst hr
  exact pb_in _ _

/-- So the read is not available under those records. -/
theorem record_needed_not_emits : ¬ Emits GP A1b 3 x1 := fun h =>
  record_needed.2.2.2
    (agree_of_emits record_needed.1 record_needed.2.1 record_needed.2.2.1 h)

/-- The store recorded under the join guard. -/
def A1c : List (Rec 8) := [⟨gk 3, aPlusI, byteFp aPlusI⟩, recB (gk 3)]

/-- **(c) The record's path condition is the block's.** In the genuine run at
`i = 4` through `2` (control flow and the branch sides hold, the VC's records
hold, and the VC agrees) the records with the store under `g3` fail. -/
theorem record_pc_join :
    (∀ c ∈ cs1, c.eval ρel = true) ∧ Inb B0 R0 A1 ρel ∧ Agree B0 R0 ρel vc1 ∧
      ¬ Inb B0 R0 A1c ρel := by
  refine ⟨by decide, inb_ρ1, vc1_agree_i4, fun h => ?_⟩
  have := h ⟨gk 3, aPlusI, byteFp aPlusI⟩ (by simp [A1c]) (by decide)
  exact aPlusI_out ((inObject_iff_on B0 R0 _ _).mpr this)

/-- The store recorded with `b`, at the store's address in `ρthen`. -/
def A1d : List (Rec 8) := [recB (gk 1), recB (gk 3)]

/-- **(d) A record for another object.** `b` and `a + i` have the same
address in `ρthen`; the record of `b` holds, and the store through `a + i`
(provenance `a`) does not agree. -/
theorem record_other_object :
    (pb.eval ρthen).addr = (aPlusI.eval ρthen).addr ∧ provAt B0 ρthen aPlusI = some 0 ∧
      CF GP ρthen ∧ Inb B0 R0 A1d ρthen ∧ ¬ Agree B0 R0 ρthen x1 := by
  refine ⟨by decide, by simp [aPlusI, provAt, sel, provO, B0], by unfold CF; decide, ?_,
    x1_not_agree _ rfl⟩
  intro r hr _
  simp only [A1d, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact pb_in _ _

/-! ### Wide accesses and range operations -/

/-- The straddle shape under a branch: the 2-byte store of
`SeaMTest.Object.Straddle` in block `1` (`i < 4`), the 2-byte read of `b`
after the join (block `3`), and the same read through the store inside block
`1`. -/
def Wst : Term 8 .memory := .wstore W2 m0 aI1 v2 1

/-- The memory joined at `3`: `ite(g3 ∧ g2, m0, Wst)`. -/
def MW : Term 8 .memory := GP.join 3 [(2, m0)] Wst

def spanA : Rec 8 := ⟨gk 1, aI1, spanRecFp aI1 W2.bytes⟩
def spanB1 : Rec 8 := ⟨gk 1, pb, spanRecFp pb W2.bytes⟩
def spanB3 : Rec 8 := ⟨gk 3, pb, spanRecFp pb W2.bytes⟩

/-- The records of the wide controls: the store's span under `g1`, the reads
of `b` under `g1` (in the branch) and `g3` (after the join). -/
def AW : List (Rec 8) := [spanA, spanB1, spanB3]

/-- The read of `b` after the join. -/
def xW : Term 8 (.bv (8 * W2.bytes)) := .wselect W2 MW pb 1

/-- The read of `b` through the store, in block `1`. -/
def xS : Term 8 (.bv (8 * W2.bytes)) := .wselect W2 Wst pb 1

theorem emits_aI1 (G : Guards 8) (A : List (Rec 8)) (b : Nat) : Emits G A b aI1 :=
  .strict2 rfl (.strict0 rfl) (.strict0 rfl)

theorem emits_Wst : Emits GP AW 1 Wst :=
  .wstore (.strict0 rfl) (emits_aI1 _ _ _) (.strict0 rfl) (by simp [AW, spanA, GP])
    (Covers.self _ _)

theorem emits_MW : Emits GP AW 3 MW :=
  .join [(2, m0)] 1 Wst (by decide) rfl
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .strict0 rfl) emits_Wst

theorem emits_xW : Emits GP AW 3 xW :=
  .wselect emits_MW (.strict0 rfl) (by simp [AW, spanB3, GP]) (Covers.self _ _)

theorem emits_xS : Emits GP AW 1 xS :=
  .wselect emits_Wst (.strict0 rfl) (by simp [AW, spanB1, GP]) (Covers.self _ _)

/-- The assertion after the join: `g3 => xW = wselect2(m0, b)`. -/
def goalW : Scoped 8 := ⟨gk 3, 3, .eq xW (.wselect W2 m0 pb 1)⟩

/-- The assertion in the branch: `g1 => xS = wselect2(m0, b)`. -/
def goalS : Scoped 8 := ⟨gk 1, 1, .eq xS (.wselect W2 m0 pb 1)⟩

theorem goalW_wf : goalW.WF GP AW :=
  ⟨.block 3, .strict2 rfl emits_xW (.wselect (.strict0 rfl) (.strict0 rfl)
    (by simp [AW, spanB3, GP, goalW]) (Covers.self _ _))⟩

theorem goalS_wf : goalS.WF GP AW :=
  ⟨.block 1, .strict2 rfl emits_xS (.wselect (.strict0 rfl) (.strict0 rfl)
    (by simp [AW, spanB1, GP, goalS]) (Covers.self _ _))⟩

def vcW : Term 8 .bool := land (cs1 ++ [.boolNot (land [goalW.term])])
def vcS : Term 8 .bool := land (cs1 ++ [.boolNot (land [goalS.term])])

/-- **A wide store under a branch and a wide read after the join are well
formed.** -/
theorem vcW_wf : WF GP AW vcW :=
  ⟨cs1, [goalW], fun c hc => List.mem_append_left _ hc, cs1_ok AW,
    by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact goalW_wf, rfl⟩

theorem vcS_wf : WF GP AW vcS :=
  ⟨cs1, [goalS], fun c hc => List.mem_append_left _ hc, cs1_ok AW,
    by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact goalS_wf, rfl⟩

/-- The read of `b` (20, 21) is in `b`. -/
theorem spanB_in (i₀ : Nat) (gs : Nat → Bool) :
    InObjectOn B0 R0 (ρw i₀ gs) pb (spanRecFp pb W2.bytes (ρw i₀ gs)) := by
  intro k hk X hX
  simp [provAt, sel, provO, B0] at hk
  subst hk
  revert hX
  simp only [spanRecFp, spanFp, R0, Obj.contains, distance, Term.eval, ρw, W2]
  revert X
  decide

/-- `i = 4`, the path through `2`: the store is not taken (it would leave
`a`). -/
theorem inb_W4 : Inb B0 R0 AW ρel := by
  intro r hr hpc
  simp only [AW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd hpc (by decide)
  · exact absurd hpc (by decide)
  · exact spanB_in _ _

/-- `i = 2`, the path through `1`: the store at 17, 18 is in `a`. -/
abbrev ρel1 : Environment 8 := ρw 2 (fun k => k = 1 || k = 3)

theorem cf_W2 : CF GP ρel1 := by
  unfold CF; decide

theorem inb_W2 : Inb B0 R0 AW ρel1 := by
  intro r hr hpc
  simp only [AW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · change InObjectOn B0 R0 ρel1 aI1 (spanRecFp aI1 W2.bytes ρel1)
    intro k hk X hX
    simp [provAt, sel, provO, B0, aI1] at hk
    subst hk
    revert hX
    simp only [spanRecFp, spanFp, R0, Obj.contains, distance, aI1, Term.eval, ρw, W2]
    revert X
    decide
  · exact spanB_in _ _
  · exact spanB_in _ _

/-- **On the in-bounds paths the wide VCs agree**: through `2` at `i = 4`
(the store not reached), through `1` at `i = 2` (the store reached, in `a`). -/
theorem vcW_agree_4 : Agree B0 R0 ρel vcW := agree_vc_of_cf vcW_wf cf_ρ1 inb_W4
theorem vcW_agree_2 : Agree B0 R0 ρel1 vcW := agree_vc_of_cf vcW_wf cf_W2 inb_W2

/-- The context of `vcS`: the records and its sides. -/
def PS (ρ : Environment 8) : Prop := Inb B0 R0 AW ρ ∧ ∀ c ∈ cs1, c.eval ρ = true

/-- `xS` with the store skipped (`wide_skip_O`). -/
theorem xS_trail (P : Environment 8 → Prop) : Trail B0 R0 P xS (.wselect W2 m0 pb 1) :=
  .wideSkipO W2 W2 m0 aI1 pb v2 1 1 0 1 (by simp [aI1, provO, B0]) (by simp [provO, B0])
    (by decide)

def uS : Term 8 .bool :=
  land (cs1 ++
    [.boolNot (.boolImpl (gk 1) (.eq (.wselect W2 m0 pb 1) (.wselect W2 m0 pb 1)))])

theorem vcS_trail : Trail B0 R0 PS vcS uS := by
  have := Trail.land_pairs (B := B0) (R := R0) (P := PS)
    (cs1.map (fun c => (c, c)) ++
      [(.boolNot (land [goalS.term]),
        .boolNot (.boolImpl (gk 1) (.eq (.wselect W2 m0 pb 1) (.wselect W2 m0 pb 1))))])
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact .refl _
      · exact .boolNot (.boolImpl (.refl _) (.eq (xS_trail _) (.refl _))))
  simpa [vcS, uS, List.map_append, List.map_map, Function.comp_def] using this

theorem uS_false : ∀ ρ, uS.eval ρ = false := by
  intro ρ
  rw [Bool.eq_false_iff]
  intro h
  have := (eval_land ρ _).mp h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [Term.eval] at this

/-- `xW` with the read pushed into the join's arms, the store skipped in the
arm that has it. -/
def xW' : Term 8 (.bv (8 * W2.bytes)) :=
  .ite (GP.edge 3 2) (.wselect W2 m0 pb 1) (.wselect W2 m0 pb 1)

theorem xW_trail (P : Environment 8 → Prop) : Trail B0 R0 P xW xW' :=
  .trans (.wideIte W2 (GP.edge 3 2) m0 Wst pb 1)
    (.ite (.refl _) (.refl _) (xS_trail P))

def uW : Term 8 .bool :=
  land (cs1 ++ [.boolNot (.boolImpl (gk 3) (.eq xW' (.wselect W2 m0 pb 1)))])

theorem vcW_trail : Trail B0 R0 PS vcW uW := by
  have := Trail.land_pairs (B := B0) (R := R0) (P := PS)
    (cs1.map (fun c => (c, c)) ++
      [(.boolNot (land [goalW.term]),
        .boolNot (.boolImpl (gk 3) (.eq xW' (.wselect W2 m0 pb 1))))])
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact .refl _
      · exact .boolNot (.boolImpl (.refl _) (.eq (xW_trail PS) (.refl _))))
  simpa [vcW, uW, List.map_append, List.map_map, Function.comp_def] using this

theorem uW_false : ∀ ρ, uW.eval ρ = false := by
  intro ρ
  rw [Bool.eq_false_iff]
  intro h
  have := (eval_land ρ _).mp h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [Term.eval, xW'] at this

/-- **The wide read after the join, end to end** (`guarded_unsat_of`, `wideIte`
then `wideSkipO`). -/
theorem vcW_unsat : ¬ ∃ ρ, Inb B0 R0 AW ρ ∧ vcW.eval ρ = true :=
  guarded_unsat_of layout0 vcW_wf PS
    (fun _ hinb hvc => ⟨hinb, land_append_sides hvc⟩) vcW_trail uW_false

/-- **The straddle under a branch, end to end** (`guarded_unsat_of`, the
`wideSkipO` step): no execution keeps the recorded accesses in their objects
and makes `vcS` true. The step premises are discharged under the context
`PS`. -/
theorem vcS_unsat : ¬ ∃ ρ, Inb B0 R0 AW ρ ∧ vcS.eval ρ = true :=
  guarded_unsat_of layout0 vcS_wf PS
    (fun _ hinb hvc => ⟨hinb, land_append_sides hvc⟩) vcS_trail uS_false

/-- **Negative: a byte record for a 2-byte store.** The store's record covers
one byte (`byteFp`), at `i = 4` the byte at 19 in `a`: `Inb` holds, though the
store reaches 20 in `b` and `Agree` fails. (`ρel4` satisfies `CF` with `g1`
true at `i = 4`; it violates the branch side, so it is not an execution of a
VC; `agree_of_emits` needs only `CF` and `Inb`.) -/
def AWbad : List (Rec 8) := [⟨gk 1, aI1, byteFp aI1⟩]

abbrev ρel4 : Environment 8 := ρw 4 (fun k => k = 1 || k = 3)

theorem inb_bad : Inb B0 R0 AWbad ρel4 := by
  intro r hr hpc
  simp only [AWbad, List.mem_singleton] at hr
  subst hr
  intro k hk X hX
  simp [provAt, sel, provO, B0, aI1] at hk
  subst hk
  revert hX
  simp only [byteFp, R0, Obj.contains, distance, aI1, Term.eval, ρw]
  revert X
  decide

theorem wstore_byte_record_not_agree : ¬ Agree B0 R0 ρel4 Wst := by
  simp only [Wst, Agree, InObjectOn]
  intro h
  have := h.2.2.2 0 (by simp [aI1, provAt, sel, provO, B0]) 20 (by decide)
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- So the store is not available under the byte record (it would agree). -/
theorem wstore_byte_record_not_emits : ¬ Emits GP AWbad 1 Wst := fun h =>
  wstore_byte_record_not_agree (agree_of_emits (by unfold CF; decide) inb_bad (by decide) h)

/-! A range operation: a copy and a set, each with its range recorded. -/

/-- `mset(mcopy(m0, m0, a + i, b, 2), a, 2, 7)`. -/
def Mr : Term 8 .memory :=
  .mset (.mcopy m0 m0 aPlusI pb (.bv 2)) pa (.bv 2) (.bv 7)

def AR : List (Rec 8) :=
  [⟨gk 1, aPlusI, rangeRecFp aPlusI (.bv 2)⟩, ⟨gk 1, pb, rangeRecFp pb (.bv 2)⟩,
   ⟨gk 1, pa, rangeRecFp pa (.bv 2)⟩, ⟨gk 1, pa, byteFp pa⟩]

theorem emits_Mr : Emits GP AR 1 Mr :=
  .mset (.mcopy (.strict0 rfl) (.strict0 rfl) (emits_aPlusI _ _ _) (.strict0 rfl)
      (.strict0 rfl) (by simp [AR, GP]) (Covers.self _ _) (by simp [AR, GP]) (Covers.self _ _))
    (.strict0 rfl) (.strict0 rfl) (.strict0 rfl) (by simp [AR, GP]) (Covers.self _ _)

def goalR : Scoped 8 := ⟨gk 1, 1, .eq (.select Mr pa) (.bv 7)⟩

theorem goalR_wf : goalR.WF GP AR :=
  ⟨.block 1, .strict2 rfl (.select emits_Mr (.strict0 rfl) (by simp [AR, GP, goalR])
    (Covers.self _ _)) (.strict0 rfl)⟩

def vcR : Term 8 .bool := land (cs1 ++ [.boolNot (land [goalR.term])])

theorem vcR_wf : WF GP AR vcR :=
  ⟨cs1, [goalR], fun c hc => List.mem_append_left _ hc, cs1_ok AR,
    by intro k hk; simp only [List.mem_singleton] at hk; subst hk; exact goalR_wf, rfl⟩

set_option linter.unusedSimpArgs false in
theorem inb_R2 : Inb B0 R0 AR ρel1 := by
  intro r hr hpc
  simp only [AR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
  · intro k hk X hX
    simp [provAt, sel, provO, B0, aPlusI, pa, pb] at hk
    subst hk
    revert hX
    simp only [rangeRecFp, byteFp, inRange, R0, Obj.contains, distance, aPlusI, pa, pb,
      Term.eval, ρw]
    revert X
    decide

/-- **The range operations agree where their ranges are in bounds**: the
copy's destination (17, 18 in `a`) and source (20, 21 in `b`), the set's
range (16, 17 in `a`). -/
theorem vcR_agree : Agree B0 R0 ρel1 vcR := agree_vc_of_cf vcR_wf cf_W2 inb_R2

/-! ### The unguarded program -/

/-- One block, the entry, which is the exit. -/
def G0 : Guards 8 where
  g := gk
  free := gk_free
  preds := fun _ => []
  blocks := []
  exit := 0

/-- `assert load(store(m0, a + i, 7), b) = load(m0, b)` in the entry. -/
def goal0 : Scoped 8 := ⟨gk 0, 0, .eq T (.select m0 pb)⟩

def vcU : Term 8 .bool := land (G0.cf ++ [.boolNot (land [goal0.term])])

def AU : List (Rec 8) := [⟨gk 0, aPlusI, byteFp aPlusI⟩, recB (gk 0)]

theorem vcU_wf : WF G0 AU vcU :=
  ⟨G0.cf, [goal0], fun _ hc => hc, fun _ hc => Or.inl hc,
    by
      intro k hk; simp only [List.mem_singleton] at hk; subst hk
      exact ⟨.block 0, .strict2 rfl
        (.select (.store (.strict0 rfl) (emits_aPlusI _ _ _) (.strict0 rfl)
          (by simp [AU, G0, goal0]) (Covers.self _ _)) (.strict0 rfl)
          (by simp [AU, recB, G0, goal0]) (Covers.self _ _))
        (.select (.strict0 rfl) (.strict0 rfl) (by simp [AU, recB, G0, goal0]) (Covers.self _ _))⟩,
    rfl⟩

def uU : Term 8 .bool :=
  land (G0.cf ++ [.boolNot (.boolImpl (gk 0) (.eq (.select m0 pb) (.select m0 pb)))])

theorem vcU_trail (P : Environment 8 → Prop) : Trail B0 R0 P vcU uU :=
  .boolAnd (.refl _) (.boolNot (.boolImpl (.refl _) (.eq
    (.rowSkipO m0 aPlusI pb (.bv 7) 0 1 (by simp [aPlusI, provO, B0]) (by simp [provO, B0])
      (by decide)) (.refl _))))

theorem uU_false : ∀ ρ, uU.eval ρ = false := by
  intro ρ
  simp [uU, G0, Guards.cf, land, gk, Term.eval]

/-- **(e) `Inb` is needed.** The unguarded VC is well formed and a trail
refutes it under its records (`guarded_unsat`), but at `i = 4` it is true, it
does not agree, and its records fail. -/
theorem unguarded_inb_needed :
    WF G0 AU vcU ∧ (¬ ∃ ρ, Inb B0 R0 AU ρ ∧ vcU.eval ρ = true) ∧
      vcU.eval (ρw 4 fun _ => false) = true ∧ ¬ Agree B0 R0 (ρw 4 fun _ => false) vcU ∧
      ¬ Inb B0 R0 AU (ρw 4 fun _ => false) := by
  refine ⟨vcU_wf, guarded_unsat layout0 vcU_wf (vcU_trail _) uU_false, by decide, ?_, ?_⟩
  · intro h
    have key : ∀ E : Term 8 .bool, Agree B0 R0 (ρw 4 fun _ => false) E →
        E = .eq T (.select m0 pb) → False := by
      rintro E hE rfl
      exact aPlusI_out hE.1.1.2.2.2
    have himp : ∀ E : Term 8 .bool, E = .eq T (.select m0 pb) →
        ¬ Agree B0 R0 (ρw 4 fun _ => false) (.boolImpl (.bool true) E) := by
      rintro E rfl hi
      rcases hi with ⟨-, hE⟩ | ⟨-, hf⟩ | ⟨hE, -⟩
      · exact key _ hE rfl
      · cases hf
      · exact key _ hE rfl
    rcases h with ⟨-, h⟩ | ⟨-, hf⟩ | ⟨h, -⟩
    · exact himp _ rfl h
    · cases hf
    · exact himp _ rfl h
  · intro h
    have := h ⟨gk 0, aPlusI, byteFp aPlusI⟩ (by simp [AU]) rfl
    exact aPlusI_out ((inObject_iff_on B0 R0 _ _).mpr this)

/-! ### The entry block as the C++ emits it -/

/-- Every block's guard is a fresh variable, the entry's too (VCGen.cpp:285). -/
def gv (k : Nat) : Term 8 .bool := .var .bool k

/-- The path-not-taken program with the entry guard a variable: the edges out
of the entry read it (VCGen.cpp:154). -/
def GE : Guards 8 where
  g := gv
  free := fun k => .var k
  preds := fun b => if b = 1 ∨ b = 2 then [0] else if b = 3 then [2, 1] else []
  blocks := [1, 2, 3]
  exit := 3

/-- Control flow forces the entry guard: the exit's guard, an edge into it,
and the edge into that block from the entry. -/
theorem cfE_entry {ρ : Environment 8} (h : CF GE ρ) : (GE.g 0).eval ρ = true := by
  have hx : (gv 3).eval ρ = true := h (GE.g 3) (List.mem_append_right _ (List.mem_singleton_self _))
  have s1 : (Term.boolImpl (gv 1) (.boolAnd (gv 1) (gv 0))).eval ρ = true :=
    h (GE.side 1) (List.mem_append_left _ (List.mem_map_of_mem (by decide)))
  have s2 : (Term.boolImpl (gv 2) (.boolAnd (gv 2) (gv 0))).eval ρ = true :=
    h (GE.side 2) (List.mem_append_left _ (List.mem_map_of_mem (by decide)))
  have s3 : (Term.boolImpl (gv 3)
      (.boolOr (.boolAnd (gv 3) (gv 2)) (.boolAnd (gv 3) (gv 1)))).eval ρ = true :=
    h (GE.side 3) (List.mem_append_left _ (List.mem_map_of_mem (by decide)))
  show (gv 0).eval ρ = true
  simp only [gv, Term.eval] at hx s1 s2 s3 ⊢
  revert hx s1 s2 s3
  generalize ρ .bool 0 = b0
  generalize ρ .bool 1 = b1
  generalize ρ .bool 2 = b2
  generalize ρ .bool 3 = b3
  revert b0 b1 b2 b3
  decide

/-- The entry runs under `true` (VCGen.cpp:286): its read of `b`, recorded
under `true`, and its assumption `i ≠ 5`, scoped by `true`. -/
def yE : Term 8 (.bv 8) := .select m0 pb
def asmE : Scoped 8 := ⟨.bool true, 0, .ne (.var (.bv 8) 1) (.bv 5)⟩

def MEj : Term 8 .memory := GE.join 3 [(2, m0)] St1
def xE : Term 8 (.bv 8) := .select MEj pb

def brE1 : Scoped 8 := ⟨GE.edge 1 0, 0, cI⟩
def brE2 : Scoped 8 := ⟨GE.edge 2 0, 0, .boolNot cI⟩
def csE : List (Term 8 .bool) := GE.cf ++ [asmE.term, brE1.term, brE2.term]

/-- The guarantee in the exit: the read of `b` there equals the entry's. -/
def goalE : Scoped 8 := ⟨gv 3, 3, .eq xE yE⟩

def vcE : Term 8 .bool := land (csE ++ [.boolNot (land [goalE.term])])

def AE : List (Rec 8) :=
  [⟨.bool true, pb, byteFp pb⟩, ⟨gv 1, aPlusI, byteFp aPlusI⟩, ⟨gv 3, pb, byteFp pb⟩]

theorem emits_yE : Emits GE AE 0 yE :=
  .select (.strict0 rfl) (.strict0 rfl) (by simp [AE]) (Covers.true _ _)

/-- **The C++ entry, literally: well formed.** The entry's record and its
assumption have path condition `true`; the exit uses the entry's read through
dominance, which control flow gives (`cfE_entry`). -/
theorem vcE_wf : WF GE AE vcE := by
  refine ⟨csE, [goalE], fun c hc => List.mem_append_left _ hc, ?_, ?_, rfl⟩
  · intro c hc
    simp only [csE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl | rfl | rfl
    · exact Or.inl hc
    · exact Or.inr ⟨asmE, ⟨⟨.bool true, fun ρ hcf _ => cfE_entry hcf⟩,
        .strict2 rfl (.strict0 rfl) (.strict0 rfl)⟩, rfl⟩
    · exact Or.inr ⟨brE1, ⟨.edge 1 0, .strict2 rfl (.strict0 rfl) (.strict0 rfl)⟩, rfl⟩
    · exact Or.inr ⟨brE2, ⟨.edge 2 0, .strict1 rfl (.strict2 rfl (.strict0 rfl) (.strict0 rfl))⟩,
        rfl⟩
  · intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    refine ⟨.block 3, .strict2 rfl ?_ (.inherit (fun ρ hcf _ => cfE_entry hcf) emits_yE)⟩
    refine .select (.join [(2, m0)] 1 St1 (by decide) rfl ?_ ?_) (.strict0 rfl)
      (by simp [AE, GE, goalE]) (Covers.self _ _)
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .strict0 rfl
    · exact .store (.strict0 rfl) (emits_aPlusI _ _ _) (.strict0 rfl) (by simp [AE, GE])
        (Covers.self _ _)

/-- The checker's context for `vcE`. -/
def PE (ρ : Environment 8) : Prop := Inb B0 R0 AE ρ ∧ ∀ c ∈ csE, c.eval ρ = true

def xE' : Term 8 (.bv 8) := .ite (GE.edge 3 2) (.select m0 pb) (.select m0 pb)

def uE : Term 8 .bool := land (csE ++ [.boolNot (.boolImpl (gv 3) (.eq xE' yE))])

theorem vcE_trail : Trail B0 R0 PE vcE uE := by
  have := Trail.land_pairs (B := B0) (R := R0) (P := PE)
    (csE.map (fun c => (c, c)) ++
      [(.boolNot (land [goalE.term]), .boolNot (.boolImpl (gv 3) (.eq xE' yE)))])
    (by
      intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact .refl _
      · exact .boolNot (.boolImpl (.refl _) (.eq (.trans (.rowIte (GE.edge 3 2) m0 St1 pb)
          (.ite (.refl _) (.refl _)
            (.rowSkipO m0 aPlusI pb (.bv 7) 0 1 (by simp [aPlusI, provO, B0])
              (by simp [provO, B0]) (by decide)))) (.refl _))))
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.map_cons,
    List.map_nil] at this
  exact this

theorem uE_false : ∀ ρ, uE.eval ρ = false := by
  intro ρ
  rw [Bool.eq_false_iff]
  intro h
  have := (eval_land ρ _).mp h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [Term.eval, xE', yE] at this

/-- **The C++ entry, end to end.** -/
theorem vcE_unsat : ¬ ∃ ρ, Inb B0 R0 AE ρ ∧ vcE.eval ρ = true :=
  guarded_unsat_of layout0 vcE_wf PE (fun _ hinb hvc => ⟨hinb, land_append_sides hvc⟩)
    vcE_trail uE_false

end SeaMTest.Object.Guarded
