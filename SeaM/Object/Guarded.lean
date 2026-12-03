-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Trail

/-! # Agree of a block-guard verification condition

`trail_sound` and `trail_unsat` take `Agree` of the trail's start as a
premise. This file derives it for a verification condition of the shape
sea-mlir's VCGen emits (lib/VC/VCGen.cpp at sea-mlir 15538fc), on the
access core (every access constructor, ite joins, every strict operator), from the
access records of the encoding: in every execution that makes the VC true and
keeps every recorded access in its object (`Inb`), the VC agrees
(`agree_vc`), so a trail to a false term refutes the VC under `Inb`
(`guarded_unsat`).

* **Guards** (`Guards`). A block `b` has a guard `g b`, an access-free
  Boolean term (VCGen.cpp:157: a fresh constant per block). `preds b` lists
  its predecessors, in the order of the join. The edge from `p` into `b` is
  `g b ∧ g p` (:174, the predecessor's guard read at :154).
* **The entry block.** The C++ gives the entry a fresh guard constant too
  (:285), which the edges out of it read (:154), but runs it under the path
  condition `true` (:286): its records and scoped sides have `pc = true`.
  The model takes this literally: a record's path condition need only cover
  its block (`Covers`: true wherever control flow and the block's guard are),
  and `true` covers every block; a scoped conjunct's path condition need only
  imply its block's guard under control flow (`Pc`), which holds for `true`
  in the entry because control flow forces the entry guard from the exit
  guard. (Control `SeaMTest.Object.Guarded.vcE_wf`.) Choosing `g entry =
  true` instead is also allowed.
* **Control flow** (`CF`). For every non-entry block `b` (`blocks`), the side
  `g b => OR(edges into b)` (:178), and the exit guard (:313-314). `CF` is
  the truth of these conjuncts.
* **Joins** (`Guards.join`). A value joined at `b` from the predecessors
  `p_1 … p_k` is `ite(edge p_1, v_1, … ite(edge p_(k-1), v_(k-1), v_k))`, the
  last edge the default (:214-220). With one predecessor it is `v_1`.
* **Records** (`Rec`, `Inb`). An access record is a path condition, the
  access pointer and the footprint: `Inb` says that where the path condition
  holds, the footprint lies in the object of the pointer's provenance
  (`InObjectOn`). This is the meaning of the C++ `inbSeen` entries
  `pc ∧ ¬inb` (lib/VC/OpSem.cpp:546, 1223, 1377) when none is satisfiable.
  The C++ inserts an entry only when `inb` is not syntactically `true`
  (OpSem.cpp:545-546, an access the rewriter already proves in bounds has
  none); the model needs a record for every access, so such an access's
  record is a proof obligation outside the VC. A byte access records the
  one byte at its address (`byteFp`, as `InObject`). A record carries the
  program's pointer: the provenance of an access is read from the term the
  VC emits, before any rewrite. (The C++
  rewrites the pointer before it builds the condition, OpSem.cpp:521; a
  rewrite that gains a provenance changes what the record says.)
* **Availability** (`Emits`). `Emits G A b t`: the term `t` is a value
  available in block `b`. Variables, literals, and every strict operator
  (`strictArgs`: all constructors except the memory accesses and the cell
  compare) over available values; a byte `select` / `store` whose operands are
  available and whose record `(pc, a, byteFp a)` is in `A`, `pc` covering
  `b`; a wide `wselect` / `wstore`, a range `mset` / `mhavoc`, a `mfill` and a
  `smap`, likewise, with the record's footprint the one `Agree` asks
  (`spanRecFp`: the `w` bytes, the fill's data; `rangeRecFp`: the range; `entRecFp`:
  the entry offsets; the entry values are available too); an `mcopy`, with a
  record for the destination range and one for the source range; a
  `unitOverlap`, with a byte record for each operand; a value of a block `d`
  that dominates `b` (`Dom`: in every execution satisfying `CF`, `g b` implies
  `g d`); a join at `b` whose arms are available in their
  predecessors, which are `preds b` in order. A program `ite` (a select of
  values) is a strict operator: all its arguments must be available.
* **The VC** (`WF`). A conjunction of the control-flow sides, in any order
  interleaved with the scoped sides `pc => e` (assumptions, branch
  conditions; OpSem.cpp:31-33, 1599-1606), and the negation of the
  conjunction of the scoped guarantees `pc => e'` (OpSem.cpp:35-36,
  VCGen.cpp:322-326). The path condition `pc` of a scoped conjunct implies,
  under control flow, the guard of its block: the guard itself, an edge out
  of the block (a branch condition is scoped by the edge, :1604), `true` in
  the entry; `e` is available in that block (`Scoped.WF`).

`agree_of_emits`: in an execution satisfying `CF` and `Inb`, a value
available in a block whose guard is true agrees. The default join arm agrees
only under `CF` (some edge holds where the block's guard does); a dominating
block's value only where `CF` makes its guard true; both are needed only where
the VC is true. `agree_vc`: where the VC of a `WF` term is true and `Inb`
holds, the VC agrees. `guarded_unsat_of`: a trail from the VC to a term
false everywhere, under a premise `P` that `Inb ∧ VC` implies, refutes
`Inb ∧ VC` on a disjoint layout. The intended `P` is the checker's context:
the records and the sides (control flow and the scoped sides), not the
negated guarantees. Under `P = Inb ∧ VC` (`guarded_unsat`) every step premise
holds vacuously once the VC is refuted, so using it is circular; a trail is
evidence when its step premises hold in the context, and the path forms
(`Trail.implP`, `iteP`) let a premise hold only in its block.

Not covered. The pointer-sorted companion loads; the `--vc-join-cases` join;
a guard hook that replaces a block guard; the conjunct `¬g b` of a block
ending in `unreachable` (VCGen.cpp:315-317); critical edges (the C++ rejects
them, :169-175; the model does not need the restriction). That VCGen emits a
`WF` term, and that its records are the model's, is not shown: the C++ is not
modelled. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

variable {n : Nat}

/-! ## Access-free guards -/

/-- A Boolean term built from variables and literals by the Boolean
connectives: it reaches no access, so it agrees in every execution
(`AccessFree.agree`). Block guards and edges are of this form. -/
inductive AccessFree : Term n .bool → Prop
  | var (name : Nat) : AccessFree (.var .bool name)
  | bool (b : Bool) : AccessFree (.bool b)
  | boolNot {a : Term n .bool} : AccessFree a → AccessFree (.boolNot a)
  | boolAnd {a b : Term n .bool} : AccessFree a → AccessFree b → AccessFree (.boolAnd a b)
  | boolOr {a b : Term n .bool} : AccessFree a → AccessFree b → AccessFree (.boolOr a b)
  | boolImpl {a b : Term n .bool} : AccessFree a → AccessFree b → AccessFree (.boolImpl a b)

/-- An access-free term agrees in every execution. -/
theorem AccessFree.agree {t : Term n .bool} (h : AccessFree t) (B : Bases) (R : Registry n)
    (ρ : Environment n) : Agree B R ρ t := by
  induction h with
  | var => trivial
  | bool => trivial
  | boolNot _ ih => exact ih
  | boolAnd _ _ iha ihb => exact Or.inl ⟨iha, ihb⟩
  | boolOr _ _ iha ihb => exact Or.inl ⟨iha, ihb⟩
  | boolImpl _ _ iha ihb => exact Or.inl ⟨iha, ihb⟩

/-! ## Conjunctions and disjunctions of lists -/

/-- The conjunction of a list (`true` when empty), as `boolop::land`. -/
def land : List (Term n .bool) → Term n .bool
  | [] => .bool true
  | [x] => x
  | x :: xs => .boolAnd x (land xs)

/-- The disjunction of a list (`false` when empty), as `boolop::lor`. -/
def lor : List (Term n .bool) → Term n .bool
  | [] => .bool false
  | [x] => x
  | x :: xs => .boolOr x (lor xs)

theorem eval_land (ρ : Environment n) :
    ∀ l : List (Term n .bool), (land l).eval ρ = true ↔ ∀ x ∈ l, x.eval ρ = true
  | [] => by simp [land, Term.eval]
  | [x] => by simp [land]
  | x :: y :: xs => by
      rw [show land (x :: y :: xs) = .boolAnd x (land (y :: xs)) from rfl]
      simp only [Term.eval, Bool.and_eq_true, eval_land ρ (y :: xs), List.forall_mem_cons]

theorem eval_lor (ρ : Environment n) :
    ∀ l : List (Term n .bool), (lor l).eval ρ = true ↔ ∃ x ∈ l, x.eval ρ = true
  | [] => by simp [lor, Term.eval]
  | [x] => by simp [lor]
  | x :: y :: xs => by
      rw [show lor (x :: y :: xs) = .boolOr x (lor (y :: xs)) from rfl]
      simp only [Term.eval, Bool.or_eq_true, eval_lor ρ (y :: xs), List.mem_cons, exists_eq_or_imp]

/-- A conjunction agrees where every conjunct agrees. -/
theorem agree_land {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ l : List (Term n .bool), (∀ x ∈ l, Agree B R ρ x) → Agree B R ρ (land l)
  | [], _ => trivial
  | [x], h => by simpa [land] using h
  | x :: y :: xs, h => by
      simp only [land]
      exact Or.inl ⟨h x (by simp), by
        have := agree_land (y :: xs) (fun z hz => h z (List.mem_cons_of_mem _ hz))
        simpa only [land] using this⟩

/-- A disjunction agrees where every disjunct agrees. -/
theorem agree_lor {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ l : List (Term n .bool), (∀ x ∈ l, Agree B R ρ x) → Agree B R ρ (lor l)
  | [], _ => trivial
  | [x], h => by simpa [lor] using h
  | x :: y :: xs, h => by
      simp only [lor]
      exact Or.inl ⟨h x (by simp), by
        have := agree_lor (y :: xs) (fun z hz => h z (List.mem_cons_of_mem _ hz))
        simpa only [lor] using this⟩

/-! ## Guards, control flow, dominance, joins -/

/-- **The block guards** of a verification condition: a guard per block
(access-free), the predecessors of each block in join order, the non-entry
blocks (each has a control-flow side), and the exit block. -/
structure Guards (n : Nat) where
  g : Nat → Term n .bool
  free : ∀ b, AccessFree (g b)
  preds : Nat → List Nat
  blocks : List Nat
  exit : Nat

/-- The edge from `p` into `b`: `g b ∧ g p` (VCGen.cpp:174). -/
def Guards.edge (G : Guards n) (b p : Nat) : Term n .bool := .boolAnd (G.g b) (G.g p)

/-- The control-flow side of block `b`: `g b => OR(edges into b)`
(VCGen.cpp:178). -/
def Guards.side (G : Guards n) (b : Nat) : Term n .bool :=
  .boolImpl (G.g b) (lor ((G.preds b).map (G.edge b)))

/-- The control-flow conjuncts: a side per non-entry block and the exit
guard (VCGen.cpp:313-314). -/
def Guards.cf (G : Guards n) : List (Term n .bool) := G.blocks.map G.side ++ [G.g G.exit]

/-- **Control flow** holds in `ρ`: every control-flow conjunct is true. -/
def CF (G : Guards n) (ρ : Environment n) : Prop := ∀ c ∈ G.cf, c.eval ρ = true

/-- **Dominance** (semantic): wherever control flow holds, `b`'s guard implies
`d`'s. -/
def Dom (G : Guards n) (d b : Nat) : Prop :=
  ∀ ρ, CF G ρ → (G.g b).eval ρ = true → (G.g d).eval ρ = true

/-- **The ite join** at `b`: `ite(edge p_1, v_1, … ite(edge p_(k-1), v_(k-1),
v_k))` with the arms `(p_j, v_j)`, `j < k`, and the default `v_k`
(VCGen.cpp:214-220). -/
def Guards.join (G : Guards n) (b : Nat) {s : PTy} : List (Nat × Term n s) → Term n s → Term n s
  | [], vl => vl
  | (p, v) :: arms, vl => .ite (G.edge b p) v (G.join b arms vl)

theorem Guards.edge_free (G : Guards n) (b p : Nat) : AccessFree (G.edge b p) :=
  .boolAnd (G.free b) (G.free p)

theorem Guards.cf_agree (G : Guards n) (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ c ∈ G.cf, Agree B R ρ c := by
  intro c hc
  simp only [Guards.cf, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨b, -, rfl⟩ | rfl
  · refine Or.inl ⟨(G.free b).agree B R ρ, agree_lor _ ?_⟩
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact (G.edge_free b p).agree B R ρ
  · exact (G.free _).agree B R ρ

/-- Under control flow, a non-entry block whose guard is true has a
predecessor whose guard is true. -/
theorem CF.pred {G : Guards n} {ρ : Environment n} (hcf : CF G ρ) {b : Nat} (hb : b ∈ G.blocks)
    (hg : (G.g b).eval ρ = true) : ∃ p ∈ G.preds b, (G.g p).eval ρ = true := by
  have hs := hcf (G.side b) (List.mem_append_left _ (List.mem_map_of_mem hb))
  simp only [Guards.side, Term.eval, hg, Bool.not_true, Bool.false_or] at hs
  obtain ⟨x, hx, hxv⟩ := (eval_lor ρ _).mp hs
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [Guards.edge, Term.eval, Bool.and_eq_true] at hxv
  exact ⟨p, hp, hxv.2⟩

/-! ## Access records -/

/-- **An access record**: the path condition of the access, its pointer (the
program's, unrewritten) and its footprint in each execution. -/
structure Rec (n : Nat) where
  pc : Term n .bool
  ptr : Term n .ptr
  fp : Environment n → Address n → Prop

/-- The footprint of a byte access at `a`: the one byte at its address. -/
def byteFp (a : Term n .ptr) : Environment n → Address n → Prop :=
  fun ρ X => X = (a.eval ρ).addr

/-- The footprint of a `w`-byte access at `a` (a wide access, a fill's data):
the `w` addresses from `a`'s upwards (`spanFp`). -/
def spanRecFp (a : Term n .ptr) (w : Nat) : Environment n → Address n → Prop :=
  fun ρ => spanFp (a.eval ρ).addr w

/-- The footprint of a range operation at `d` of length `len`: the circular
range `inRange`. -/
def rangeRecFp (d : Term n .ptr) (len : Term n (.bv n)) : Environment n → Address n → Prop :=
  fun ρ => inRange (d.eval ρ).addr (len.eval ρ)

/-- The footprint of a store-map at `b` with entries `es`: `entFp`. -/
def entRecFp (es : Entries n) (b : Term n .ptr) : Environment n → Address n → Prop :=
  fun ρ => entFp es (b.eval ρ).addr

/-- **The records hold** in `ρ`: every record whose path condition is true
has its footprint in the object of its pointer's provenance. -/
def Inb (B : Bases) (R : Registry n) (A : List (Rec n)) (ρ : Environment n) : Prop :=
  ∀ r ∈ A, r.pc.eval ρ = true → InObjectOn B R ρ r.ptr (r.fp ρ)

/-- `Inb` of a record with footprint `spanRecFp a w` is the `InObjectOn` that
`Agree` of a wide access or a fill asks. -/
theorem spanRecFp_inb {B : Bases} {R : Registry n} {A : List (Rec n)} {ρ : Environment n}
    {pc : Term n .bool} {a : Term n .ptr} {w : Nat} (hinb : Inb B R A ρ)
    (hr : (⟨pc, a, spanRecFp a w⟩ : Rec n) ∈ A) (hpc : pc.eval ρ = true) :
    InObjectOn B R ρ a (spanFp (a.eval ρ).addr w) := hinb _ hr hpc

/-- Likewise for `rangeRecFp`. -/
theorem rangeRecFp_inb {B : Bases} {R : Registry n} {A : List (Rec n)} {ρ : Environment n}
    {pc : Term n .bool} {d : Term n .ptr} {len : Term n (.bv n)} (hinb : Inb B R A ρ)
    (hr : (⟨pc, d, rangeRecFp d len⟩ : Rec n) ∈ A) (hpc : pc.eval ρ = true) :
    InObjectOn B R ρ d (inRange (d.eval ρ).addr (len.eval ρ)) := hinb _ hr hpc

/-- Likewise for `entRecFp`. -/
theorem entRecFp_inb {B : Bases} {R : Registry n} {A : List (Rec n)} {ρ : Environment n}
    {pc : Term n .bool} {b : Term n .ptr} {es : Entries n} (hinb : Inb B R A ρ)
    (hr : (⟨pc, b, entRecFp es b⟩ : Rec n) ∈ A) (hpc : pc.eval ρ = true) :
    InObjectOn B R ρ b (entFp es (b.eval ρ).addr) := hinb _ hr hpc

/-- The path condition `pc` of a record covers block `b`: wherever control
flow holds and `b`'s guard is true, `pc` is true. `b`'s guard covers `b`
(`Covers.self`); so does `true`, the path condition of the entry block. -/
def Covers (G : Guards n) (b : Nat) (pc : Term n .bool) : Prop :=
  ∀ ρ, CF G ρ → (G.g b).eval ρ = true → pc.eval ρ = true

theorem Covers.self (G : Guards n) (b : Nat) : Covers G b (G.g b) := fun _ _ h => h

theorem Covers.true (G : Guards n) (b : Nat) : Covers G b (.bool true) := fun _ _ _ => rfl

/-! ## Strict operators -/

/-- The values of node indices. -/
def idxArgs : Indices n → List (Σ s : PTy, Term n s)
  | .nil => []
  | .cons x _ xs => ⟨_, x⟩ :: idxArgs xs

/-- **The strict operators** and their arguments: every constructor whose
`Agree` is the conjunction of its arguments' (or, for `and` / `or` / `=>`,
implied by it; for an ite, by all three), with no access condition of its
own. Variables and literals have no arguments. The accesses (byte, wide,
range, fill, store-map) and the cell compare are not strict (`none`); each has
its own `Emits` constructor. -/
def strictArgs : {s : PTy} → Term n s → Option (List (Σ s : PTy, Term n s))
  | _, .var _ _ => some []
  | _, .bool _ => some []
  | _, .bv _ => some []
  | _, .ite c t e => some [⟨_, c⟩, ⟨_, t⟩, ⟨_, e⟩]
  | _, .eq a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .ult a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .add a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sub a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .mul a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .udiv a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sdiv a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .urem a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .srem a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvAnd a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvOr a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .bvXor a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .shl a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .lshr a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .ashr a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sext _ v => some [⟨_, v⟩]
  | _, .zext _ v => some [⟨_, v⟩]
  | _, .ne a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .ule a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .ugt a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .uge a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .slt a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sle a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sgt a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .sge a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .umulNoOverflow a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .smulNoOverflow a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .smulNoUnderflow a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolNot a => some [⟨_, a⟩]
  | _, .boolAnd a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolOr a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolImpl a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolEq a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .boolNe a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .extract _ _ v => some [⟨_, v⟩]
  | _, .concat a b => some [⟨_, a⟩, ⟨_, b⟩]
  | _, .cast _ v => some [⟨_, v⟩]
  | _, .addr p => some [⟨_, p⟩]
  | _, .toInt p => some [⟨_, p⟩]
  | _, .toBits p => some [⟨_, p⟩]
  | _, .fromInt v => some [⟨_, v⟩]
  | _, .fromBits v => some [⟨_, v⟩]
  | _, .ptrEq p q => some [⟨_, p⟩, ⟨_, q⟩]
  | _, .diff p q => some [⟨_, p⟩, ⟨_, q⟩]
  | _, .index b xs _ _ _ => some (⟨_, b⟩ :: idxArgs xs)
  | _, .offset xs _ _ => some (idxArgs xs)
  | _, .constMem v => some [⟨_, v⟩]
  | _, .unitOverlap _ _ => none
  | _, .select _ _ => none
  | _, .store _ _ _ => none
  | _, .mset _ _ _ _ => none
  | _, .mcopy _ _ _ _ _ => none
  | _, .mhavoc _ _ _ _ => none
  | _, .mfill _ _ _ => none
  | _, .smap _ _ _ => none
  | _, .wselect _ _ _ _ => none
  | _, .wstore _ _ _ _ _ => none

theorem agreeIdx_of_idxArgs {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ xs : Indices n, (∀ x ∈ idxArgs xs, Agree B R ρ x.2) → AgreeIdx B R ρ xs
  | .nil, _ => trivial
  | .cons x _ xs, h => by
      simp only [idxArgs, List.forall_mem_cons] at h
      exact ⟨h.1, agreeIdx_of_idxArgs xs h.2⟩

/-- The values of a store-map's entries. -/
def entVals : Entries n → List (Term n (.bv 8))
  | .nil => []
  | .cons _ v es => v :: entVals es

theorem agreeEnt_of_entVals {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ es : Entries n, (∀ v ∈ entVals es, Agree B R ρ v) → AgreeEnt B R ρ es
  | .nil, _ => trivial
  | .cons _ v es, h => by
      simp only [entVals, List.forall_mem_cons] at h
      exact ⟨h.1, agreeEnt_of_entVals es h.2⟩

/-- A strict operator agrees where its arguments agree. -/
theorem agree_of_strictArgs {B : Bases} {R : Registry n} {ρ : Environment n} {s : PTy}
    {t : Term n s} {l : List (Σ s : PTy, Term n s)} (h : strictArgs t = some l)
    (hl : ∀ x ∈ l, Agree B R ρ x.2) : Agree B R ρ t := by
  cases t <;> simp only [strictArgs, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    (try simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hl) <;> simp only [Agree]
  all_goals first
    | trivial
    | exact hl
    | exact ⟨hl.1, hl.2⟩
    | exact Or.inl ⟨hl.1, hl.2⟩
    | exact ⟨hl.1, agreeIdx_of_idxArgs _ hl.2⟩
    | exact agreeIdx_of_idxArgs _ hl
    | exact ⟨hl.1, by split <;> simp_all⟩

/-! ## Available values -/

/-- **`Emits G A b t`**: the term `t` is a value available in block `b` of the
verification condition with guards `G` and records `A` (see the module
header). -/
inductive Emits (G : Guards n) (A : List (Rec n)) : Nat → {s : PTy} → Term n s → Prop
  /-- A strict operator (a variable, a literal) over available values. -/
  | strict {b : Nat} {s : PTy} {t : Term n s} {l : List (Σ s : PTy, Term n s)} :
      strictArgs t = some l → (∀ x ∈ l, Emits G A b x.2) → Emits G A b t
  /-- A byte read, recorded under a path condition that holds wherever the
  block's guard does (`Covers`). -/
  | select {b : Nat} {m : Term n .memory} {a : Term n .ptr} {pc : Term n .bool} :
      Emits G A b m → Emits G A b a → ⟨pc, a, byteFp a⟩ ∈ A → Covers G b pc →
      Emits G A b (.select m a)
  /-- A byte write, recorded likewise. -/
  | store {b : Nat} {m : Term n .memory} {a : Term n .ptr} {v : Term n (.bv 8)}
      {pc : Term n .bool} :
      Emits G A b m → Emits G A b a → Emits G A b v → ⟨pc, a, byteFp a⟩ ∈ A → Covers G b pc →
      Emits G A b (.store m a v)
  /-- A wide read of `w` bytes, its span recorded. -/
  | wselect {b : Nat} {w : Width n} {m : Term n .memory} {a : Term n .ptr} {al : Nat}
      {pc : Term n .bool} :
      Emits G A b m → Emits G A b a → ⟨pc, a, spanRecFp a w.bytes⟩ ∈ A → Covers G b pc →
      Emits G A b (.wselect w m a al)
  /-- A wide write, its span recorded. -/
  | wstore {b : Nat} {w : Width n} {m : Term n .memory} {a : Term n .ptr}
      {v : Term n (.bv (8 * w.bytes))} {al : Nat} {pc : Term n .bool} :
      Emits G A b m → Emits G A b a → Emits G A b v → ⟨pc, a, spanRecFp a w.bytes⟩ ∈ A →
      Covers G b pc → Emits G A b (.wstore w m a v al)
  /-- A range set, its destination range recorded. -/
  | mset {b : Nat} {m : Term n .memory} {d : Term n .ptr} {l : Term n (.bv n)}
      {v : Term n (.bv 8)} {pc : Term n .bool} :
      Emits G A b m → Emits G A b d → Emits G A b l → Emits G A b v →
      ⟨pc, d, rangeRecFp d l⟩ ∈ A → Covers G b pc → Emits G A b (.mset m d l v)
  /-- A range copy, its destination and source ranges recorded (each under its
  own path condition). -/
  | mcopy {b : Nat} {md ms : Term n .memory} {d src : Term n .ptr} {l : Term n (.bv n)}
      {pc pc' : Term n .bool} :
      Emits G A b md → Emits G A b ms → Emits G A b d → Emits G A b src → Emits G A b l →
      ⟨pc, d, rangeRecFp d l⟩ ∈ A → Covers G b pc →
      ⟨pc', src, rangeRecFp src l⟩ ∈ A → Covers G b pc' →
      Emits G A b (.mcopy md ms d src l)
  /-- A range havoc, its destination range recorded. -/
  | mhavoc {b : Nat} {m h : Term n .memory} {d : Term n .ptr} {l : Term n (.bv n)}
      {pc : Term n .bool} :
      Emits G A b m → Emits G A b h → Emits G A b d → Emits G A b l →
      ⟨pc, d, rangeRecFp d l⟩ ∈ A → Covers G b pc → Emits G A b (.mhavoc m h d l)
  /-- A fill, the span of its data recorded. -/
  | mfill {b : Nat} {m : Term n .memory} {d : Term n .ptr} {data : List Byte}
      {pc : Term n .bool} :
      Emits G A b m → Emits G A b d → ⟨pc, d, spanRecFp d data.length⟩ ∈ A → Covers G b pc →
      Emits G A b (.mfill m d data)
  /-- A store-map, its entry values available and its entry offsets recorded. -/
  | smap {b : Nat} {m : Term n .memory} {p : Term n .ptr} {es : Entries n}
      {pc : Term n .bool} :
      Emits G A b m → Emits G A b p → (∀ v ∈ entVals es, Emits G A b v) →
      ⟨pc, p, entRecFp es p⟩ ∈ A → Covers G b pc → Emits G A b (.smap m p es)
  /-- A cell compare: both operands recorded as byte accesses. -/
  | unitOverlap {b : Nat} {p q : Term n .ptr} {pc pc' : Term n .bool} :
      Emits G A b p → Emits G A b q → ⟨pc, p, byteFp p⟩ ∈ A → Covers G b pc →
      ⟨pc', q, byteFp q⟩ ∈ A → Covers G b pc' → Emits G A b (.unitOverlap p q)
  /-- A value of a dominating block. -/
  | inherit {d b : Nat} {s : PTy} {t : Term n s} : Dom G d b → Emits G A d t → Emits G A b t
  /-- A join at a non-entry block `b`, its arms available in the predecessors
  `preds b`, in order, the last the default. -/
  | join {b : Nat} {s : PTy} (arms : List (Nat × Term n s)) (pl : Nat) (vl : Term n s) :
      b ∈ G.blocks → arms.map Prod.fst ++ [pl] = G.preds b →
      (∀ x ∈ arms, Emits G A x.1 x.2) → Emits G A pl vl → Emits G A b (G.join b arms vl)

theorem Emits.strict0 {G : Guards n} {A : List (Rec n)} {b : Nat} {s : PTy} {t : Term n s}
    (h : strictArgs t = some []) : Emits G A b t :=
  .strict h (fun _ hx => absurd hx List.not_mem_nil)

theorem Emits.strict1 {G : Guards n} {A : List (Rec n)} {b : Nat} {s s₁ : PTy} {t : Term n s}
    {x₁ : Term n s₁} (h : strictArgs t = some [⟨_, x₁⟩]) (h₁ : Emits G A b x₁) : Emits G A b t :=
  .strict h (fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx; exact h₁)

theorem Emits.strict2 {G : Guards n} {A : List (Rec n)} {b : Nat} {s s₁ s₂ : PTy} {t : Term n s}
    {x₁ : Term n s₁} {x₂ : Term n s₂} (h : strictArgs t = some [⟨_, x₁⟩, ⟨_, x₂⟩])
    (h₁ : Emits G A b x₁) (h₂ : Emits G A b x₂) : Emits G A b t :=
  .strict h (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂)

theorem Emits.strict3 {G : Guards n} {A : List (Rec n)} {b : Nat} {s s₁ s₂ s₃ : PTy}
    {t : Term n s} {x₁ : Term n s₁} {x₂ : Term n s₂} {x₃ : Term n s₃}
    (h : strictArgs t = some [⟨_, x₁⟩, ⟨_, x₂⟩, ⟨_, x₃⟩])
    (h₁ : Emits G A b x₁) (h₂ : Emits G A b x₂) (h₃ : Emits G A b x₃) : Emits G A b t :=
  .strict h (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃)

/-- The ite join agrees where `b`'s guard is true and some predecessor's guard
is: an edge that holds selects an arm available in its predecessor; when no
edge of an arm holds, the default's predecessor is the one whose guard holds. -/
theorem agree_join {G : Guards n} {B : Bases} {R : Registry n} {ρ : Environment n} {b : Nat}
    {s : PTy} (hg : (G.g b).eval ρ = true) (pl : Nat) (vl : Term n s)
    (hl : (G.g pl).eval ρ = true → Agree B R ρ vl) :
    ∀ arms : List (Nat × Term n s), (∀ x ∈ arms, (G.g x.1).eval ρ = true → Agree B R ρ x.2) →
      (∃ p ∈ arms.map Prod.fst ++ [pl], (G.g p).eval ρ = true) →
      Agree B R ρ (G.join b arms vl)
  | [], _, ⟨p, hp, hpv⟩ => by
      simp only [List.map_nil, List.nil_append, List.mem_singleton] at hp
      subst hp
      exact hl hpv
  | (p, v) :: arms, harms, ⟨p', hp', hpv⟩ => by
      simp only [Guards.join, Agree]
      refine ⟨(G.edge_free b p).agree B R ρ, ?_⟩
      have hv := harms (p, v) (by simp)
      have hrest := agree_join hg pl vl hl arms (fun x hx => harms x (by simp [hx]))
      by_cases he : (G.edge b p).eval ρ = true
      · simp only [he, ↓reduceIte]
        simp only [Guards.edge, Term.eval, Bool.and_eq_true] at he
        exact hv he.2
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        refine hrest ⟨p', ?_, hpv⟩
        simp only [List.map_cons, List.cons_append, List.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · exact absurd (by simp [Guards.edge, Term.eval, hg, hpv]) he
        · exact hp'

/-- **A value available in a block agrees** where control flow and the
records hold and the block's guard is true. -/
theorem agree_of_emits {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {ρ : Environment n} {b : Nat} {s : PTy} {t : Term n s}
    (hcf : CF G ρ) (hinb : Inb B R A ρ) (hg : (G.g b).eval ρ = true) (h : Emits G A b t) :
    Agree B R ρ t := by
  revert hg
  induction h with
  | strict hs _ ih => exact fun hg => agree_of_strictArgs hs (fun x hx => ih x hx hg)
  | select _ _ hr hpc ihm iha =>
      intro hg
      exact ⟨ihm hg, iha hg, (inObject_iff_on B R ρ _).mpr (hinb _ hr (hpc ρ hcf hg))⟩
  | store _ _ _ hr hpc ihm iha ihv =>
      intro hg
      exact ⟨ihm hg, iha hg, ihv hg, (inObject_iff_on B R ρ _).mpr (hinb _ hr (hpc ρ hcf hg))⟩
  | wselect _ _ hr hpc ihm iha =>
      intro hg
      exact ⟨ihm hg, iha hg, hinb _ hr (hpc ρ hcf hg)⟩
  | wstore _ _ _ hr hpc ihm iha ihv =>
      intro hg
      exact ⟨ihm hg, iha hg, ihv hg, hinb _ hr (hpc ρ hcf hg)⟩
  | mset _ _ _ _ hr hpc ihm ihd ihl ihv =>
      intro hg
      exact ⟨ihm hg, ihd hg, ihl hg, ihv hg, hinb _ hr (hpc ρ hcf hg)⟩
  | mcopy _ _ _ _ _ hr hpc hr' hpc' ihmd ihms ihd ihs ihl =>
      intro hg
      exact ⟨ihmd hg, ihms hg, ihd hg, ihs hg, ihl hg, hinb _ hr (hpc ρ hcf hg),
        hinb _ hr' (hpc' ρ hcf hg)⟩
  | mhavoc _ _ _ _ hr hpc ihm ihh ihd ihl =>
      intro hg
      exact ⟨ihm hg, ihh hg, ihd hg, ihl hg, hinb _ hr (hpc ρ hcf hg)⟩
  | mfill _ _ hr hpc ihm ihd =>
      intro hg
      exact ⟨ihm hg, ihd hg, hinb _ hr (hpc ρ hcf hg)⟩
  | smap _ _ _ hr hpc ihm ihp ihes =>
      intro hg
      exact ⟨ihm hg, ihp hg, agreeEnt_of_entVals _ (fun v hv => ihes v hv hg),
        hinb _ hr (hpc ρ hcf hg)⟩
  | unitOverlap _ _ hr hpc hr' hpc' ihp ihq =>
      intro hg
      exact ⟨ihp hg, ihq hg, (inObject_iff_on B R ρ _).mpr (hinb _ hr (hpc ρ hcf hg)),
        (inObject_iff_on B R ρ _).mpr (hinb _ hr' (hpc' ρ hcf hg))⟩
  | inherit hd _ ih => exact fun hg => ih (hd ρ hcf hg)
  | join arms pl vl hb hpreds _ _ iharms ihl =>
      intro hg
      refine agree_join hg pl vl ihl arms iharms ?_
      rw [hpreds]
      exact hcf.pred hb hg

/-! ## The verification condition -/

/-- **The path condition of a scoped conjunct** in block `b`: access-free,
and wherever control flow holds and it is true, `b`'s guard is true. `b`'s
guard (`Pc.block`), an edge from `b` into a block `d` (a branch condition,
VCGen.cpp:174, OpSem.cpp:1604; `Pc.edge`), and `true` in an entry block whose
guard control flow forces (OpSem.cpp:31-33 under VCGen.cpp:286) are such. -/
def Pc (G : Guards n) (b : Nat) (pc : Term n .bool) : Prop :=
  AccessFree pc ∧ ∀ ρ, CF G ρ → pc.eval ρ = true → (G.g b).eval ρ = true

theorem Pc.block {G : Guards n} (b : Nat) : Pc G b (G.g b) := ⟨G.free b, fun _ _ h => h⟩

theorem Pc.edge {G : Guards n} (d b : Nat) : Pc G b (G.edge d b) :=
  ⟨G.edge_free d b, fun _ _ hv => by
    simp only [Guards.edge, Term.eval, Bool.and_eq_true] at hv
    exact hv.2⟩

/-- **A scoped conjunct** `pc => e` of block `b` (OpSem.cpp:31-36). -/
structure Scoped (n : Nat) where
  pc : Term n .bool
  b : Nat
  e : Term n .bool

/-- The conjunct `pc => e`. -/
def Scoped.term (c : Scoped n) : Term n .bool := .boolImpl c.pc c.e

/-- A scoped conjunct is well formed: its path condition is one of its block
(`Pc`) and its formula is available in its block. -/
def Scoped.WF (G : Guards n) (A : List (Rec n)) (c : Scoped n) : Prop :=
  Pc G c.b c.pc ∧ Emits G A c.b c.e

/-- **A well-formed verification condition**: the conjunction of the sides
`cs` (each a control-flow conjunct or a well-formed scoped conjunct, every
control-flow conjunct among them, in any order) and the negated conjunction of
the well-formed scoped guarantees `gs` (VCGen.cpp:322-326). -/
def WF (G : Guards n) (A : List (Rec n)) (vc : Term n .bool) : Prop :=
  ∃ (cs : List (Term n .bool)) (gs : List (Scoped n)),
    (∀ c ∈ G.cf, c ∈ cs) ∧
    (∀ c ∈ cs, c ∈ G.cf ∨ ∃ k : Scoped n, k.WF G A ∧ c = k.term) ∧
    (∀ k ∈ gs, k.WF G A) ∧
    vc = land (cs ++ [.boolNot (land (gs.map Scoped.term))])

/-- A well-formed scoped conjunct agrees where control flow and the records
hold: where its path condition is false through it, where it is true through
its formula, available in a block whose guard is then true. -/
theorem Scoped.agree {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {ρ : Environment n} {c : Scoped n} (hc : c.WF G A) (hcf : CF G ρ) (hinb : Inb B R A ρ) :
    Agree B R ρ c.term := by
  obtain ⟨⟨hfree, hpc⟩, he⟩ := hc
  have hpa := hfree.agree B R ρ
  cases hv : c.pc.eval ρ
  · exact Or.inr (Or.inl ⟨hpa, hv⟩)
  · exact Or.inl ⟨hpa, agree_of_emits hcf hinb (hpc ρ hcf hv) he⟩

/-- A well-formed VC is true only where control flow holds. -/
theorem WF.cf {G : Guards n} {A : List (Rec n)} {vc : Term n .bool} (hwf : WF G A vc)
    {ρ : Environment n} (hvc : vc.eval ρ = true) : CF G ρ := by
  obtain ⟨cs, gs, hcf, -, -, rfl⟩ := hwf
  exact fun c hc => (eval_land ρ _).mp hvc c (List.mem_append_left _ (hcf c hc))

/-- A well-formed VC agrees where control flow and the records hold (whether
or not it is true). -/
theorem agree_vc_of_cf {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {ρ : Environment n} {vc : Term n .bool} (hwf : WF G A vc) (cf : CF G ρ)
    (hinb : Inb B R A ρ) : Agree B R ρ vc := by
  obtain ⟨cs, gs, -, hcs, hgs, rfl⟩ := hwf
  refine agree_land _ (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · rcases hcs x hx with hx | ⟨k, hk, rfl⟩
    · exact G.cf_agree B R ρ x hx
    · exact Scoped.agree hk cf hinb
  · simp only [List.mem_singleton] at hx
    subst hx
    refine agree_land _ (fun y hy => ?_)
    simp only [List.mem_map] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact Scoped.agree (hgs k hk) cf hinb

/-- **The VC agrees** where it is true and the records hold. -/
theorem agree_vc {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {ρ : Environment n} {vc : Term n .bool} (hwf : WF G A vc) (hvc : vc.eval ρ = true)
    (hinb : Inb B R A ρ) : Agree B R ρ vc :=
  agree_vc_of_cf hwf (hwf.cf hvc) hinb

/-- **The guarded unsat theorem.** On a disjoint layout, a trail from a
well-formed VC, under any premise `P` that the records and the VC imply, to a
term false everywhere refutes the VC under the records. The intended `P` is
the checker's context: the records and the sides of the VC (control flow and
the scoped sides), not the negated guarantees. -/
theorem guarded_unsat_of {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {vc u : Term n .bool} (hdis : LayoutDisjoint B R) (hwf : WF G A vc)
    (P : Environment n → Prop) (hP : ∀ ρ, Inb B R A ρ → vc.eval ρ = true → P ρ)
    (h : Trail B R P vc u)
    (hu : ∀ ρ, u.eval ρ = false) : ¬ ∃ ρ, Inb B R A ρ ∧ vc.eval ρ = true := by
  rintro ⟨ρ, hinb, hvc⟩
  exact trail_unsat hdis h (fun ρ _ => hu ρ)
    ⟨ρ, hP ρ hinb hvc, agree_vc hwf hvc hinb, hvc⟩

/-- **The guarded unsat corollary**, under the records and the VC. Every step
premise may then use the VC itself; when the VC is unsatisfiable under the
records this premise is empty, so a trail under it is evidence only when its
step premises are discharged without the refutation (`guarded_unsat_of`). -/
theorem guarded_unsat {G : Guards n} {A : List (Rec n)} {B : Bases} {R : Registry n}
    {vc u : Term n .bool} (hdis : LayoutDisjoint B R) (hwf : WF G A vc)
    (h : Trail B R (fun ρ => Inb B R A ρ ∧ vc.eval ρ = true) vc u)
    (hu : ∀ ρ, u.eval ρ = false) : ¬ ∃ ρ, Inb B R A ρ ∧ vc.eval ρ = true :=
  guarded_unsat_of hdis hwf _ (fun _ hinb hvc => ⟨hinb, hvc⟩) h hu

/-- The sides of a VC are true where it is. -/
theorem land_append_sides {ρ : Environment n} {cs : List (Term n .bool)} {x : Term n .bool}
    (h : (land (cs ++ [x])).eval ρ = true) : ∀ c ∈ cs, c.eval ρ = true :=
  fun c hc => (eval_land ρ _).mp h c (List.mem_append_left _ hc)

/-- A trail on each conjunct is a trail on the conjunction. -/
theorem Trail.land_pairs {B : Bases} {R : Registry n} {P : Environment n → Prop} :
    ∀ l : List (Term n .bool × Term n .bool), (∀ x ∈ l, Trail B R P x.1 x.2) →
      Trail B R P (land (l.map Prod.fst)) (land (l.map Prod.snd))
  | [], _ => .refl _
  | [x], h => by simpa [land] using h x (by simp)
  | x :: y :: xs, h => by
      have ih := Trail.land_pairs (y :: xs) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact .boolAnd (h x (by simp)) ih

end SeaM.Pointer.Object
