-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Syntax

/-! # An injective numbering of terms

`Term.code` numbers every term by a natural number, injectively across sorts
(`Term.code_inj`): equal numbers are one sort and one term. It plays the role
of the C++ `ENode` id of a hash-consed term, and witnesses that the abstract
"one name, one value" hypotheses of the matcher models (`Names.Sound`,
`KeySound`) are satisfiable. The numbers grow fast (`2^a * (2b + 1)`
pairing); they are not meant to be computed. -/
namespace SeaM.Pointer

/-- An injective pairing of naturals. -/
def natPair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem natPair_inj : ∀ {a b c d : Nat}, natPair a b = natPair c d → a = c ∧ b = d
  | 0, b, 0, d, h => by simp [natPair] at h; omega
  | 0, b, c + 1, d, h => by
    have : 2 ^ (c + 1) * (2 * d + 1) = 2 * (2 ^ c * (2 * d + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, Nat.mul_assoc]
    simp only [natPair, Nat.pow_zero, Nat.one_mul, this] at h
    omega
  | a + 1, b, 0, d, h => by
    have : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    simp only [natPair, Nat.pow_zero, Nat.one_mul, this] at h
    omega
  | a + 1, b, c + 1, d, h => by
    have ha : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hc : 2 ^ (c + 1) * (2 * d + 1) = 2 * (2 ^ c * (2 * d + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, Nat.mul_assoc]
    simp only [natPair, ha, hc] at h
    have := natPair_inj (a := a) (b := b) (c := c) (d := d) (by unfold natPair; omega)
    omega

/-- A list of naturals as one natural, injectively. -/
def natList : List Nat → Nat
  | [] => 0
  | x :: l => natPair x (natList l) + 1

theorem natList_inj : ∀ {l l' : List Nat}, natList l = natList l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natList] at h
  | _ :: _, [], h => by simp [natList] at h
  | x :: l, y :: l', h => by
    simp only [natList, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h'⟩ := natPair_inj h
    rw [natList_inj h']

@[simp] theorem natList_eq_iff {l l' : List Nat} : natList l = natList l' ↔ l = l' :=
  ⟨natList_inj, fun h => h ▸ rfl⟩

/-- An integer as a natural, injectively. -/
def intCode : Int → Nat
  | .ofNat k => 2 * k
  | .negSucc k => 2 * k + 1

@[simp] theorem intCode_eq_iff {a b : Int} : intCode a = intCode b ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp only [intCode] at h <;> first | omega | (congr 1; omega)
  · intro h; rw [h]

/-- A sort as a natural, injectively. -/
def PTy.code : PTy → Nat
  | .bool => 0
  | .ptr => 1
  | .memory => 2
  | .bv b => b + 3

@[simp] theorem PTy.code_eq_iff {s s' : PTy} : s.code = s'.code ↔ s = s' := by
  constructor
  · intro h
    cases s <;> cases s' <;> simp only [PTy.code] at h <;> first | omega | rfl | (congr 1; omega)
  · intro h; rw [h]

/-- A flag as a natural. -/
def IndexFlag.code : IndexFlag → Nat
  | .plain => 0
  | .nusw => 1
  | .nuw => 2

@[simp] theorem IndexFlag.code_eq_iff {f f' : IndexFlag} : f.code = f'.code ↔ f = f' := by
  constructor
  · intro h; cases f <;> cases f' <;> simp_all [IndexFlag.code]
  · intro h; rw [h]

theorem bytes_eq_of_map_toNat : ∀ {l l' : List Byte},
    l.map BitVec.toNat = l'.map BitVec.toNat → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, y :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, bytes_eq_of_map_toNat h.2]

theorem Width.eq_of_bytes {n : Nat} {w w' : Width n} (h : w.bytes = w'.bytes) : w = w' := by
  cases w; cases w'; simp only at h; subst h; rfl

mutual
/-- The number of a term: its constructor, the number of its sort where the
kids do not determine it, its terminals and the numbers of its kids. -/
def Term.code {n : Nat} : {s : PTy} → Term n s → Nat
  | _, .var s name => natList [0, s.code, name]
  | _, .bool b => natList [1, b.toNat]
  | _, .bv (bits := bits) v => natList [2, bits, v.toNat]
  | _, .ite c t e => natList [3, c.code, t.code, e.code]
  | _, .eq a b => natList [4, a.code, b.code]
  | _, .ult a b => natList [5, a.code, b.code]
  | _, .add a b => natList [6, a.code, b.code]
  | _, .sub a b => natList [7, a.code, b.code]
  | _, .mul a b => natList [8, a.code, b.code]
  | _, .extract start len v => natList [9, start, len, v.code]
  | _, .concat a b => natList [10, a.code, b.code]
  | _, .cast (bits' := bits') _ v => natList [11, bits', v.code]
  | _, .addr p => natList [12, p.code]
  | _, .toInt p => natList [13, p.code]
  | _, .toBits p => natList [14, p.code]
  | _, .fromInt v => natList [15, v.code]
  | _, .fromBits v => natList [16, v.code]
  | _, .ptrEq p q => natList [17, p.code, q.code]
  | _, .unitOverlap p q => natList [18, p.code, q.code]
  | _, .diff p q => natList [19, p.code, q.code]
  | _, .index b xs c k f => natList [20, b.code, xs.code, intCode c, intCode k, f.code]
  | _, .offset xs c k => natList [21, xs.code, intCode c, intCode k]
  | _, .constMem v => natList [22, v.code]
  | _, .select m a => natList [23, m.code, a.code]
  | _, .store m a v => natList [24, m.code, a.code, v.code]
  | _, .mset m d l v => natList [25, m.code, d.code, l.code, v.code]
  | _, .mcopy md ms d src l => natList [26, md.code, ms.code, d.code, src.code, l.code]
  | _, .mhavoc m h d l => natList [27, m.code, h.code, d.code, l.code]
  | _, .mfill m d data => natList [60, m.code, d.code, natList (data.map BitVec.toNat)]
  | _, .smap m b es => natList [28, m.code, b.code, es.code]
  | _, .wselect w m a al => natList [29, w.bytes, m.code, a.code, al]
  | _, .wstore w m a v al => natList [30, w.bytes, m.code, a.code, v.code, al]
  | _, .udiv a b => natList [31, a.code, b.code]
  | _, .sdiv a b => natList [32, a.code, b.code]
  | _, .urem a b => natList [33, a.code, b.code]
  | _, .srem a b => natList [34, a.code, b.code]
  | _, .bvAnd a b => natList [35, a.code, b.code]
  | _, .bvOr a b => natList [36, a.code, b.code]
  | _, .bvXor a b => natList [37, a.code, b.code]
  | _, .shl a b => natList [38, a.code, b.code]
  | _, .lshr a b => natList [39, a.code, b.code]
  | _, .ashr a b => natList [40, a.code, b.code]
  | _, .sext k v => natList [41, k, v.code]
  | _, .zext k v => natList [42, k, v.code]
  | _, .ne a b => natList [43, a.code, b.code]
  | _, .ule a b => natList [44, a.code, b.code]
  | _, .ugt a b => natList [45, a.code, b.code]
  | _, .uge a b => natList [46, a.code, b.code]
  | _, .slt a b => natList [47, a.code, b.code]
  | _, .sle a b => natList [48, a.code, b.code]
  | _, .sgt a b => natList [49, a.code, b.code]
  | _, .sge a b => natList [50, a.code, b.code]
  | _, .umulNoOverflow a b => natList [54, a.code, b.code]
  | _, .smulNoOverflow a b => natList [55, a.code, b.code]
  | _, .smulNoUnderflow a b => natList [56, a.code, b.code]
  | _, .boolNot a => natList [51, a.code]
  | _, .boolAnd a b => natList [52, a.code, b.code]
  | _, .boolOr a b => natList [53, a.code, b.code]
  | _, .boolImpl a b => natList [57, a.code, b.code]
  | _, .boolEq a b => natList [58, a.code, b.code]
  | _, .boolNe a b => natList [59, a.code, b.code]
/-- The number of a store map's entries. -/
def Entries.code {n : Nat} : Entries n → Nat
  | .nil => natList [0]
  | .cons off v es => natList [1, intCode off, v.code, es.code]
/-- The number of an index list. -/
def Indices.code {n : Nat} : Indices n → Nat
  | .nil => natList [0]
  | .cons x s xs => natList [1, x.code, intCode s, xs.code]
end

/-- The constructor number of a term: the head of its `code`. -/
def Term.tag {n : Nat} {s : PTy} : Term n s → Nat
  | .var _ _ => 0
  | .bool _ => 1
  | .bv _ => 2
  | .ite _ _ _ => 3
  | .eq _ _ => 4
  | .ult _ _ => 5
  | .add _ _ => 6
  | .sub _ _ => 7
  | .mul _ _ => 8
  | .extract _ _ _ => 9
  | .concat _ _ => 10
  | .cast _ _ => 11
  | .addr _ => 12
  | .toInt _ => 13
  | .toBits _ => 14
  | .fromInt _ => 15
  | .fromBits _ => 16
  | .ptrEq _ _ => 17
  | .unitOverlap _ _ => 18
  | .diff _ _ => 19
  | .index _ _ _ _ _ => 20
  | .offset _ _ _ => 21
  | .constMem _ => 22
  | .select _ _ => 23
  | .store _ _ _ => 24
  | .mset _ _ _ _ => 25
  | .mcopy _ _ _ _ _ => 26
  | .mhavoc _ _ _ _ => 27
  | .mfill _ _ _ => 60
  | .smap _ _ _ => 28
  | .wselect _ _ _ _ => 29
  | .wstore _ _ _ _ _ => 30
  | .udiv _ _ => 31
  | .sdiv _ _ => 32
  | .urem _ _ => 33
  | .srem _ _ => 34
  | .bvAnd _ _ => 35
  | .bvOr _ _ => 36
  | .bvXor _ _ => 37
  | .shl _ _ => 38
  | .lshr _ _ => 39
  | .ashr _ _ => 40
  | .sext _ _ => 41
  | .zext _ _ => 42
  | .ne _ _ => 43
  | .ule _ _ => 44
  | .ugt _ _ => 45
  | .uge _ _ => 46
  | .slt _ _ => 47
  | .sle _ _ => 48
  | .sgt _ _ => 49
  | .sge _ _ => 50
  | .umulNoOverflow _ _ => 54
  | .smulNoOverflow _ _ => 55
  | .smulNoUnderflow _ _ => 56
  | .boolNot _ => 51
  | .boolAnd _ _ => 52
  | .boolOr _ _ => 53
  | .boolImpl _ _ => 57
  | .boolEq _ _ => 58
  | .boolNe _ _ => 59

/-- A term's code starts with its tag. -/
theorem Term.code_tag {n : Nat} {s : PTy} (t : Term n s) :
    ∃ l, t.code = natList (t.tag :: l) := by
  cases t <;> exact ⟨_, rfl⟩

/-- Terms of equal code have equal tags; the injectivity proof below uses it
to dismiss the pairs of distinct constructors without unfolding `code`. -/
theorem Term.tag_eq_of_code_eq {n : Nat} {s s' : PTy} {a : Term n s} {b : Term n s'}
    (h : a.code = b.code) : a.tag = b.tag := by
  obtain ⟨l, hl⟩ := a.code_tag
  obtain ⟨l', hl'⟩ := b.code_tag
  rw [hl, hl'] at h
  exact (List.cons.inj (natList_inj h)).1

/- The proof splits `b` in each of the 61 constructor cases (3721 goals); the
mutual block is one command, and it needs more than the default 200000 heartbeats. -/
set_option maxHeartbeats 400000 in
mutual
/-- **The numbering is injective**: equal numbers are one sort and one term. -/
theorem Term.code_inj {n : Nat} : ∀ {s s' : PTy} (a : Term n s) (b : Term n s'),
    a.code = b.code → s = s' ∧ HEq a b
  | _, _, .var s k, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .rfl⟩
  | _, _, .bool x, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases x <;> rename_i y <;> cases y <;> simp_all [Bool.toNat]
  | _, _, .bv v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨rfl, h⟩ := h
    cases BitVec.eq_of_toNat_eq h; exact ⟨rfl, .rfl⟩
  | _, _, .ite c t e, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i c' t' e'
    obtain ⟨hc, ht, he⟩ := h
    have hc := eq_of_heq (Term.code_inj c c' hc).2
    obtain ⟨rfl, ht⟩ := Term.code_inj t t' ht
    have he := eq_of_heq (Term.code_inj e e' he).2
    subst hc he; cases eq_of_heq ht; exact ⟨rfl, .rfl⟩
  | _, _, .eq x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .ult x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .add x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sub x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .mul x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .extract st len v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i v'
    obtain ⟨rfl, rfl, hv⟩ := h
    obtain ⟨hs, hv⟩ := Term.code_inj v v' hv
    cases hs; cases eq_of_heq hv; exact ⟨rfl, .rfl⟩
  | _, _, .concat x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    obtain ⟨hs', hy⟩ := Term.code_inj y y' hy
    cases hs; cases hs'; cases eq_of_heq hx; cases eq_of_heq hy; exact ⟨rfl, .rfl⟩
  | _, _, .cast hb v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i hb' v'
    obtain ⟨rfl, hv⟩ := h
    obtain ⟨hs, hv⟩ := Term.code_inj v v' hv
    cases hs; cases eq_of_heq hv; exact ⟨rfl, .rfl⟩
  | _, _, .addr p, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .toInt p, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .toBits p, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .fromInt v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj v _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .fromBits v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj v _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .ptrEq p q, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h.1).2; cases eq_of_heq (Term.code_inj q _ h.2).2
    exact ⟨rfl, .rfl⟩
  | _, _, .unitOverlap p q, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h.1).2; cases eq_of_heq (Term.code_inj q _ h.2).2
    exact ⟨rfl, .rfl⟩
  | _, _, .diff p q, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj p _ h.1).2; cases eq_of_heq (Term.code_inj q _ h.2).2
    exact ⟨rfl, .rfl⟩
  | _, _, .index p xs c k f, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hp, hx, rfl, rfl, rfl⟩ := h
    cases eq_of_heq (Term.code_inj p _ hp).2; cases Indices.code_inj xs _ hx
    exact ⟨rfl, .rfl⟩
  | _, _, .offset xs c k, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hx, rfl, rfl⟩ := h
    cases Indices.code_inj xs _ hx
    exact ⟨rfl, .rfl⟩
  | _, _, .constMem v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj v _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .select m a, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj m _ h.1).2; cases eq_of_heq (Term.code_inj a _ h.2).2
    exact ⟨rfl, .rfl⟩
  | _, _, .store m a v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hm, ha, hv⟩ := h
    cases eq_of_heq (Term.code_inj m _ hm).2; cases eq_of_heq (Term.code_inj a _ ha).2
    cases eq_of_heq (Term.code_inj v _ hv).2; exact ⟨rfl, .rfl⟩
  | _, _, .mset m d l v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hm, hd, hl, hv⟩ := h
    cases eq_of_heq (Term.code_inj m _ hm).2; cases eq_of_heq (Term.code_inj d _ hd).2
    cases eq_of_heq (Term.code_inj l _ hl).2; cases eq_of_heq (Term.code_inj v _ hv).2
    exact ⟨rfl, .rfl⟩
  | _, _, .mcopy md ms d src l, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    cases eq_of_heq (Term.code_inj md _ h1).2; cases eq_of_heq (Term.code_inj ms _ h2).2
    cases eq_of_heq (Term.code_inj d _ h3).2; cases eq_of_heq (Term.code_inj src _ h4).2
    cases eq_of_heq (Term.code_inj l _ h5).2; exact ⟨rfl, .rfl⟩
  | _, _, .mhavoc m hv d l, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases eq_of_heq (Term.code_inj m _ h1).2; cases eq_of_heq (Term.code_inj hv _ h2).2
    cases eq_of_heq (Term.code_inj d _ h3).2; cases eq_of_heq (Term.code_inj l _ h4).2
    exact ⟨rfl, .rfl⟩
  | _, _, .mfill m d data, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases eq_of_heq (Term.code_inj m _ h1).2; cases eq_of_heq (Term.code_inj d _ h2).2
    cases bytes_eq_of_map_toNat h3
    exact ⟨rfl, .rfl⟩
  | _, _, .smap m p es, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases eq_of_heq (Term.code_inj m _ h1).2; cases eq_of_heq (Term.code_inj p _ h2).2
    cases Entries.code_inj es _ h3; exact ⟨rfl, .rfl⟩
  | _, _, .wselect w m a al, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hw, h1, h2, rfl⟩ := h
    cases Width.eq_of_bytes hw
    cases eq_of_heq (Term.code_inj m _ h1).2; cases eq_of_heq (Term.code_inj a _ h2).2
    exact ⟨rfl, .rfl⟩
  | _, _, .wstore w m a v al, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    obtain ⟨hw, h1, h2, h3, rfl⟩ := h
    cases Width.eq_of_bytes hw
    cases eq_of_heq (Term.code_inj m _ h1).2; cases eq_of_heq (Term.code_inj a _ h2).2
    cases eq_of_heq (Term.code_inj v _ h3).2; exact ⟨rfl, .rfl⟩
  | _, _, .udiv x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sdiv x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .urem x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .srem x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .bvAnd x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .bvOr x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .bvXor x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .shl x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .lshr x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .ashr x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sext k v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i v'
    obtain ⟨rfl, hv⟩ := h
    obtain ⟨hs, hv⟩ := Term.code_inj v v' hv
    cases hs; cases eq_of_heq hv; exact ⟨rfl, .rfl⟩
  | _, _, .zext k v, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i v'
    obtain ⟨rfl, hv⟩ := h
    obtain ⟨hs, hv⟩ := Term.code_inj v v' hv
    cases hs; cases eq_of_heq hv; exact ⟨rfl, .rfl⟩
  | _, _, .ne x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .ule x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .ugt x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .uge x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .slt x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sle x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sgt x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .sge x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .umulNoOverflow x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .smulNoOverflow x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .smulNoUnderflow x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolNot x, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    cases eq_of_heq (Term.code_inj x _ h).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolAnd x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolOr x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolImpl x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolEq x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
  | _, _, .boolNe x y, b, h => by
    have htag := Term.tag_eq_of_code_eq h
    cases b <;> (try exact absurd htag (Nat.ne_of_beq_eq_false rfl)) <;> simp [Term.code] at h
    rename_i x' y'
    obtain ⟨hx, hy⟩ := h
    obtain ⟨hs, hx⟩ := Term.code_inj x x' hx
    cases hs; cases eq_of_heq hx; cases eq_of_heq (Term.code_inj y y' hy).2; exact ⟨rfl, .rfl⟩
theorem Entries.code_inj {n : Nat} : ∀ (a b : Entries n), a.code = b.code → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => by simp [Entries.code] at h
  | .cons .., .nil, h => by simp [Entries.code] at h
  | .cons off v es, .cons off' v' es', h => by
    simp [Entries.code] at h
    obtain ⟨rfl, hv, he⟩ := h
    cases eq_of_heq (Term.code_inj v v' hv).2; cases Entries.code_inj es es' he; rfl
theorem Indices.code_inj {n : Nat} : ∀ (a b : Indices n), a.code = b.code → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => by simp [Indices.code] at h
  | .cons .., .nil, h => by simp [Indices.code] at h
  | .cons x s xs, .cons x' s' xs', h => by
    simp [Indices.code] at h
    obtain ⟨hx, rfl, he⟩ := h
    cases eq_of_heq (Term.code_inj x x' hx).2; cases Indices.code_inj xs xs' he; rfl
end

end SeaM.Pointer
