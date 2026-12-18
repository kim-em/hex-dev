/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Formula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
`Formula.simplify` is an equivalence (`holds_simplify`) and preserves arity
(`valid_simplify`).
-/

namespace Hex.VirtualSubst

open Hex.RealFormula MvPoly.Kernel

namespace SignSet

/-- The condition on a real value. -/
def Holds (s : SignSet) (x : ℝ) : Prop :=
  (s.neg = true ∧ x < 0) ∨ (s.zero = true ∧ x = 0) ∨ (s.pos = true ∧ 0 < x)

theorem holds_of_neg (s : SignSet) {x : ℝ} (h : x < 0) : s.Holds x ↔ s.neg = true := by
  simp [Holds, h, h.ne, not_lt.mpr h.le]

theorem holds_zero (s : SignSet) : s.Holds 0 ↔ s.zero = true := by
  simp [Holds]

theorem holds_of_pos (s : SignSet) {x : ℝ} (h : 0 < x) : s.Holds x ↔ s.pos = true := by
  simp [Holds, h, h.ne', not_lt.mpr h.le]

/-- Reduce a statement about `Holds` at `x` to the three sign cases. -/
theorem cases (P : Prop) (x : ℝ) (hneg : x < 0 → P) (hzero : x = 0 → P) (hpos : 0 < x → P) :
    P := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact hneg h
  · exact hzero h
  · exact hpos h

theorem holds_inter (s t : SignSet) (x : ℝ) : (s.inter t).Holds x ↔ s.Holds x ∧ t.Holds x := by
  apply cases _ x
  · intro h; simp [holds_of_neg _ h, inter]
  · intro h; subst h; simp [holds_zero, inter]
  · intro h; simp [holds_of_pos _ h, inter]

theorem holds_union (s t : SignSet) (x : ℝ) : (s.union t).Holds x ↔ s.Holds x ∨ t.Holds x := by
  apply cases _ x
  · intro h; simp [holds_of_neg _ h, union]
  · intro h; subst h; simp [holds_zero, union]
  · intro h; simp [holds_of_pos _ h, union]

theorem holds_compl (s : SignSet) (x : ℝ) : s.compl.Holds x ↔ ¬ s.Holds x := by
  apply cases _ x
  · intro h; simp [holds_of_neg _ h, compl]
  · intro h; subst h; simp [holds_zero, compl]
  · intro h; simp [holds_of_pos _ h, compl]

theorem holds_flip (s : SignSet) (x : ℝ) : s.flip.Holds (-x) ↔ s.Holds x := by
  apply cases _ x
  · intro h; simp [holds_of_neg _ h, holds_of_pos _ (neg_pos.mpr h), flip]
  · intro h; subst h; simp [holds_zero, flip]
  · intro h; simp [holds_of_pos _ h, holds_of_neg _ (neg_neg_iff_pos.mpr h), flip]

theorem holds_mul_pos (s : SignSet) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    s.Holds (k * x) ↔ s.Holds x := by
  apply cases _ x
  · intro h; rw [holds_of_neg _ h, holds_of_neg _ (mul_neg_of_pos_of_neg hk h)]
  · intro h; subst h; simp
  · intro h; rw [holds_of_pos _ h, holds_of_pos _ (mul_pos hk h)]

theorem holds_ofCmp (c : Cmp) (x : ℝ) : (ofCmp c).Holds x ↔ c.toProp x := by
  apply cases _ x
  · intro h
    rw [holds_of_neg _ h]
    cases c <;> simp [ofCmp, Cmp.toProp, h, h.ne, h.le, not_lt.mpr h.le]
  · intro h; subst h; rw [holds_zero]; cases c <;> simp [ofCmp, Cmp.toProp]
  · intro h
    rw [holds_of_pos _ h]
    cases c <;> simp [ofCmp, Cmp.toProp, h, h.ne', h.le, not_lt.mpr h.le]

theorem test_iff (s : SignSet) (v : Int) : s.test v = true ↔ s.Holds (v : ℝ) := by
  unfold test
  split_ifs with h1 h2
  · rw [holds_of_neg _ (by exact_mod_cast h1)]
  · subst h2; simp [holds_zero]
  · rw [holds_of_pos _ (by exact_mod_cast (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)))]

theorem holds_atom (l : List ℝ) (s : SignSet) (p : ListPoly) :
    holds l (s.atom p) ↔ s.Holds (ev l p) := by
  obtain ⟨a, b, c⟩ := s
  apply cases _ (ev l p)
  · intro h
    rw [holds_of_neg _ h]
    cases a <;> cases b <;> cases c <;>
      simp [atom, holds, Cmp.toProp, h, h.ne, h.le, not_lt.mpr h.le]
  · intro h
    rw [h, holds_zero]
    cases a <;> cases b <;> cases c <;> simp [atom, holds, Cmp.toProp, h]
  · intro h
    rw [holds_of_pos _ h]
    cases a <;> cases b <;> cases c <;>
      simp [atom, holds, Cmp.toProp, h, h.ne', h.le, not_lt.mpr h.le]

theorem valid_atom {n : Nat} (s : SignSet) {p : ListPoly} (hp : ∀ t ∈ p, t.1.length = n) :
    (s.atom p).Valid n := by
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;> trivial

end SignSet

theorem valid_mkNot {n : Nat} {p : Formula} (hp : p.Valid n) : (mkNot p).Valid n := by
  unfold mkNot; split <;> trivial

theorem valid_mkAnd {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (mkAnd p q).Valid n := by
  unfold mkAnd; split <;> trivial

theorem valid_mkOr {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (mkOr p q).Valid n := by
  unfold mkOr; split <;> trivial

theorem valid_mkIff {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (mkIff p q).Valid n := by
  unfold mkIff; split <;> first | exact valid_mkNot ‹_› | trivial

theorem valid_expandIff {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (Formula.expandIff mkNot mkAnd mkOr p q).Valid n :=
  valid_mkAnd (valid_mkOr (valid_mkNot hp) hq) (valid_mkOr (valid_mkNot hq) hp)

namespace Simplify

/-! # Atoms -/

theorem content_dvd : ∀ {p : ListPoly}, ∀ t ∈ p, ((content p : Nat) : Int) ∣ t.2
  | [], t, ht => by simp at ht
  | u :: us, t, ht => by
    simp only [content, List.foldr_cons] at *
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (content_dvd t ht)

theorem ev_divCoeffs (l : List ℝ) {g : Nat} :
    ∀ {p : ListPoly}, (∀ t ∈ p, (g : Int) ∣ t.2) →
      ev l p = g * ev l (mapCoeffs (fun c => c / (g : Int)) p)
  | [], _ => by simp [mapCoeffs]
  | t :: ts, h => by
    have ht : (g : Int) ∣ t.2 := h t (List.mem_cons_self ..)
    have ih := ev_divCoeffs l (p := ts) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hmul : ((t.2 : Int) : ℝ) = (g : ℝ) * ((t.2 / (g : Int) : Int) : ℝ) := by
      have := Int.mul_ediv_cancel' ht
      exact_mod_cast this.symm
    simp only [mapCoeffs]
    split
    · rename_i hz
      rw [ev_cons, ih, hmul, hz]
      simp
    · rw [ev_cons, ev_cons, ih, hmul]
      ring

/-- The primitive representative scales the value by a positive constant,
negated when the leading coefficient was negative. -/
theorem ev_orient (l : List ℝ) (q : ListPoly) :
    (if (orient q).2 then -ev l (orient q).1 else ev l (orient q).1) = ev l q := by
  unfold orient
  cases q with
  | nil => rfl
  | cons t ts =>
    dsimp only
    split <;> simp [ev_neg]

theorem canonical_orient {n : Nat} {q : ListPoly} (hq : Canonical n q) :
    Canonical n (orient q).1 := by
  unfold orient
  cases q with
  | nil => exact hq
  | cons t ts =>
    dsimp only
    split
    · exact neg_canonical hq
    · exact hq

theorem ev_primitive (l : List ℝ) (p : ListPoly) :
    ∃ k : ℝ, 0 < k ∧
      ev l p = k * (if (primitive p).2 then -ev l (primitive p).1 else ev l (primitive p).1) := by
  have hq : ∃ k : ℝ, 0 < k ∧ ev l p = k * ev l (if content p ≤ 1 then p
      else mapCoeffs (fun c => c / (content p : Int)) p) := by
    by_cases hg : content p ≤ 1
    · exact ⟨1, one_pos, by simp [hg]⟩
    · refine ⟨content p, by exact_mod_cast (show 0 < content p by omega), ?_⟩
      simp only [hg, ite_false]
      exact ev_divCoeffs l content_dvd
  obtain ⟨k, hk, he⟩ := hq
  refine ⟨k, hk, ?_⟩
  unfold primitive
  dsimp only
  rw [ev_orient, he]

theorem holds_literal (l : List ℝ) (p : ListPoly) (s : SignSet) :
    holds l (literal p s) ↔ s.Holds (ev l p) := by
  unfold literal
  dsimp only
  rw [← ev_normalize l p]
  split
  · rename_i v hv
    rw [ev_constVal hv, ← SignSet.test_iff]
    split <;> simp_all [holds]
  · obtain ⟨k, hk, he⟩ := ev_primitive l (normalize p)
    rw [he, SignSet.holds_mul_pos _ hk]
    cases hneg : (primitive (normalize p)).2
    · simp only [Bool.false_eq_true, ↓reduceIte, SignSet.holds_atom]
    · simp only [↓reduceIte, SignSet.holds_atom]
      have := SignSet.holds_flip s (-ev l (primitive (normalize p)).1)
      rwa [neg_neg] at this

theorem valid_literal {n : Nat} {p : ListPoly} (hp : ∀ t ∈ p, t.1.length = n) (s : SignSet) :
    (literal p s).Valid n := by
  unfold literal
  dsimp only
  have hc := normalize_canonical (κ := Int) hp
  split
  · split <;> trivial
  · have hq : Canonical n (primitive (normalize p)).1 := by
      unfold primitive
      dsimp only
      apply canonical_orient
      split
      · exact hc
      · exact mapCoeffs_canonical _ hc
    split <;> exact SignSet.valid_atom _ hq.1

/-! # Chains -/

/-- A conjunction (`conj`) or disjunction of propositions over a list. -/
def Sem (conj : Bool) (P : α → Prop) (xs : List α) : Prop :=
  if conj then ∀ x ∈ xs, P x else ∃ x ∈ xs, P x

/-- The binary connective. -/
def Op (conj : Bool) (a b : Prop) : Prop := if conj then a ∧ b else a ∨ b

@[simp] theorem sem_nil (conj : Bool) (P : α → Prop) :
    Sem conj P [] ↔ (if conj then True else False) := by
  cases conj <;> simp [Sem]

@[simp] theorem sem_cons (conj : Bool) (P : α → Prop) (x : α) (xs : List α) :
    Sem conj P (x :: xs) ↔ Op conj (P x) (Sem conj P xs) := by
  cases conj <;> simp [Sem, Op]

theorem sem_append (conj : Bool) (P : α → Prop) (xs ys : List α) :
    Sem conj P (xs ++ ys) ↔ Op conj (Sem conj P xs) (Sem conj P ys) := by
  cases conj <;> simp [Sem, Op, or_and_right, exists_or, or_imp, forall_and]

theorem sem_map (conj : Bool) (P : β → Prop) (f : α → β) (xs : List α) :
    Sem conj P (xs.map f) ↔ Sem conj (P ∘ f) xs := by
  cases conj <;> simp [Sem]

theorem sem_reverse (conj : Bool) (P : α → Prop) (xs : List α) :
    Sem conj P xs.reverse ↔ Sem conj P xs := by
  cases conj <;> simp [Sem]

theorem sem_congr (conj : Bool) {P Q : α → Prop} (xs : List α) (h : ∀ x ∈ xs, P x ↔ Q x) :
    Sem conj P xs ↔ Sem conj Q xs := by
  cases conj
  · simp only [Sem, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, (h x hx).mp hp⟩, fun ⟨x, hx, hq⟩ => ⟨x, hx, (h x hx).mpr hq⟩⟩
  · simp only [Sem, ↓reduceIte]
    exact ⟨fun hp x hx => (h x hx).mp (hp x hx), fun hq x hx => (h x hx).mpr (hq x hx)⟩

theorem op_congr (conj : Bool) {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') :
    Op conj a b ↔ Op conj a' b' := by
  rw [ha, hb]

/-- The value of a formula read with polarity. -/
def Lit (l : List ℝ) (c : Bool × Formula) : Prop := if c.1 then holds l c.2 else ¬ holds l c.2

theorem sem_chain (l : List ℝ) (conj : Bool) :
    ∀ (pos : Bool) (φ : Formula) (acc : List (Bool × Formula)),
      Sem conj (Lit l) (chain conj pos φ acc) ↔ Op conj (Lit l (pos, φ)) (Sem conj (Lit l) acc)
  | pos, .and p q, acc => by
    unfold chain
    split
    · rename_i h
      rw [sem_chain l conj pos p, sem_chain l conj pos q]
      have h' : pos = conj := by simpa using h
      subst h'
      cases pos <;> simp only [Op, Lit, holds, Bool.false_eq_true, ↓reduceIte] <;> tauto
    · rw [sem_cons]
  | pos, .or p q, acc => by
    unfold chain
    split
    · rename_i h
      rw [sem_chain l conj pos p, sem_chain l conj pos q]
      have h' : pos = !conj := by cases pos <;> cases conj <;> simp_all
      subst h'
      cases conj <;> simp only [Op, Lit, holds, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] <;> tauto
    · rw [sem_cons]
  | pos, .not p, acc => by
    unfold chain
    rw [sem_chain l conj (!pos) p]
    cases pos <;> simp [Lit, holds]
  | pos, .atom _ _, acc | pos, .tt, acc | pos, .ff, acc | pos, .iff _ _, acc => by
    unfold chain; rw [sem_cons]

theorem valid_chain {n : Nat} (conj : Bool) :
    ∀ (pos : Bool) (φ : Formula) (acc : List (Bool × Formula)),
      (∀ c ∈ chain conj pos φ acc, c.2.Valid n) ↔ φ.Valid n ∧ ∀ c ∈ acc, c.2.Valid n
  | pos, .and p q, acc => by
    unfold chain
    split
    · rw [valid_chain conj pos p, valid_chain conj pos q]
      simp only [Kernel.Body.Valid]; tauto
    · simp
  | pos, .or p q, acc => by
    unfold chain
    split
    · rw [valid_chain conj pos p, valid_chain conj pos q]
      simp only [Kernel.Body.Valid]; tauto
    · simp
  | pos, .not p, acc => by
    unfold chain
    rw [valid_chain conj (!pos) p]
    rfl
  | pos, .atom _ _, acc | pos, .tt, acc | pos, .ff, acc | pos, .iff _ _, acc => by
    unfold chain; simp

theorem sem_parts (l : List ℝ) (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula),
      Sem conj (holds l) (parts conj φ acc) ↔ Op conj (holds l φ) (Sem conj (holds l) acc)
  | .and p q, acc => by
    unfold parts
    split
    · rename_i h
      subst h
      rw [sem_parts l true p, sem_parts l true q]
      simp only [Op, holds, ↓reduceIte]; tauto
    · rw [sem_cons]
  | .or p q, acc => by
    unfold parts
    split
    · rename_i h
      have h' : conj = false := by simpa using h
      subst h'
      rw [sem_parts l false p, sem_parts l false q]
      simp only [Op, holds, Bool.false_eq_true, ↓reduceIte]; tauto
    · rw [sem_cons]
  | .not _, acc | .atom _ _, acc | .tt, acc | .ff, acc | .iff _ _, acc => by
    unfold parts; rw [sem_cons]

theorem valid_parts {n : Nat} (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula),
      (∀ c ∈ parts conj φ acc, c.Valid n) ↔ φ.Valid n ∧ ∀ c ∈ acc, c.Valid n
  | .and p q, acc => by
    unfold parts
    split
    · rw [valid_parts conj p, valid_parts conj q]
      simp only [Kernel.Body.Valid]; tauto
    · simp
  | .or p q, acc => by
    unfold parts
    split
    · rw [valid_parts conj p, valid_parts conj q]
      simp only [Kernel.Body.Valid]; tauto
    · simp
  | .not _, acc | .atom _ _, acc | .tt, acc | .ff, acc | .iff _ _, acc => by
    unfold parts; simp

/-! # Combining a chain -/

theorem eq_of_cmpExps : ∀ {a b : List Nat}, ListPoly.cmpExps a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ListPoly.cmpExps] at h
  | x :: xs, y :: ys, h => by
    unfold ListPoly.cmpExps at h
    split at h
    · rename_i hc
      rw [compare_eq_iff_eq] at hc
      rw [hc, eq_of_cmpExps h]
    · exact absurd h ‹_›

theorem eq_of_cmp : ∀ {p q : ListPoly}, ListPoly.cmp p q = .eq → p = q
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ListPoly.cmp] at h
  | s :: ss, t :: ts, h => by
    unfold ListPoly.cmp at h
    split at h
    · rename_i he
      split at h
      · rename_i hc
        rw [compare_eq_iff_eq] at hc
        rw [Prod.ext (eq_of_cmpExps he) hc, eq_of_cmp h]
      · exact absurd h ‹_›
    · exact absurd h ‹_›

/-- The value of a list of literal-table entries. -/
def LitSem (l : List ℝ) (conj : Bool) (es : List (Nat × ListPoly × SignSet)) : Prop :=
  Sem conj (fun e => e.2.2.Holds (ev l e.2.1)) es

/-- The table's value. -/
def Lits.sem (l : List ℝ) (conj : Bool) : Lits → Prop
  | .leaf => if conj then True else False
  | .node a _ p s b => Op conj (a.sem l conj) (Op conj (s.Holds (ev l p)) (b.sem l conj))

theorem litSem_toList (l : List ℝ) (conj : Bool) :
    ∀ (t : Lits) (acc : List (Nat × ListPoly × SignSet)),
      LitSem l conj (t.toList acc) ↔ Op conj (t.sem l conj) (LitSem l conj acc)
  | .leaf, acc => by cases conj <;> simp [Lits.toList, Lits.sem, Op]
  | .node a i p s b, acc => by
    simp only [Lits.toList, Lits.sem]
    rw [litSem_toList l conj a, LitSem, sem_cons, ← LitSem, litSem_toList l conj b]
    cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto

theorem Lits.sem_add (l : List ℝ) (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ t : Lits, (t.add conj i p s).sem l conj ↔ Op conj (s.Holds (ev l p)) (t.sem l conj)
  | .leaf => by cases conj <;> simp [Lits.add, Lits.sem, Op]
  | .node a j q t b => by
    unfold Lits.add
    split
    · simp only [Lits.sem]
      rw [sem_add l conj i p s a]
      cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto
    · simp only [Lits.sem]
      rw [sem_add l conj i p s b]
      cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto
    · rename_i h
      have h := eq_of_cmp h
      subst h
      simp only [Lits.sem]
      cases conj <;>
        simp only [Op, SignSet.holds_inter, SignSet.holds_union, Bool.false_eq_true,
          ↓reduceIte] <;> tauto

theorem perm_insertAt (e : Nat × ListPoly × SignSet) :
    ∀ es : List (Nat × ListPoly × SignSet), (insertAt e es).Perm (e :: es)
  | [] => .refl _
  | f :: fs => by
    unfold insertAt
    split
    · exact .refl _
    · exact ((perm_insertAt e fs).cons f).trans (.swap e f fs)

theorem perm_byPosition :
    ∀ es : List (Nat × ListPoly × SignSet), (byPosition es).Perm es
  | [] => .refl _
  | e :: es => (perm_insertAt e _).trans ((perm_byPosition es).cons e)

theorem sem_perm (conj : Bool) (P : α → Prop) {xs ys : List α} (h : xs.Perm ys) :
    Sem conj P xs ↔ Sem conj P ys := by
  cases conj <;> simp only [Sem, Bool.false_eq_true, ↓reduceIte, h.mem_iff]

/-- Every polynomial of the table satisfies `P`. -/
def Lits.All (P : ListPoly → Prop) : Lits → Prop
  | .leaf => True
  | .node a _ p _ b => a.All P ∧ P p ∧ b.All P

theorem Lits.all_add {P : ListPoly → Prop} (conj : Bool) (i : Nat) {p : ListPoly} (hp : P p)
    (s : SignSet) : ∀ {t : Lits}, t.All P → (t.add conj i p s).All P
  | .leaf, _ => ⟨trivial, hp, trivial⟩
  | .node a j q t b, ⟨ha, hq, hb⟩ => by
    unfold Lits.add
    split
    · exact ⟨all_add conj i hp s ha, hq, hb⟩
    · exact ⟨ha, hq, all_add conj i hp s hb⟩
    · exact ⟨ha, hq, hb⟩

theorem Lits.all_toList {P : ListPoly → Prop} :
    ∀ {t : Lits} {acc : List (Nat × ListPoly × SignSet)}, t.All P → (∀ e ∈ acc, P e.2.1) →
      ∀ e ∈ t.toList acc, P e.2.1
  | .leaf, _, _, h => h
  | .node a i p s b, _, ⟨ha, hp, hb⟩, h => by
    simp only [Lits.toList]
    refine all_toList ha ?_
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact all_toList hb h e he

theorem sem_insert (l : List ℝ) (conj : Bool) (φ : Formula) (others : List Formula) :
    Sem conj (holds l) (if others.any (· == φ) then others else φ :: others) ↔
      Op conj (holds l φ) (Sem conj (holds l) others) := by
  split
  · rename_i h
    obtain ⟨ψ, hψ, he⟩ := List.any_eq_true.mp h
    have he : ψ = φ := eq_of_beq he
    subst he
    cases conj
    · simp only [Sem, Op, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inr, fun h => h.elim (fun h => ⟨ψ, hψ, h⟩) id⟩
    · simp only [Sem, Op, ↓reduceIte]
      exact ⟨fun h => ⟨h ψ hψ, h⟩, And.right⟩
  · rw [sem_cons]

theorem valid_insert {n : Nat} {φ : Formula} (hφ : φ.Valid n) {others : List Formula}
    (ho : ∀ c ∈ others, c.Valid n) :
    ∀ c ∈ (if others.any (· == φ) then others else φ :: others), c.Valid n := by
  split
  · exact ho
  · intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact hφ
    · exact ho c h

theorem sem_collect (l : List ℝ) (conj : Bool) :
    ∀ (i : Nat) (cs : List Formula) (lits : Lits) (others : List Formula),
      Op conj ((collect conj i cs lits others).1.sem l conj)
          (Sem conj (holds l) (collect conj i cs lits others).2) ↔
        Op conj (Sem conj (holds l) cs) (Op conj (lits.sem l conj) (Sem conj (holds l) others))
  | _, [], lits, others => by
    cases conj <;> simp only [collect, Op, sem_nil, Bool.false_eq_true, ↓reduceIte] <;> tauto
  | i, .atom p c :: cs, lits, others => by
    simp only [collect]
    rw [sem_collect l conj (i + 1) cs, Lits.sem_add, sem_cons, holds, ← SignSet.holds_ofCmp]
    cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto
  | i, .tt :: cs, lits, others | i, .ff :: cs, lits, others | i, .not _ :: cs, lits, others
  | i, .and _ _ :: cs, lits, others | i, .or _ _ :: cs, lits, others
  | i, .iff _ _ :: cs, lits, others => by
    simp only [collect]
    rw [sem_collect l conj (i + 1) cs, sem_cons, sem_insert]
    cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto

theorem valid_collect {n : Nat} (conj : Bool) :
    ∀ {i : Nat} {cs : List Formula} {lits : Lits} {others : List Formula},
      (∀ c ∈ cs, c.Valid n) → lits.All (fun p => ∀ t ∈ p, t.1.length = n) →
        (∀ c ∈ others, c.Valid n) →
          (collect conj i cs lits others).1.All (fun p => ∀ t ∈ p, t.1.length = n) ∧
            ∀ c ∈ (collect conj i cs lits others).2, c.Valid n
  | _, [], _, _, _, hl, ho => ⟨hl, ho⟩
  | i, .atom p c :: cs, lits, others, hc, hl, ho => by
    simp only [collect]
    exact valid_collect conj (fun c' h => hc c' (List.mem_cons_of_mem _ h))
      (Lits.all_add conj i (hc _ (List.mem_cons_self ..)) _ hl) ho
  | i, .tt :: cs, lits, others, hc, hl, ho | i, .ff :: cs, lits, others, hc, hl, ho
  | i, .not _ :: cs, lits, others, hc, hl, ho | i, .and _ _ :: cs, lits, others, hc, hl, ho
  | i, .or _ _ :: cs, lits, others, hc, hl, ho | i, .iff _ _ :: cs, lits, others, hc, hl, ho => by
    simp only [collect]
    exact valid_collect conj (fun c' h => hc c' (List.mem_cons_of_mem _ h)) hl
      (valid_insert (hc _ (List.mem_cons_self ..)) ho)

theorem holds_join (l : List ℝ) (conj : Bool) :
    ∀ fs : List Formula, holds l (join conj fs) ↔ Sem conj (holds l) fs
  | [] => by cases conj <;> simp [join, holds]
  | [φ] => by cases conj <;> simp [join, Op]
  | φ :: ψ :: fs => by
    have ih := holds_join l conj (ψ :: fs)
    unfold join
    rw [sem_cons]
    cases conj
    · simp only [Bool.false_eq_true, ↓reduceIte, holds_mkOr, ih, Op]
    · simp only [↓reduceIte, holds_mkAnd, ih, Op]

theorem valid_join {n : Nat} (conj : Bool) :
    ∀ {fs : List Formula}, (∀ f ∈ fs, f.Valid n) → (join conj fs).Valid n
  | [], _ => by cases conj <;> trivial
  | [φ], h => by simpa [join] using h
  | φ :: ψ :: fs, h => by
    have ih := valid_join conj (fs := ψ :: fs) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    unfold join
    split
    · exact valid_mkAnd (h φ (List.mem_cons_self ..)) ih
    · exact valid_mkOr (h φ (List.mem_cons_self ..)) ih

theorem holds_combine (l : List ℝ) (conj : Bool) (cs : List Formula) :
    holds l (combine conj cs) ↔ Sem conj (holds l) cs := by
  rw [combine_eq_combineLits]
  unfold combineLits
  dsimp only
  rw [holds_join, sem_append, sem_map, sem_reverse]
  have hs := sem_collect l conj 0 cs .leaf []
  have hlit : Sem conj (holds l ∘ fun e : Nat × ListPoly × SignSet => e.2.2.atom e.2.1)
      (byPosition ((collect conj 0 cs .leaf []).1.toList [])) ↔
        (collect conj 0 cs .leaf []).1.sem l conj := by
    rw [sem_perm conj _ (perm_byPosition _),
      sem_congr conj _ fun e _ => SignSet.holds_atom l e.2.2 e.2.1]
    have := litSem_toList l conj (collect conj 0 cs .leaf []).1 []
    unfold LitSem at this
    rw [this]
    cases conj <;> simp [Op, Sem]
  rw [hlit, hs]
  cases conj <;> simp [Op, Lits.sem]

theorem valid_combine {n : Nat} (conj : Bool) {cs : List Formula} (h : ∀ c ∈ cs, c.Valid n) :
    (combine conj cs).Valid n := by
  rw [combine_eq_combineLits]
  unfold combineLits
  dsimp only
  obtain ⟨hl, ho⟩ := valid_collect conj (i := 0) (lits := .leaf) (others := []) h trivial
    (by simp)
  apply valid_join
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact SignSet.valid_atom _
      (Lits.all_toList hl (by simp) e ((perm_byPosition _).mem_iff.mp he))
  · exact ho f (List.mem_reverse.mp hf)

/-! # The simplifier -/

theorem sem_foldr (l : List ℝ) (conj : Bool) (f : Bool → Formula → Formula)
    (hf : ∀ pos φ, holds l (f pos φ) ↔ Lit l (pos, φ)) :
    ∀ cs : List (Bool × Formula),
      Sem conj (holds l) (cs.foldr (fun c acc => parts conj (f c.1 c.2) acc) []) ↔
        Sem conj (Lit l) cs
  | [] => by simp
  | c :: cs => by
    rw [List.foldr_cons, sem_parts, sem_foldr l conj f hf cs, sem_cons, hf]

theorem valid_foldr {n : Nat} (conj : Bool) (f : Bool → Formula → Formula)
    (hf : ∀ pos φ, φ.Valid n → (f pos φ).Valid n) :
    ∀ {cs : List (Bool × Formula)}, (∀ c ∈ cs, c.2.Valid n) →
      ∀ c ∈ cs.foldr (fun c acc => parts conj (f c.1 c.2) acc) [], c.Valid n
  | [], _ => by simp
  | c :: cs, h => by
    rw [List.foldr_cons, valid_parts]
    exact ⟨hf _ _ (h c (List.mem_cons_self ..)),
      valid_foldr conj f hf (fun c' h' => h c' (List.mem_cons_of_mem _ h'))⟩

theorem holds_neg (l : List ℝ) : ∀ φ : Formula, holds l (neg φ) ↔ ¬holds l φ
  | .atom p c => by simp [neg, holds, Cmp.complement_correct]
  | .tt => by simp [neg, holds]
  | .ff => by simp [neg, holds]
  | .not p => by simp [neg, holds]
  | .and p q => by simp only [neg, holds, holds_neg l p, holds_neg l q]; tauto
  | .or p q => by simp only [neg, holds, holds_neg l p, holds_neg l q]; tauto
  | .iff p q => by simp only [neg, holds, holds_neg l q]; tauto

theorem valid_neg {n : Nat} : ∀ {φ : Formula}, φ.Valid n → (neg φ).Valid n
  | .atom _ _, h => h
  | .tt, _ | .ff, _ => trivial
  | .not _, h => h
  | .and _ _, h | .or _ _, h => ⟨valid_neg h.1, valid_neg h.2⟩
  | .iff _ _, h => ⟨h.1, valid_neg h.2⟩

theorem holds_pair (l : List ℝ) (conj : Bool) (a b : Formula) :
    holds l (pair conj a b) ↔ Op conj (holds l a) (holds l b) := by
  rw [pair, holds_combine, sem_parts, sem_parts]
  cases conj <;> simp [Op]

theorem valid_pair {n : Nat} (conj : Bool) {a b : Formula} (ha : a.Valid n) (hb : b.Valid n) :
    (pair conj a b).Valid n :=
  valid_combine conj ((valid_parts conj a _).mpr ⟨ha, (valid_parts conj b []).mpr ⟨hb, by simp⟩⟩)

theorem holds_expansion (l : List ℝ) (dnf : Bool) (a b : Formula) :
    holds l (expansion dnf a b) ↔ (holds l a ↔ holds l b) := by
  cases dnf <;>
    simp only [expansion, Bool.cond_true, Bool.cond_false, holds_pair, holds_neg, Op,
      Bool.false_eq_true, ↓reduceIte] <;> tauto

theorem valid_expansion {n : Nat} (dnf : Bool) {a b : Formula} (ha : a.Valid n) (hb : b.Valid n) :
    (expansion dnf a b).Valid n := by
  cases dnf
  · exact valid_pair _ (valid_pair _ (valid_neg ha) hb) (valid_pair _ (valid_neg hb) ha)
  · exact valid_pair _ (valid_pair _ ha hb) (valid_pair _ (valid_neg ha) (valid_neg hb))

theorem holds_expand (l : List ℝ) (dnf : Bool) : ∀ φ : Formula, holds l (expand dnf φ) ↔ holds l φ
  | .iff a b => by
    simp only [expand]
    cases expandable (.iff a b)
    · rfl
    · rw [Bool.cond_true, holds_expansion]; rfl
  | .atom _ _ | .tt | .ff | .not _ | .and _ _ | .or _ _ => Iff.rfl

theorem valid_expand {n : Nat} (dnf : Bool) : ∀ {φ : Formula}, φ.Valid n → (expand dnf φ).Valid n
  | .iff a b, h => by
    simp only [expand]
    cases expandable (.iff a b)
    · exact h
    · exact valid_expansion dnf h.1 h.2
  | .atom _ _, h | .tt, h | .ff, h | .not _, h | .and _ _, h | .or _ _, h => h

theorem smaller_cases {P : Formula → Prop} {a b : Formula} (ha : P a) (hb : P b) :
    P (smaller a b) := by
  unfold smaller; split <;> assumption

theorem holds_pick (l : List ℝ) : ∀ φ : Formula, holds l (pick φ) ↔ holds l φ
  | .iff a b => by
    unfold pick
    cases expandable (.iff a b)
    · rfl
    · rw [Bool.cond_true]
      refine smaller_cases (P := fun ψ => holds l ψ ↔ holds l (.iff a b))
        (smaller_cases (P := fun ψ => holds l ψ ↔ holds l (.iff a b)) Iff.rfl ?_) ?_ <;>
        exact holds_expansion l _ a b
  | .atom _ _ | .tt | .ff | .not _ | .and _ _ | .or _ _ => Iff.rfl

theorem valid_pick {n : Nat} : ∀ {φ : Formula}, φ.Valid n → (pick φ).Valid n
  | .iff a b, h => by
    unfold pick
    cases expandable (.iff a b)
    · exact h
    · exact smaller_cases (P := fun ψ => ψ.Valid n)
        (smaller_cases (P := fun ψ => ψ.Valid n) h (valid_expansion _ h.1 h.2))
        (valid_expansion _ h.1 h.2)
  | .atom _ _, h | .tt, h | .ff, h | .not _, h | .and _ _, h | .or _ _, h => h

theorem holds_iffClose (l : List ℝ) (a b : Formula) :
    holds l (iffClose a b) ↔ (holds l a ↔ holds l b) := by
  unfold iffClose
  split
  · simp [holds]
  · simp [holds, holds_neg]
  · rw [holds_pick]; rfl

theorem valid_iffClose {n : Nat} {a b : Formula} (ha : a.Valid n) (hb : b.Valid n) :
    (iffClose a b).Valid n := by
  unfold iffClose
  split
  · exact ha
  · exact valid_neg ha
  · exact valid_pick ⟨ha, hb⟩

theorem const_cases {φ : Formula} (h : isConst φ = true) : φ = .tt ∨ φ = .ff := by
  cases φ <;> simp_all [isConst]

theorem holds_joinIff {l : List ℝ} {f : Bool → Formula → Formula}
    (hf : ∀ c φ, holds l (f c φ) ↔ Lit l (c, φ)) (pos : Bool) (p q : Formula) :
    holds l (joinIff f pos p q) ↔ Lit l (pos, .iff p q) := by
  unfold joinIff iffOpen
  split
  · rename_i hp
    rw [hf]
    rcases const_cases hp with rfl | rfl <;> cases pos <;> simp [Lit, holds, constPos]
  split
  · rename_i _ hq
    rw [hf]
    rcases const_cases hq with rfl | rfl <;> cases pos <;> simp [Lit, holds, constPos]
  split
  · rename_i _ _ ha
    rw [hf]
    have hp := hf true p
    rcases const_cases ha with h | h <;> rw [h] at hp ⊢ <;> cases pos <;>
      simp only [Lit, holds, constPos, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
        Bool.not_false] at hp ⊢ <;> tauto
  · rw [holds_iffClose, hf, hf]
    cases pos <;> simp only [Lit, holds, ↓reduceIte, Bool.false_eq_true]
    tauto

theorem valid_joinIff {n : Nat} {f : Bool → Formula → Formula}
    (hf : ∀ (c : Bool) (φ : Formula), φ.Valid n → (f c φ).Valid n) (pos : Bool) {p q : Formula}
    (hp : p.Valid n) (hq : q.Valid n) : (joinIff f pos p q).Valid n := by
  unfold joinIff iffOpen
  split
  · exact hf _ _ hq
  split
  · exact hf _ _ hp
  split
  · exact hf _ _ hq
  · exact valid_iffClose (hf _ _ hp) (hf _ _ hq)

theorem sem_foldr_parts (l : List ℝ) (conj : Bool) {e : Formula → Formula}
    (he : ∀ φ, holds l (e φ) ↔ holds l φ) :
    ∀ rs : List Formula,
      Sem conj (holds l) (rs.foldr (fun r acc => parts conj (e r) acc) []) ↔ Sem conj (holds l) rs
  | [] => Iff.rfl
  | r :: rs => by
    rw [List.foldr_cons, sem_parts, sem_foldr_parts l conj he rs, sem_cons, he]

theorem valid_foldr_parts {n : Nat} (conj : Bool) {e : Formula → Formula}
    (he : ∀ φ : Formula, φ.Valid n → (e φ).Valid n) :
    ∀ {rs : List Formula}, (∀ r ∈ rs, r.Valid n) →
      ∀ c ∈ rs.foldr (fun r acc => parts conj (e r) acc) [], c.Valid n
  | [], _ => by simp
  | r :: rs, h => by
    rw [List.foldr_cons, valid_parts]
    exact ⟨he _ (h r (List.mem_cons_self ..)),
      valid_foldr_parts conj he (fun r' h' => h r' (List.mem_cons_of_mem _ h'))⟩

theorem holds_expandChain (l : List ℝ) (conj : Bool) (rs : List Formula) :
    holds l (expandChain conj rs) ↔ Sem conj (holds l) rs := by
  have h₀ := sem_foldr_parts l conj (e := id) (fun _ => Iff.rfl) rs
  have h₁ := sem_foldr_parts l conj (holds_expand l false) rs
  have h₂ := sem_foldr_parts l conj (holds_expand l true) rs
  unfold expandChain
  cases rs.any expandable
  · rw [Bool.cond_false, holds_combine]; exact h₀
  · rw [Bool.cond_true]
    refine smaller_cases (P := fun ψ => holds l ψ ↔ _)
      (smaller_cases (P := fun ψ => holds l ψ ↔ _) ?_ ?_) ?_ <;> rw [holds_combine]
    · exact h₀
    · exact h₁
    · exact h₂

theorem valid_expandChain {n : Nat} (conj : Bool) {rs : List Formula} (h : ∀ r ∈ rs, r.Valid n) :
    (expandChain conj rs).Valid n := by
  have h₀ := valid_combine conj (valid_foldr_parts conj (e := id) (fun _ h => h) h)
  have h₁ := valid_combine conj (valid_foldr_parts conj (fun _ h => valid_expand false h) h)
  have h₂ := valid_combine conj (valid_foldr_parts conj (fun _ h => valid_expand true h) h)
  unfold expandChain
  cases rs.any expandable
  · exact h₀
  · exact smaller_cases (P := fun ψ => ψ.Valid n) (smaller_cases (P := fun ψ => ψ.Valid n) h₀ h₁) h₂

/-- The chain arm of `go`, for any choice `b` of trying the expansions. -/
theorem holds_chainArm (l : List ℝ) (conj : Bool) {f : Bool → Formula → Formula}
    (hf : ∀ pos φ, holds l (f pos φ) ↔ Lit l (pos, φ)) (cs : List (Bool × Formula)) (b : Bool) :
    holds l (bif b then expandChain conj (cs.map fun c => f c.1 c.2)
      else combine conj (cs.foldr (fun c acc => parts conj (f c.1 c.2) acc) [])) ↔
        Sem conj (Lit l) cs := by
  cases b
  · rw [Bool.cond_false, holds_combine, sem_foldr l conj f hf]
  · rw [Bool.cond_true, holds_expandChain, sem_map]
    exact sem_congr conj cs fun c _ => hf c.1 c.2

theorem valid_chainArm {n : Nat} (conj : Bool) {f : Bool → Formula → Formula}
    (hf : ∀ pos φ, φ.Valid n → (f pos φ).Valid n) {cs : List (Bool × Formula)}
    (h : ∀ c ∈ cs, c.2.Valid n) (b : Bool) :
    (bif b then expandChain conj (cs.map fun c => f c.1 c.2)
      else combine conj (cs.foldr (fun c acc => parts conj (f c.1 c.2) acc) [])).Valid n := by
  cases b
  · exact valid_combine conj (valid_foldr conj f hf h)
  · apply valid_expandChain
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact hf _ _ (h c hc)

theorem holds_go (l : List ℝ) :
    ∀ (fuel : Nat) (pos : Bool) (φ : Formula), holds l (go fuel pos φ) ↔ Lit l (pos, φ)
  | 0, pos, φ => by cases pos <;> simp [go, Lit]
  | _ + 1, pos, .atom p c => by
    simp only [go, holds_literal]
    cases pos <;> simp [Lit, holds, SignSet.holds_compl, SignSet.holds_ofCmp]
  | _ + 1, pos, .tt => by cases pos <;> simp [go, Lit, holds]
  | _ + 1, pos, .ff => by cases pos <;> simp [go, Lit, holds]
  | fuel + 1, pos, .not p => by
    simp only [go]
    rw [holds_go l fuel (!pos) p]
    cases pos <;> simp [Lit, holds]
  | fuel + 1, pos, .and p q => by
    simp only [go]
    rw [holds_chainArm l pos (holds_go l fuel), sem_chain]
    cases pos <;> simp [Op]
  | fuel + 1, pos, .or p q => by
    simp only [go]
    rw [holds_chainArm l (!pos) (holds_go l fuel), sem_chain]
    cases pos <;> simp [Op]
  | fuel + 1, pos, .iff p q => by
    rw [go]
    exact holds_joinIff (holds_go l fuel) pos p q

theorem valid_go {n : Nat} :
    ∀ (fuel : Nat) (pos : Bool) {φ : Formula}, φ.Valid n → (go fuel pos φ).Valid n
  | 0, pos, φ, h => by cases pos <;> simp only [go] <;> first | exact h | exact valid_mkNot h
  | _ + 1, _, .atom p c, h => by simp only [go]; exact valid_literal h _
  | _ + 1, pos, .tt, _ => by cases pos <;> trivial
  | _ + 1, pos, .ff, _ => by cases pos <;> trivial
  | fuel + 1, pos, .not p, h => by simp only [go]; exact valid_go fuel _ h
  | fuel + 1, pos, .and p q, h => by
    simp only [go]
    exact valid_chainArm pos (fun pos φ hφ => valid_go fuel pos hφ)
      ((valid_chain pos pos (.and p q) []).mpr ⟨h, by simp⟩) _
  | fuel + 1, pos, .or p q, h => by
    simp only [go]
    exact valid_chainArm (!pos) (fun pos φ hφ => valid_go fuel pos hφ)
      ((valid_chain (!pos) pos (.or p q) []).mpr ⟨h, by simp⟩) _
  | fuel + 1, pos, .iff p q, h => by
    rw [go]
    exact valid_joinIff (fun c _ hφ => valid_go fuel c hφ) pos h.1 h.2

end Simplify

@[simp] theorem holds_simplify (l : List ℝ) (φ : Formula) : holds l (Formula.simplify φ) ↔ holds l φ := by
  simp [Formula.simplify, Simplify.holds_go, Simplify.Lit]

theorem valid_simplify {n : Nat} {φ : Formula} (h : φ.Valid n) : (Formula.simplify φ).Valid n :=
  Simplify.valid_go _ true h

end Hex.VirtualSubst
