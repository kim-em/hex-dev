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

namespace Simplify

theorem valid_mkNot {n : Nat} {p : Formula} (hp : p.Valid n) : (mkNot p).Valid n := by
  unfold mkNot; split <;> trivial

theorem valid_mkAnd {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (mkAnd p q).Valid n := by
  unfold mkAnd; split <;> trivial

theorem valid_mkOr {n : Nat} {p q : Formula} (hp : p.Valid n) (hq : q.Valid n) :
    (mkOr p q).Valid n := by
  unfold mkOr; split <;> trivial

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

theorem op_comm_left (conj : Bool) (a b c : Prop) : Op conj a (Op conj b c) ↔ Op conj b (Op conj a c) := by
  cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto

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
  | pos, .atom _ _, acc | pos, .tt, acc | pos, .ff, acc => by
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
  | pos, .atom _ _, acc | pos, .tt, acc | pos, .ff, acc => by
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
  | .not _, acc | .atom _ _, acc | .tt, acc | .ff, acc => by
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
  | .not _, acc | .atom _ _, acc | .tt, acc | .ff, acc => by
    unfold parts; simp

/-! # Combining a chain -/

theorem eq_of_same : ∀ {φ ψ : Formula}, same φ ψ = true → φ = ψ
  | .atom p c, .atom q d, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [h.1, h.2]
  | .tt, .tt, _ => rfl
  | .ff, .ff, _ => rfl
  | .not p, .not q, h => by rw [eq_of_same (φ := p) (ψ := q) h]
  | .and p q, .and p' q', h => by
    simp only [same, Bool.and_eq_true] at h
    rw [eq_of_same h.1, eq_of_same h.2]
  | .or p q, .or p' q', h => by
    simp only [same, Bool.and_eq_true] at h
    rw [eq_of_same h.1, eq_of_same h.2]
  | .atom .., .tt, h | .atom .., .ff, h | .atom .., .not _, h | .atom .., .and .., h
  | .atom .., .or .., h | .tt, .atom .., h | .tt, .ff, h | .tt, .not _, h | .tt, .and .., h
  | .tt, .or .., h | .ff, .atom .., h | .ff, .tt, h | .ff, .not _, h | .ff, .and .., h
  | .ff, .or .., h | .not _, .atom .., h | .not _, .tt, h | .not _, .ff, h
  | .not _, .and .., h | .not _, .or .., h | .and .., .atom .., h | .and .., .tt, h
  | .and .., .ff, h | .and .., .not _, h | .and .., .or .., h | .or .., .atom .., h
  | .or .., .tt, h | .or .., .ff, h | .or .., .not _, h | .or .., .and .., h => by
    simp [same] at h

/-- The literal table's value. -/
def LitSem (l : List ℝ) (conj : Bool) (lits : List (ListPoly × SignSet)) : Prop :=
  Sem conj (fun e => e.2.Holds (ev l e.1)) lits

theorem litSem_addLit (l : List ℝ) (conj : Bool) (p : ListPoly) (s : SignSet) :
    ∀ lits : List (ListPoly × SignSet),
      LitSem l conj (addLit conj p s lits) ↔ Op conj (s.Holds (ev l p)) (LitSem l conj lits)
  | [] => by cases conj <;> simp [addLit, LitSem, Op]
  | (q, t) :: rest => by
    unfold addLit
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst h
      cases conj <;>
        simp only [LitSem, sem_cons, Op, SignSet.holds_inter, SignSet.holds_union,
          Bool.false_eq_true, ↓reduceIte] <;> tauto
    · have ih := litSem_addLit l conj p s rest
      simp only [LitSem, sem_cons] at ih ⊢
      rw [ih, op_comm_left]

theorem lengths_addLit {n : Nat} (conj : Bool) {p : ListPoly} (hp : ∀ t ∈ p, t.1.length = n)
    (s : SignSet) : ∀ {lits : List (ListPoly × SignSet)},
      (∀ e ∈ lits, ∀ t ∈ e.1, t.1.length = n) →
        ∀ e ∈ addLit conj p s lits, ∀ t ∈ e.1, t.1.length = n
  | [], _ => by
    intro e he
    rcases List.mem_singleton.mp he with rfl
    exact hp
  | (q, t) :: rest, h => by
    unfold addLit
    split
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h (q, t) (List.mem_cons_self ..)
      · exact h e (List.mem_cons_of_mem _ he)
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h (q, t) (List.mem_cons_self ..)
      · exact lengths_addLit conj hp s (fun e' he' => h e' (List.mem_cons_of_mem _ he')) e he

theorem sem_insert (l : List ℝ) (conj : Bool) (φ : Formula) (others : List Formula) :
    Sem conj (holds l) (if others.any (same · φ) then others else φ :: others) ↔
      Op conj (holds l φ) (Sem conj (holds l) others) := by
  split
  · rename_i h
    obtain ⟨ψ, hψ, he⟩ := List.any_eq_true.mp h
    have he : ψ = φ := eq_of_same he
    subst he
    cases conj
    · simp only [Sem, Op, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inr, fun h => h.elim (fun h => ⟨ψ, hψ, h⟩) id⟩
    · simp only [Sem, Op, ↓reduceIte]
      exact ⟨fun h => ⟨h ψ hψ, h⟩, And.right⟩
  · rw [sem_cons]

theorem valid_insert {n : Nat} {φ : Formula} (hφ : φ.Valid n) {others : List Formula}
    (ho : ∀ c ∈ others, c.Valid n) :
    ∀ c ∈ (if others.any (same · φ) then others else φ :: others), c.Valid n := by
  split
  · exact ho
  · intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact hφ
    · exact ho c h

theorem sem_collect (l : List ℝ) (conj : Bool) :
    ∀ (cs : List Formula) (lits : List (ListPoly × SignSet)) (others : List Formula),
      Op conj (LitSem l conj (collect conj cs lits others).1)
          (Sem conj (holds l) (collect conj cs lits others).2) ↔
        Op conj (Sem conj (holds l) cs) (Op conj (LitSem l conj lits) (Sem conj (holds l) others))
  | [], lits, others => by
    cases conj <;> simp only [collect, Op, sem_nil, Bool.false_eq_true, ↓reduceIte] <;> tauto
  | .atom p c :: cs, lits, others => by
    simp only [collect]
    rw [sem_collect l conj cs, litSem_addLit, sem_cons, holds, ← SignSet.holds_ofCmp]
    cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto
  | .tt :: cs, lits, others | .ff :: cs, lits, others | .not _ :: cs, lits, others
  | .and _ _ :: cs, lits, others | .or _ _ :: cs, lits, others => by
    simp only [collect]
    rw [sem_collect l conj cs, sem_cons, sem_insert]
    cases conj <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] <;> tauto

theorem valid_collect {n : Nat} (conj : Bool) :
    ∀ {cs : List Formula} {lits : List (ListPoly × SignSet)} {others : List Formula},
      (∀ c ∈ cs, c.Valid n) → (∀ e ∈ lits, ∀ t ∈ e.1, t.1.length = n) →
        (∀ c ∈ others, c.Valid n) →
          (∀ e ∈ (collect conj cs lits others).1, ∀ t ∈ e.1, t.1.length = n) ∧
            ∀ c ∈ (collect conj cs lits others).2, c.Valid n
  | [], _, _, _, hl, ho => ⟨hl, ho⟩
  | .atom p c :: cs, lits, others, hc, hl, ho => by
    simp only [collect]
    exact valid_collect conj (fun c' h => hc c' (List.mem_cons_of_mem _ h))
      (lengths_addLit conj (hc _ (List.mem_cons_self ..)) _ hl) ho
  | .tt :: cs, lits, others, hc, hl, ho | .ff :: cs, lits, others, hc, hl, ho
  | .not _ :: cs, lits, others, hc, hl, ho | .and _ _ :: cs, lits, others, hc, hl, ho
  | .or _ _ :: cs, lits, others, hc, hl, ho => by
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
  unfold combine
  dsimp only
  rw [holds_join, sem_append, sem_map, sem_reverse]
  have hs := sem_collect l conj cs [] []
  have hlit : Sem conj (holds l ∘ fun e : ListPoly × SignSet => e.2.atom e.1)
      (collect conj cs [] []).1 ↔ LitSem l conj (collect conj cs [] []).1 := by
    unfold LitSem
    exact sem_congr conj _ fun e _ => SignSet.holds_atom l e.2 e.1
  rw [hlit, hs]
  cases conj <;> simp [Op, LitSem]

theorem valid_combine {n : Nat} (conj : Bool) {cs : List Formula} (h : ∀ c ∈ cs, c.Valid n) :
    (combine conj cs).Valid n := by
  unfold combine
  dsimp only
  obtain ⟨hl, ho⟩ := valid_collect conj (lits := []) (others := []) h (by simp) (by simp)
  apply valid_join
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    exact SignSet.valid_atom _ (hl e he)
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
    rw [holds_combine, sem_foldr l pos _ (holds_go l fuel), sem_chain]
    cases pos <;> simp [Op]
  | fuel + 1, pos, .or p q => by
    simp only [go]
    rw [holds_combine, sem_foldr l (!pos) _ (holds_go l fuel), sem_chain]
    cases pos <;> simp [Op]

theorem valid_go {n : Nat} :
    ∀ (fuel : Nat) (pos : Bool) {φ : Formula}, φ.Valid n → (go fuel pos φ).Valid n
  | 0, pos, φ, h => by cases pos <;> simp only [go] <;> first | exact h | exact valid_mkNot h
  | _ + 1, _, .atom p c, h => by simp only [go]; exact valid_literal h _
  | _ + 1, pos, .tt, _ => by cases pos <;> trivial
  | _ + 1, pos, .ff, _ => by cases pos <;> trivial
  | fuel + 1, pos, .not p, h => by simp only [go]; exact valid_go fuel _ h
  | fuel + 1, pos, .and p q, h => by
    simp only [go]
    apply valid_combine
    apply valid_foldr pos _ (fun pos φ hφ => valid_go fuel pos hφ)
    exact (valid_chain pos pos (.and p q) []).mpr ⟨h, by simp⟩
  | fuel + 1, pos, .or p q, h => by
    simp only [go]
    apply valid_combine
    apply valid_foldr (!pos) _ (fun pos φ hφ => valid_go fuel pos hφ)
    exact (valid_chain (!pos) pos (.or p q) []).mpr ⟨h, by simp⟩

end Simplify

@[simp] theorem holds_simplify (l : List ℝ) (φ : Formula) : holds l (Formula.simplify φ) ↔ holds l φ := by
  simp [Formula.simplify, Simplify.holds_go, Simplify.Lit]

theorem valid_simplify {n : Nat} {φ : Formula} (h : φ.Valid n) : (Formula.simplify φ).Valid n :=
  Simplify.valid_go _ true h

end Hex.VirtualSubst
