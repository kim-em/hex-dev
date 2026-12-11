/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Coverage
public import HexGroebnerTheory.Interreduce
public import HexGroebnerTheory.Preprocess
public import HexGroebnerTheory.Termination

@[expose] public section

/-! The reference F4 over Mathlib polynomials. It has unbounded exponents and no
budgets; the executable `computeWith` is specified by refinement to it.

A state is a basis list and the pending pairs, as index pairs `(i, t)` with
`i < t`. A round selects every pending pair, forms the two multiplied rows of
each S-polynomial, runs symbolic preprocessing, brings the rows to echelon form,
and appends the echelon rows whose leading monomials are not leading monomials
of the preprocessed rows. Pairs for each appended polynomial are installed
unless Buchberger's product criterion or chain criterion discards them. When no
pairs remain the basis is interreduced.

Termination: a round with a new polynomial strictly enlarges the leading
monomial ideal (`extends_wf`, Dickson's lemma); a round without one leaves no
pending pairs. Correctness: every pair is reduced by a round, discarded by the
product criterion, or discarded by the chain criterion through a member with
index below the pair's larger index, under the measure (pair LCM, larger index); `groebner_of_cover` then gives a
Gröbner basis, and interreduction gives the reduced one. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace HexGroebnerTheory.Reference
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- An F4 state: the basis and the pending index pairs. -/
structure State (σ K : Type*) [Field K] where
  /-- The basis, in insertion order. -/
  basis : List (MvPolynomial σ K)
  /-- The pending pairs `(i, t)`, indices into `basis`. -/
  pairs : List (ℕ × ℕ)

/-- The two multiplied rows whose difference is the S-polynomial of `f` and `g`. -/
def spair (f g : MvPolynomial σ K) : List (MvPolynomial σ K) :=
  [monomial (m.degree g - m.degree f) (m.leadingCoeff g) * f,
    monomial (m.degree f - m.degree g) (m.leadingCoeff f) * g]

/-- The Macaulay rows of the selected pairs. -/
def rows (G : List (MvPolynomial σ K)) (P : List (ℕ × ℕ)) : List (MvPolynomial σ K) :=
  P.flatMap fun ij => spair m (G.getD ij.1 0) (G.getD ij.2 0)

/-- The new polynomials of a round: echelon rows of the preprocessed matrix whose
leading monomials are not leading monomials of its rows. -/
def fresh (G : List (MvPolynomial σ K)) (P : List (ℕ × ℕ)) : List (MvPolynomial σ K) :=
  (echelon m (preprocess m G (rows m G P))).filter fun e =>
    decide (¬ ∃ r ∈ preprocess m G (rows m G P), r ≠ 0 ∧ m.degree r = m.degree e)

/-- The pair `(i, t)` is installed: its leading monomials are not coprime, and
no earlier member `j < t` has a leading monomial dividing the pair LCM with
`lcm(j, t)` a proper divisor of it. -/
def Keep (G : List (MvPolynomial σ K)) (i t : ℕ) : Prop :=
  m.degree (G.getD i 0) ⊓ m.degree (G.getD t 0) ≠ 0 ∧
    ¬ ∃ j < t, m.degree (G.getD j 0) ≤ m.degree (G.getD i 0) ⊔ m.degree (G.getD t 0) ∧
      m.degree (G.getD j 0) ⊔ m.degree (G.getD t 0) ≠
        m.degree (G.getD i 0) ⊔ m.degree (G.getD t 0)

/-- The installed pairs `(i, t)` with `n ≤ t`. -/
def pairs (G : List (MvPolynomial σ K)) (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range G.length).filter (n ≤ ·)).flatMap fun t =>
    ((List.range t).filter fun i => decide (Keep m G i t)).map fun i => (i, t)

/-- One F4 round over all pending pairs. -/
def round (s : State σ K) : State σ K :=
  ⟨s.basis ++ fresh m s.basis s.pairs, pairs m (s.basis ++ fresh m s.basis s.pairs) s.basis.length⟩

/-- The initial state: the nonzero inputs and their installed pairs. -/
def init (F : List (MvPolynomial σ K)) : State σ K :=
  ⟨F.filter (· ≠ 0), pairs m (F.filter (· ≠ 0)) 0⟩

/-- One round from a state with pending pairs. -/
def Step (s' s : State σ K) : Prop :=
  s.pairs ≠ [] ∧ s' = round m s

/-- Membership in the installed pairs. -/
theorem mem_pairs {G : List (MvPolynomial σ K)} {n i t : ℕ} :
    (i, t) ∈ pairs m G n ↔ n ≤ t ∧ t < G.length ∧ i < t ∧ Keep m G i t := by
  simp only [pairs, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ⟨ht, hn⟩, i', ⟨hi, hk⟩, rfl, rfl⟩
    exact ⟨hn, ht, hi, hk⟩
  · rintro ⟨hn, ht, hi, hk⟩
    exact ⟨t, ⟨ht, hn⟩, i, ⟨hi, hk⟩, rfl, rfl⟩

/-- New polynomials are nonzero and have leading monomials outside the leading
monomial ideal of the basis. -/
theorem fresh_new (G : List (MvPolynomial σ K)) (P : List (ℕ × ℕ)) {e : MvPolynomial σ K}
    (he : e ∈ fresh m G P) :
    e ≠ 0 ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ m.degree e := by
  set R := preprocess m G (rows m G P)
  obtain ⟨hE, hspan⟩ := echelon_spec m R
  obtain ⟨-, -, hclosed⟩ := preprocess_spec m G (rows m G P)
  simp only [fresh, List.mem_filter, decide_eq_true_eq] at he
  have he0 := hE.ne e he.1
  refine ⟨he0, fun g hg hg0 hle => he.2 ?_⟩
  have hmem : e ∈ span R := hspan ▸ mem_span_of_mem he.1
  obtain ⟨r, hr, hw⟩ := support_of_mem_span hmem (m.degree_mem_support he0)
  exact hclosed _ (mem_monomials.mpr ⟨r, hr, hw⟩) ⟨g, hg, hg0, hle⟩

/-- The coverage measure of a pair: its LCM, then its larger index. -/
def measure (G : List (MvPolynomial σ K)) (i j : ℕ) : m.syn ×ₗ ℕ :=
  toLex (lcmSyn m (G.getD i 0) (G.getD j 0), max i j)

/-- The pair `(i, j)` is covered: it has a representation strictly below its
LCM, or a member's leading monomial divides its LCM with both cited pairs
smaller in the measure. -/
def Covered (G : List (MvPolynomial σ K)) (i j : ℕ) : Prop :=
  RepBelow m {x | x ∈ G} (lcmSyn m (G.getD i 0) (G.getD j 0))
      (m.sPolynomial (G.getD i 0) (G.getD j 0)) ∨
    ∃ k < G.length, m.degree (G.getD k 0) ≤ m.degree (G.getD i 0) ⊔ m.degree (G.getD j 0) ∧
      measure m G i k < measure m G i j ∧ measure m G k j < measure m G i j

/-- Appending keeps earlier members. -/
theorem getD_append_of_lt {G N : List (MvPolynomial σ K)} {i : ℕ} (h : i < G.length) :
    (G ++ N).getD i 0 = G.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Appending keeps earlier pairs covered. -/
theorem covered_append {G N : List (MvPolynomial σ K)} {i j : ℕ} (hi : i < G.length)
    (hj : j < G.length) (h : Covered m G i j) : Covered m (G ++ N) i j := by
  have hmeas : ∀ {a b}, a < G.length → b < G.length → measure m (G ++ N) a b = measure m G a b :=
    fun ha hb => by simp only [measure, getD_append_of_lt ha, getD_append_of_lt hb]
  rcases h with h | ⟨k, hk, hdiv, h1, h2⟩
  · left
    rw [getD_append_of_lt hi, getD_append_of_lt hj]
    exact h.subset fun x hx => List.mem_append_left _ hx
  · right
    refine ⟨k, by simp; omega, ?_, ?_, ?_⟩
    · rwa [getD_append_of_lt hi, getD_append_of_lt hj, getD_append_of_lt hk]
    · rwa [hmeas hi hk, hmeas hi hj]
    · rwa [hmeas hk hj, hmeas hi hj]

/-- Every pair from index `n` on is installed or covered by a criterion. -/
theorem pairs_cover {G : List (MvPolynomial σ K)} (n : ℕ) {i j : ℕ} (hij : i < j)
    (hj : j < G.length) (hn : n ≤ j) : (i, j) ∈ pairs m G n ∨ Covered m G i j := by
  by_cases hk : Keep m G i j
  · exact Or.inl ((mem_pairs m).mpr ⟨hn, hj, hij, hk⟩)
  right
  simp only [Keep, not_and, not_not] at hk
  by_cases hcop : m.degree (G.getD i 0) ⊓ m.degree (G.getD j 0) = 0
  · exact Or.inl (RepBelow.coprime m (getD_mem (by omega)) (getD_mem hj) hcop)
  obtain ⟨k, hkj, hdiv, hne⟩ := hk hcop
  refine Or.inr ⟨k, by omega, hdiv, ?_, ?_⟩
  · rw [measure, measure, Prod.Lex.toLex_lt_toLex']
    exact ⟨m.toSyn_monotone (sup_le le_sup_left hdiv), fun _ => by simp only; omega⟩
  · rw [measure, measure, Prod.Lex.toLex_lt_toLex']
    have hlt := toSyn_lt m (sup_le hdiv le_sup_right) hne
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

/-- The F4 loop invariant for the ideal `I`. -/
structure Inv (I : Ideal (MvPolynomial σ K)) (s : State σ K) : Prop where
  /-- Basis members are nonzero. -/
  ne : ∀ g ∈ s.basis, g ≠ 0
  /-- The basis generates `I`. -/
  span : Ideal.span {x | x ∈ s.basis} = I
  /-- Pending pairs are ordered index pairs of the basis. -/
  lt : ∀ ij ∈ s.pairs, ij.1 < ij.2 ∧ ij.2 < s.basis.length
  /-- Every pair is pending or covered. -/
  cover : ∀ i j, i < j → j < s.basis.length → (i, j) ∈ s.pairs ∨ Covered m s.basis i j

/-- The `K`-span of ideal members lies in the ideal. -/
theorem mem_ideal_of_mem_span {L : List (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (h : ∀ x ∈ L, x ∈ I) {p : MvPolynomial σ K} (hp : p ∈ span L) : p ∈ I := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact I.zero_mem
  | add x y _ _ hx hy => exact I.add_mem hx hy
  | smul a x _ hx => rw [smul_eq_C_mul]; exact I.mul_mem_left _ hx

/-- A round preserves the invariant. -/
theorem round_inv {I : Ideal (MvPolynomial σ K)} {s : State σ K} (h : Inv m I s) :
    Inv m I (round m s) := by
  obtain ⟨hne, hspan, hlt, hcover⟩ := h
  set G := s.basis
  set N := fresh m G s.pairs
  set R := preprocess m G (rows m G s.pairs)
  have hrows : Multiples G (rows m G s.pairs) := by
    intro r hr
    simp only [rows, List.mem_flatMap, spair, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨ij, hij, rfl | rfl⟩ := hr
    · exact ⟨_, getD_mem (by have := hlt ij hij; omega), _, rfl⟩
    · exact ⟨_, getD_mem (hlt ij hij).2, _, rfl⟩
  obtain ⟨hsub, hmult, -⟩ := preprocess_spec m G (rows m G s.pairs)
  have hmult := hmult hrows
  obtain ⟨hE, hEspan⟩ := echelon_spec m R
  have hNspan : ∀ e ∈ N, e ∈ span R := by
    intro e he
    simp only [N, fresh, List.mem_filter] at he
    exact hEspan ▸ mem_span_of_mem he.1
  have hNI : ∀ e ∈ N, e ∈ Ideal.span {x | x ∈ G} := by
    intro e he
    refine mem_ideal_of_mem_span (fun x hx => ?_) (hNspan e he)
    obtain ⟨g, hg, c, rfl⟩ := hmult x hx
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
  have hne' : ∀ g ∈ G ++ N, g ≠ 0 := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    exacts [hne g hg, (fresh_new m G s.pairs hg).1]
  show Inv m I ⟨G ++ N, pairs m (G ++ N) G.length⟩
  refine ⟨hne', ?_, ?_, ?_⟩
  · rw [← hspan]
    refine le_antisymm (Ideal.span_le.mpr fun x hx => ?_) (Ideal.span_mono fun x hx =>
      List.mem_append_left _ hx)
    rcases List.mem_append.mp hx with hx | hx
    exacts [Ideal.subset_span hx, hNI x hx]
  · rintro ⟨i, t⟩ hit
    obtain ⟨-, ht, hi, -⟩ := (mem_pairs m).mp hit
    exact ⟨hi, ht⟩
  · intro i j hij hj
    by_cases hjG : j < G.length
    · rcases hcover i j hij hjG with hp | hc
      · right; left
        rw [getD_append_of_lt (by omega), getD_append_of_lt hjG]
        have hS : m.sPolynomial (G.getD i 0) (G.getD j 0) ∈ span R := by
          have h1 : ∀ r ∈ spair m (G.getD i 0) (G.getD j 0), r ∈ span R := fun r hr =>
            mem_span_of_mem (hsub r (List.mem_flatMap.mpr ⟨(i, j), hp, hr⟩))
          rw [MonomialOrder.sPolynomial]
          exact Submodule.sub_mem _ (h1 _ (by simp [spair])) (h1 _ (by simp [spair]))
        refine repBelow_of_mem m hmult hE hEspan (fun e he hnot => ?_) hS fun hS0 =>
          m.degree_sPolynomial_lt_sup_degree hS0
        simp only [N, fresh, List.mem_filter, decide_eq_true_eq]
        exact ⟨he, hnot⟩
      · exact Or.inr (covered_append m (by omega) hjG hc)
    · exact pairs_cover m G.length hij hj (Nat.le_of_not_lt hjG)

/-- **Termination**: the one-round relation is well-founded. A round with a new
polynomial strictly enlarges the leading monomial ideal (Dickson's lemma); a
round without one leaves no pending pairs. -/
theorem step_wf [Finite σ] : WellFounded (Step (σ := σ) (K := K) m) := by
  let key : State σ K → Set (MvPolynomial σ K) × ℕ := fun s => ({x | x ∈ s.basis}, s.pairs.length)
  refine Subrelation.wf (r := InvImage (Prod.Lex (Extends m) (· < ·)) key) ?_
    (InvImage.wf key ((extends_wf m).prod_lex wellFounded_lt))
  rintro s' s ⟨hP, rfl⟩
  by_cases hN : fresh m s.basis s.pairs = []
  · have hpairs : pairs m (s.basis ++ fresh m s.basis s.pairs) s.basis.length = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨i, t⟩ hit
      obtain ⟨h1, h2, -⟩ := (mem_pairs m).mp hit
      rw [hN, List.append_nil] at h2
      omega
    show Prod.Lex _ _ ({x | x ∈ s.basis ++ fresh m s.basis s.pairs},
      (pairs m (s.basis ++ fresh m s.basis s.pairs) s.basis.length).length)
      ({x | x ∈ s.basis}, s.pairs.length)
    rw [hpairs, hN, List.append_nil]
    exact Prod.Lex.right _ (List.length_pos_iff.mpr hP)
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hN
    obtain ⟨he0, hnew⟩ := fresh_new m s.basis s.pairs he
    exact Prod.Lex.left _ _ ⟨fun x hx => List.mem_append_left _ hx,
      e, List.mem_append_right _ he, he0, hnew⟩

/-- Run rounds until no pairs are pending. -/
def loop [Finite σ] : State σ K → State σ K :=
  (step_wf m).fix fun s ih => if h : s.pairs = [] then s else ih (round m s) ⟨h, rfl⟩

/-- The loop preserves the invariant and ends with no pending pairs. -/
theorem loop_spec [Finite σ] {I : Ideal (MvPolynomial σ K)} (s : State σ K) (h : Inv m I s) :
    Inv m I (loop m s) ∧ (loop m s).pairs = [] := by
  induction s using (step_wf m).induction with
  | _ s ih =>
    rw [loop, WellFounded.fix_eq]
    split_ifs with hP
    · exact ⟨h, hP⟩
    · exact ih _ ⟨hP, rfl⟩ (round_inv m h)

/-- The initial state satisfies the invariant for the input ideal. -/
theorem init_inv (F : List (MvPolynomial σ K)) : Inv m (Ideal.span {f | f ∈ F}) (init m F) := by
  refine ⟨fun g hg => by simpa using (List.mem_filter.mp hg).2, ?_, ?_, ?_⟩
  · rw [← Ideal.span_sdiff_singleton_zero (s := {f | f ∈ F})]
    congr 1
    ext x
    simp [init]
  · rintro ⟨i, t⟩ hit
    obtain ⟨-, ht, hi, -⟩ := (mem_pairs m).mp hit
    exact ⟨hi, ht⟩
  · exact fun i j hij hj => pairs_cover m 0 hij hj (Nat.zero_le _)

/-- A state satisfying the invariant with no pending pairs holds a Gröbner basis. -/
theorem groebner_of_inv {I : Ideal (MvPolynomial σ K)} {s : State σ K} (h : Inv m I s)
    (hP : s.pairs = []) : IsGroebnerBasis m {x | x ∈ s.basis} I := by
  set G := s.basis
  let g : Fin G.length → MvPolynomial σ K := fun i => G.getD i 0
  have hrange : Set.range g = {x | x ∈ G} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact getD_mem i.2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hi⟩, by simp [g, List.getD_eq_getElem?_getD]⟩
  have hsymm : ∀ a b, measure m G a b = measure m G b a := fun a b => by
    rw [measure, measure, lcmSyn, lcmSyn, sup_comm, max_comm]
  have cover : ∀ i j : Fin G.length, i ≠ j →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) ∨
      ∃ k, m.degree (g k) ≤ m.degree (g i) ⊔ m.degree (g j) ∧
        measure m G i k < measure m G i j ∧ measure m G k j < measure m G i j := by
    intro i j hij
    rw [hrange]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · rcases h.cover i j hlt j.2 with hp | hc
      · simp [hP] at hp
      rcases hc with hc | ⟨k, hk, hdiv, h1, h2⟩
      · exact Or.inl hc
      · exact Or.inr ⟨⟨k, hk⟩, hdiv, h1, h2⟩
    · rcases h.cover j i hlt i.2 with hp | hc
      · simp [hP] at hp
      rcases hc with hc | ⟨k, hk, hdiv, h1, h2⟩
      · exact Or.inl hc.symm
      · refine Or.inr ⟨⟨k, hk⟩, by rwa [sup_comm], ?_, ?_⟩
        · rw [hsymm i k, hsymm i j]; exact h2
        · rw [hsymm k j, hsymm i j]; exact h1
  have hg : ∀ i, g i ≠ 0 := fun i => h.ne _ (getD_mem i.2)
  have := groebner_of_cover m g (fun i j => measure m G i j) hg cover
  rwa [hrange, h.span] at this

end Reference

variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- **Reference F4**: the reduced Gröbner basis of the ideal generated by `F`,
computed by F4 rounds over all pending pairs and a final interreduction. -/
def f4 [Finite σ] (F : List (MvPolynomial σ K)) : List (MvPolynomial σ K) :=
  Reference.interreduce m (Reference.loop m (Reference.init m F)).basis

/-- **F4 correctness**: the reference F4 terminates (`Reference.step_wf`) and
returns the reduced Gröbner basis of the ideal generated by its input. -/
theorem f4_spec [Finite σ] (F : List (MvPolynomial σ K)) :
    IsGroebnerBasis m {g | g ∈ f4 m F} (Ideal.span {f | f ∈ F}) ∧
      IsReduced m {g | g ∈ f4 m F} := by
  obtain ⟨h, hP⟩ := Reference.loop_spec m _ (Reference.init_inv m F)
  exact Reference.interreduce_spec m h.ne (Reference.groebner_of_inv m h hP)

/-- The reference F4 output is every reduced Gröbner basis of the input ideal. -/
theorem f4_eq [Finite σ] (F : List (MvPolynomial σ K)) {H : Set (MvPolynomial σ K)}
    (hH : IsGroebnerBasis m H (Ideal.span {f | f ∈ F})) (rH : IsReduced m H) :
    {g | g ∈ f4 m F} = H :=
  reduced_unique m (f4_spec m F).1 hH (f4_spec m F).2 rH

end HexGroebnerTheory
