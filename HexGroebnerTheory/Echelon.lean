/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Standard

@[expose] public section

/-! Row-echelon form, up to row order, of a list of polynomials, as used for
the Macaulay matrix of an F4 round. Each row is top-reduced by the earlier
echelon rows and kept when nonzero, so the result has pairwise distinct leading
monomials and the same `K`-span. Every nonzero member of that span has the leading monomial of an
echelon row. If each row is a multiple of a basis member, every member of the
span has a standard representation over the basis and the echelon rows whose
leading monomials are new. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace HexGroebnerTheory
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- Cancelling equal leading terms lowers the degree. -/
theorem degree_sub_lt {f g : MvPolynomial σ K} (hd : m.degree g = m.degree f)
    (hc : m.leadingCoeff g = m.leadingCoeff f) (h : f - g ≠ 0) :
    m.toSyn (m.degree (f - g)) < m.toSyn (m.degree f) := by
  refine (m.degree_sub_le.trans (by rw [hd, max_self])).lt_of_ne fun heq => h ?_
  rw [← m.leadingCoeff_eq_zero_iff]
  have : m.degree (f - g) = m.degree f := m.toSyn.injective heq
  rw [MonomialOrder.leadingCoeff, this, MvPolynomial.coeff_sub]
  change m.leadingCoeff f - g.coeff (m.degree f) = 0
  rw [← hd]
  change m.leadingCoeff f - m.leadingCoeff g = 0
  rw [hc, sub_self]

/-- The `K`-span of the members of a list. -/
abbrev span (L : List (MvPolynomial σ K)) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {x | x ∈ L}

/-- The span of a cons list. -/
theorem span_cons (e : MvPolynomial σ K) (L : List (MvPolynomial σ K)) :
    span (e :: L) = Submodule.span K (insert e {x | x ∈ L}) := by
  show Submodule.span K _ = _
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]

/-- List members lie in the span. -/
theorem mem_span_of_mem {L : List (MvPolynomial σ K)} {x : MvPolynomial σ K} (h : x ∈ L) :
    x ∈ span L :=
  Submodule.subset_span h

/-- Every monomial of a member of the span occurs in some row. -/
theorem support_of_mem_span {L : List (MvPolynomial σ K)} {p : MvPolynomial σ K}
    (hp : p ∈ span L) {w : σ →₀ ℕ} (hw : w ∈ p.support) : ∃ r ∈ L, w ∈ r.support := by
  induction hp using Submodule.span_induction generalizing w with
  | mem x hx => exact ⟨x, hx, hw⟩
  | zero => simp at hw
  | add x y _ _ hx hy =>
    rcases Finset.mem_union.mp (support_add hw) with h | h
    exacts [hx h, hy h]
  | smul a x _ hx => exact hx (support_smul hw)

/-- Leading-monomial recursion is well-founded. -/
instance (m : MonomialOrder σ) : WellFoundedRelation m.syn := WellFoundedLT.toWellFoundedRelation

namespace Reference

/-- Top-reduce `r` by the rows of `E`: while a nonzero row has the leading
monomial of `r`, cancel that leading term. -/
def topReduce (E : List (MvPolynomial σ K)) (r : MvPolynomial σ K) : MvPolynomial σ K :=
  match _h : E.find? (fun e => decide (e ≠ 0 ∧ m.degree e = m.degree r)) with
  | none => r
  | some e =>
    if _h' : r - (m.leadingCoeff r / m.leadingCoeff e) • e = 0 then 0
    else topReduce E (r - (m.leadingCoeff r / m.leadingCoeff e) • e)
termination_by m.toSyn (m.degree r)
decreasing_by
  have he := List.find?_some _h
  simp only [decide_eq_true_eq] at he
  have hr : r ≠ 0 := by
    rintro rfl
    simp at _h'
  have hc : m.leadingCoeff r / m.leadingCoeff e ≠ 0 :=
    div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hr) (m.leadingCoeff_ne_zero_iff.mpr he.1)
  refine degree_sub_lt m ?_ ?_ _h'
  · rw [m.degree_smul_of_isRegular (IsRegular.of_ne_zero hc), he.2]
  · rw [smul_eq_C_mul, m.leadingCoeff_mul, m.leadingCoeff_C,
      div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr he.1)]

/-- Top-reduction changes `r` by a member of the span, and the result is zero
or has a leading monomial that no nonzero row of `E` has. -/
theorem topReduce_spec (E : List (MvPolynomial σ K)) (r : MvPolynomial σ K) :
    r - topReduce m E r ∈ span E ∧
      (topReduce m E r = 0 ∨ ∀ e ∈ E, e ≠ 0 → m.degree e ≠ m.degree (topReduce m E r)) := by
  fun_induction topReduce m E r with
  | case1 r h =>
    refine ⟨by simp, Or.inr fun e he e0 hd => ?_⟩
    have := List.find?_eq_none.mp h e he
    simp [e0, hd] at this
  | case2 r e h h' =>
    have he := List.mem_of_find?_eq_some h
    refine ⟨?_, Or.inl rfl⟩
    rw [sub_zero, sub_eq_zero.mp h']
    exact Submodule.smul_mem _ _ (mem_span_of_mem he)
  | case3 r e h h' ih =>
    have he := List.mem_of_find?_eq_some h
    refine ⟨?_, ih.2⟩
    have := Submodule.add_mem _ (Submodule.smul_mem _ (m.leadingCoeff r / m.leadingCoeff e)
      (mem_span_of_mem he)) ih.1
    convert this using 1
    ring

/-- Insert a row into an echelon list: top-reduce it and keep it when nonzero. -/
def push (E : List (MvPolynomial σ K)) (r : MvPolynomial σ K) : List (MvPolynomial σ K) :=
  if topReduce m E r = 0 then E else topReduce m E r :: E

/-- Row-echelon form up to row order: the rows of `R`, inserted in order. -/
def echelon (R : List (MvPolynomial σ K)) : List (MvPolynomial σ K) :=
  R.foldl (push m) []

/-- Echelon lists: nonzero rows with pairwise distinct leading monomials. -/
structure Echelon (E : List (MvPolynomial σ K)) : Prop where
  /-- Rows are nonzero. -/
  ne : ∀ e ∈ E, e ≠ 0
  /-- Leading monomials are pairwise distinct. -/
  distinct : E.Pairwise fun a b => m.degree a ≠ m.degree b

/-- Insertion keeps the echelon property and adds the row to the span. -/
theorem push_spec {E : List (MvPolynomial σ K)} (hE : Echelon m E) (r : MvPolynomial σ K) :
    Echelon m (push m E r) ∧ span (push m E r) = Submodule.span K (insert r {x | x ∈ E}) := by
  obtain ⟨hsub, hnew⟩ := topReduce_spec m E r
  unfold push
  split_ifs with h0
  · refine ⟨hE, ?_⟩
    rw [h0, sub_zero] at hsub
    exact (Submodule.span_insert_eq_span hsub).symm
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h0, hE.ne⟩
    · refine List.Pairwise.cons (fun e he => ?_) hE.distinct
      rcases hnew with h | h
      · exact absurd h h0
      · exact (h e he (hE.ne e he)).symm
    · rw [span_cons]
      apply le_antisymm
      · refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, fun x hx =>
          Submodule.subset_span (Set.mem_insert_of_mem _ hx)⟩)
        have key := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert r {x | x ∈ E}))
          (Submodule.span_mono (Set.subset_insert _ _) hsub)
        rw [sub_sub_cancel] at key
        exact key
      · refine Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, fun x hx =>
          Submodule.subset_span (Set.mem_insert_of_mem _ hx)⟩)
        have key := Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert (topReduce m E r) {x | x ∈ E}))
          (Submodule.span_mono (Set.subset_insert _ _) hsub)
        rw [add_sub_cancel] at key
        exact key

/-- Inserting a list of rows keeps the echelon property and adds their span. -/
theorem foldl_spec (R : List (MvPolynomial σ K)) :
    ∀ E, Echelon m E → Echelon m (R.foldl (push m) E) ∧
      span (R.foldl (push m) E) = Submodule.span K ({x | x ∈ E} ∪ {x | x ∈ R}) := by
  induction R with
  | nil => intro E hE; simpa using hE
  | cons r R ih =>
    intro E hE
    obtain ⟨hE', hs⟩ := push_spec m hE r
    obtain ⟨h1, h2⟩ := ih _ hE'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, Submodule.span_union,
      show Submodule.span K {x | x ∈ push m E r} = _ from hs, ← Submodule.span_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
    tauto

/-- The echelon form has distinct nonzero leading rows and the same span. -/
theorem echelon_spec (R : List (MvPolynomial σ K)) :
    Echelon m (echelon m R) ∧ span (echelon m R) = span R := by
  obtain ⟨h1, h2⟩ := foldl_spec m R [] ⟨by simp, by simp⟩
  refine ⟨h1, ?_⟩
  rw [echelon, h2]
  congr 1
  ext x
  simp

/-- A nonzero member of the span of an echelon list has the leading monomial
of one of its rows. -/
theorem degree_mem {E : List (MvPolynomial σ K)} (hE : Echelon m E) {p : MvPolynomial σ K}
    (hp : p ∈ span E) (h0 : p ≠ 0) : ∃ e ∈ E, m.degree e = m.degree p := by
  induction E generalizing p with
  | nil =>
    simp only [false_and, exists_false, List.mem_nil_iff] at *
    have : {x : MvPolynomial σ K | False} = ∅ := rfl
    simp [span] at hp
    exact h0 hp
  | cons e E ih =>
    have hE' : Echelon m E :=
      ⟨fun x hx => hE.ne x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hE.distinct).2⟩
    rw [span_cons, Submodule.mem_span_insert] at hp
    obtain ⟨a, z, hz, rfl⟩ := hp
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, zero_add] at h0 ⊢
      obtain ⟨e', he', hd⟩ := ih hE' hz h0
      exact ⟨e', List.mem_cons_of_mem _ he', hd⟩
    have hae : m.degree (a • e) = m.degree e := m.degree_smul_of_isRegular (IsRegular.of_ne_zero ha)
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨e, List.mem_cons_self, by rw [add_zero, hae]⟩
    obtain ⟨e', he', hd⟩ := ih hE' hz hz0
    have hne : m.degree (a • e) ≠ m.degree z := by
      rw [hae, ← hd]
      exact (List.pairwise_cons.mp hE.distinct).1 e' he'
    have hsum := m.degree_add_of_ne hne
    rcases max_choice (m.toSyn (m.degree (a • e))) (m.toSyn (m.degree z)) with h | h
    · rw [h] at hsum
      exact ⟨e, List.mem_cons_self, by rw [← hae]; exact m.toSyn.injective hsum.symm⟩
    · rw [h] at hsum
      exact ⟨e', List.mem_cons_of_mem _ he', by rw [hd]; exact m.toSyn.injective hsum.symm⟩

end Reference

namespace RepBelow
variable {m}

/-- Enlarging the basis preserves a representation. -/
theorem subset {G G' : Set (MvPolynomial σ K)} {d : m.syn} {f : MvPolynomial σ K}
    (h : RepBelow m G d f) (hG : G ⊆ G') : RepBelow m G' d f := by
  obtain ⟨q, hs, hf, hq⟩ := h
  exact ⟨q, hs.trans hG, hf, hq⟩

/-- A single multiple of a basis member below the bound is a representation. -/
theorem single {G : Set (MvPolynomial σ K)} {d : m.syn} {g : MvPolynomial σ K} (hg : g ∈ G)
    (c : MvPolynomial σ K) (h : c * g ≠ 0 → m.toSyn (m.degree (c * g)) < d) :
    RepBelow m G d (c * g) := by
  refine ⟨Finsupp.single g c, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    exact hg
  · simp [Finsupp.linearCombination_single]
  · by_cases hx' : g = x
    · subst hx'
      simp only [Finsupp.single_eq_same] at hx ⊢
      exact h hx
    · simp [hx'] at hx

end RepBelow

namespace Reference

/-- **Reduction to zero by an F4 matrix.** Let every row of `R` be a multiple
of a member of `G`, let `E` be an echelon list with the span of `R`, and let
`N` contain every echelon row whose leading monomial is not that of a nonzero
row of `R`. Then every member of the span has a standard representation over
`G ++ N` below any bound exceeding its leading monomial. -/
theorem repBelow_of_mem {G N R E : List (MvPolynomial σ K)}
    (hR : ∀ r ∈ R, ∃ g ∈ G, ∃ c, r = c * g) (hE : Echelon m E) (hspan : span E = span R)
    (hN : ∀ e ∈ E, (¬ ∃ r ∈ R, r ≠ 0 ∧ m.degree r = m.degree e) → e ∈ N)
    {p : MvPolynomial σ K} (hp : p ∈ span R) {d : m.syn}
    (hd : p ≠ 0 → m.toSyn (m.degree p) < d) :
    RepBelow m {x | x ∈ G ++ N} d p := by
  induction hdeg : m.toSyn (m.degree p) using WellFoundedLT.induction generalizing p with
  | _ a ih =>
    by_cases h0 : p = 0
    · subst h0; exact RepBelow.zero _
    rw [← hspan] at hp
    obtain ⟨e, he, hde⟩ := degree_mem m hE hp h0
    -- A row of the span with the leading monomial of `p`, carrying a single-term representation.
    obtain ⟨q, hqs, hq0, hqd, hrep⟩ : ∃ q ∈ span E, q ≠ 0 ∧ m.degree q = m.degree p ∧
        ∀ c : K, RepBelow m {x | x ∈ G ++ N} d (c • q) := by
      by_cases hr : ∃ r ∈ R, r ≠ 0 ∧ m.degree r = m.degree e
      · obtain ⟨r, hrR, hr0, hrd⟩ := hr
        obtain ⟨g, hg, c', rfl⟩ := hR r hrR
        refine ⟨c' * g, hspan ▸ mem_span_of_mem hrR, hr0, hrd.trans hde, fun c => ?_⟩
        rw [smul_eq_C_mul, ← mul_assoc]
        refine RepBelow.single (by simp [hg]) _ fun hz => ?_
        rw [mul_assoc, ← smul_eq_C_mul, m.degree_smul_of_isRegular (IsRegular.of_ne_zero
          (fun hc => hz (by rw [hc, map_zero, zero_mul, zero_mul]))), hrd, hde]
        exact hd h0
      · refine ⟨e, mem_span_of_mem he, hE.ne e he, hde, fun c => ?_⟩
        rw [smul_eq_C_mul]
        refine RepBelow.single (by simp [hN e he hr]) _ fun hz => ?_
        rw [← smul_eq_C_mul, m.degree_smul_of_isRegular (IsRegular.of_ne_zero
          (fun hc => hz (by rw [hc, map_zero, zero_mul]))), hde]
        exact hd h0
    set c := m.leadingCoeff p / m.leadingCoeff q
    have hc : c ≠ 0 :=
      div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr h0) (m.leadingCoeff_ne_zero_iff.mpr hq0)
    have hrest : p - c • q ∈ span R := by
      rw [← hspan]; exact Submodule.sub_mem _ hp (Submodule.smul_mem _ _ hqs)
    have hlt : p - c • q ≠ 0 → m.toSyn (m.degree (p - c • q)) < a := by
      intro hne
      rw [← hdeg]
      refine degree_sub_lt m ?_ ?_ hne
      · rw [m.degree_smul_of_isRegular (IsRegular.of_ne_zero hc), hqd]
      · rw [smul_eq_C_mul, m.leadingCoeff_mul, m.leadingCoeff_C,
          div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hq0)]
    have hsplit : p = (p - c • q) + c • q := by ring
    rw [hsplit]
    refine RepBelow.add ?_ (hrep c)
    by_cases hne : p - c • q = 0
    · rw [hne]; exact RepBelow.zero _
    exact ih _ (hlt hne) hrest (fun hne => (hlt hne).trans (hdeg ▸ hd h0)) rfl

end Reference
end HexGroebnerTheory
