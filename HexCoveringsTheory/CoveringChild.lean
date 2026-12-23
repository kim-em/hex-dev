/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringDelineation

/-!
Children of a covering-characterization certificate.

A child cell of the covering characterization is bounded by defining polynomials that need not
be in its subfamily, so the path extension `PathGood.snoc` of `Cert` certificates, which reads
the cell off a delineation of the subfamily, does not apply. `PathGood.snoc_of` extends a good
path by any cell of the level family over the base that is preconnected and on which every
member of the subfamily is sign-invariant.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set

namespace HexCoveringsTheory

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} {S : Set (Fin k → ℝ)}

/-- The set of a path extended by a cell is the image of the cell over the path's set,
appending the new coordinate. -/
theorem pathSet_append_eq_image_onBase (hk : path.length = k) {members : List ℕ}
    {cell : Cert.Cell} :
    pathSet (path ++ [⟨cell, fam, members⟩]) (k + 1) =
      snocCylinder (pathSet path k) '' cell.toCell.set (onBase fam (pathSet path k)) := by
  ext ρ
  constructor
  · intro h
    obtain ⟨hx, ht⟩ := init_mem_pathSet hk h
    refine ⟨(⟨Fin.init ρ, hx⟩, ρ (Fin.last k)), ?_, by simp [snocCylinder, Fin.snoc_init_self]⟩
    rw [mem_set_onBase]
    exact ht
  · rintro ⟨z, hz, rfl⟩
    rw [mem_set_onBase] at hz
    exact mem_pathSet_snoc hk z.1.2 hz

/-- **Extending a path.** A cell of the level family over a good path that is preconnected, and
on which every member of the subfamily is sign-invariant, extends it to a good path. -/
theorem PathGood.snoc_of (hgood : PathGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {members : List ℕ} {cell : Cert.Cell}
    (hconn : IsPreconnected (cell.toCell.set (onBase fam (pathSet path k))))
    (hsign : ∀ m ∈ members, SignInvariant (fun z : pathSet path k × ℝ ↦
      (onBase fam (pathSet path k) m z.1).eval z.2) (cell.toCell.set (onBase fam (pathSet path k)))) :
    PathGood (path ++ [⟨cell, fam, members⟩]) (k + 1) := by
  set S := pathSet path k
  have himage := pathSet_append_eq_image_onBase (fam := fam) (members := members) (cell := cell)
    hgood.length
  refine ⟨by simp [hgood.length], fun l hl f hf u hu ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact (hgood.arity l hl f hf u hu).trans (Nat.le_succ k)
    · rw [List.mem_singleton] at hl
      subst hl
      exact (hfam f hf u hu).le
  · rw [himage]
    exact hconn.image _ (continuous_snocCylinder S).continuousOn
  · obtain ⟨j, l, m, hj, hl, hm, hf⟩ := hx
    rcases Nat.lt_or_ge (j - 1) path.length with hjl | hjl
    · rw [List.getElem?_append_left hjl] at hl
      have hold := hgood.sign x ⟨j, l, m, hj, hl, hm, hf⟩
      have harity : ∀ u ∈ x.1, u.1.length ≤ k :=
        hgood.arity l (List.mem_of_getElem? hl) x.1 (List.mem_of_getElem? hf)
      rw [signInvariant_def] at hold ⊢
      intro ρ hρ ρ' hρ'
      have e (ρ : Fin (k + 1) → ℝ) :
          Kernel.evalPoly (List.ofFn ρ) x.1 = Kernel.evalPoly (List.ofFn (Fin.init ρ)) x.1 := by
        rw [← evalPoly_take _ harity, ofFn_take ρ (Nat.le_succ k)]
        rfl
      simp only [e]
      exact hold _ (init_mem_pathSet hgood.length hρ).1 _ (init_mem_pathSet hgood.length hρ').1
    · have hjl' : j - 1 = path.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hl
        contradiction
      rw [hjl', List.getElem?_append_right le_rfl, Nat.sub_self] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have hnew := hsign m hm
      rw [himage, signInvariant_image]
      convert hnew using 2 with z
      have hf' : fam.getD m [] = x.1 := by simp [List.getD_eq_getElem?_getD, hf]
      simp only [Function.comp_apply, snocCylinder, ofFn_snoc, onBase, famFibre, hf']
      rw [eval_fibre (by simpa using fun u hu ↦ (hfam _ (List.mem_of_getElem? hf) u hu).le)]

/-- The evaluation of a level member over the base is continuous on the cylinder. -/
theorem continuous_onBase (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) (m : ℕ) :
    Continuous fun z : S × ℝ ↦ (onBase fam S m z.1).eval z.2 := by
  by_cases hm : m < fam.length
  · have hf := harity _ (List.getElem_mem hm)
    have e (x : S) : onBase fam S m x =
        (member k fam[m]).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1) := by
      simp only [onBase, famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
        Option.getD_some]
      exact (map_finSuccEquiv_eq_fibre hf x.1).symm
    simp only [e]
    refine continuous_eval_of_continuous_coeff (R := ℝ) (d := (member k fam[m]).natDegree)
      (f := fun x : S ↦ (member k fam[m]).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1))
      (fun i _ ↦ ?_) (fun x ↦ Polynomial.natDegree_map_le)
    simp only [Polynomial.coeff_map]
    have hc := MvPolynomial.continuous_eval
      (MvPolynomial.map (Int.castRingHom ℝ) ((member k fam[m]).coeff i))
    refine (hc.comp continuous_subtypeVal).congr fun x ↦ ?_
    simp [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom]
  · have h0 (x : S) : onBase fam S m x = 0 := by
      simp [onBase, famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hm)]
    simp only [h0, Polynomial.eval_zero]
    exact continuous_const

/-- The region strictly between two continuous, strictly ordered functions over a preconnected
space is preconnected. -/
theorem isPreconnected_between {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x < g x) :
    IsPreconnected {z : X × ℝ | f z.1 < z.2 ∧ z.2 < g z.1} := by
  let θ : Fin 2 → X → ℝ := ![f, g]
  have hc : ∀ i, Continuous (θ i) := fun i ↦ by fin_cases i <;> simpa [θ]
  have hθ : ∀ x, StrictMono fun i ↦ θ i x := fun x ↦ by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i
    simpa [θ] using hfg x
  convert isPreconnected_sectorSet hc hθ 1 using 1
  ext z
  simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_two]
  simp [θ]

/-- The region strictly above a continuous function is preconnected. -/
theorem isPreconnected_above {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) : IsPreconnected {z : X × ℝ | f z.1 < z.2} := by
  let θ : Fin 1 → X → ℝ := ![f]
  have hc : ∀ i, Continuous (θ i) := fun i ↦ by fin_cases i; simpa [θ]
  have hθ : ∀ x, StrictMono fun i ↦ θ i x := fun x ↦ Subsingleton.strictMono _
  convert isPreconnected_sectorSet hc hθ 1 using 1
  ext z
  simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_one]
  simp [θ]

/-- The region strictly below a continuous function is preconnected. -/
theorem isPreconnected_below {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) : IsPreconnected {z : X × ℝ | z.2 < g z.1} := by
  let θ : Fin 1 → X → ℝ := ![g]
  have hc : ∀ i, Continuous (θ i) := fun i ↦ by fin_cases i; simpa [θ]
  have hθ : ∀ x, StrictMono fun i ↦ θ i x := fun x ↦ Subsingleton.strictMono _
  convert isPreconnected_sectorSet hc hθ 0 using 1
  ext z
  simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_one]
  simp [θ]

/-- **No root inside a sector, by counts.** Let `nlo x ≤ nhi x ≤ T x` count the distinct roots
of a member at or below the lower bound, below the upper bound, and in all, with `T` constant.
If each count is constant when its pair is required, the counts at the two bounding chain
points agree, and an omitted pair has no root on its side at its chain point, then `nlo = nhi`
everywhere: the member has no root strictly inside the sector. -/
theorem eq_of_counts {X : Type*} {nlo nhi T : X → ℕ} (hle : ∀ x, nlo x ≤ nhi x)
    (hT : ∀ x, nhi x ≤ T x) (hTc : ∀ x y, T x = T y) {plo phi : Prop}
    (hlo : plo → ∀ x y, nlo x = nlo y) (hhi : phi → ∀ x y, nhi x = nhi y) {xl xh : X}
    (hcheck : nhi xh = nlo xl) (holo : ¬plo → nlo xl = 0) (hohi : ¬phi → nhi xh = T xh) :
    ∀ x, nlo x = nhi x := by
  intro x
  by_cases hp : plo <;> by_cases hq : phi
  · have := hlo hp x xl; have := hhi hq x xh; omega
  · have := hlo hp x xl; have := hohi hq; have := hTc x xh; have := hle x; have := hT x; omega
  · have := hhi hq x xh; have := holo hp; have := hle x; omega
  · have := holo hp; have := hohi hq; have := hTc x xh; have := hle x; have := hT x; omega

/-- Let `Q ≠ 0`. If `Q` has as many distinct real roots at or below `l` as strictly below
`h`, then `Q` has no root `t` with `l < t < h`. -/
theorem not_isRoot_of_card_eq {Q : ℝ[X]} {l h : ℝ}
    (heq : (Q.roots.toFinset.filter (· ≤ l)).card = (Q.roots.toFinset.filter (· < h)).card)
    (hQ : Q ≠ 0) {t : ℝ} (hlt : l < t) (hth : t < h) : ¬Q.IsRoot t := by
  intro ht
  have hsub : Q.roots.toFinset.filter (· ≤ l) ⊂ Q.roots.toFinset.filter (· < h) := by
    refine Finset.ssubset_iff_of_subset (fun u hu ↦ ?_) |>.2 ⟨t, ?_, ?_⟩
    · simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans_lt (hlt.trans hth)⟩
    · simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ]
      exact ⟨ht, hth⟩
    · simp only [Finset.mem_filter, not_and, not_le]
      exact fun _ ↦ hlt
  exact absurd heq (Finset.card_lt_card hsub).ne

end HexCoveringsTheory
