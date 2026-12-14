/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringSound
public import HexCoveringsTheory.McCallum

/-!
# McCallum covering certificates

Soundness of covering-characterization certificates checked with McCallum's projection.

`Covering.checkRefutationWith .mcCallum` is sound (`Covering.checkRefutationMc_sound`), with the
path invariant `McGood` (`lifting_mcCallum`).

* `McFam`: McCallum's projection accepts a required family, and its members have constant order
  on the base, by the checked product identities (`mcFam_of_mem`).
* `McGood.exists_pair_delineation`: such a family, `{q}` or `{q, d}`, is delineated over the base,
  with analytic stack cells on which every member not nullified on the base has constant order.
  McCallum's lifting theorem delineates the dense family of the members not nullified on the
  base (`McGood.exists_delineation`), and the delineation is read back at the covering's indices
  (`TauCeti.Delineation.ofMembers`). The required families are then delineated (`famsOK_mc`).
* `child_mcGood`: a checked child extends the path to one satisfying `McGood`. A section is the
  graph of a root of its defining polynomial `d`, so a section of the stack of `{d}`, and of the
  stack of every required pair `{q, d}`; a member `q` of the child whose pair with `d` is omitted
  has no root over the base, so it has order `0` on the section. A sector is an open band over
  the base, on which no member of the child vanishes.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCADTheory

namespace HexCoveringsTheory

namespace Covering

open Hex.Coverings.Covering

variable {k : ℕ} {fam : List KPoly}

/-! ## The checked projections -/

theorem _root_.HexCADTheory.McSpec.sublist {fam' qs : List KPoly} (hs : McSpec k fam qs)
    (h : List.Sublist fam' fam) : McSpec k fam' qs := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  refine ⟨hs.arity, fun f hf ↦ hs.basis f (h.subset hf), fun f hf ↦ hs.coeff f (h.subset hf),
    fun f hf ↦ hs.discr f (h.subset hf), fun i j hij hj ↦ ?_⟩
  have hi : i < fam'.length := by omega
  have hei := he i
  have hej := he j
  rw [List.getElem?_eq_getElem hi] at hei
  rw [List.getElem?_eq_getElem hj] at hej
  obtain ⟨hi', hei'⟩ := List.getElem?_eq_some_iff.1 hei.symm
  obtain ⟨hj', hej'⟩ := List.getElem?_eq_some_iff.1 hej.symm
  have := hs.pair (e i) (e j) (e.strictMono hij) hj'
  rw [hei', hej'] at this
  exact this

/-- McCallum's projection accepts the local family `loc`, and the members of the accepted
projection have constant order on `S`. -/
def McFam (k : ℕ) (S : Set (Fin k → ℝ)) (loc : List KPoly) : Prop :=
  ∃ ps, McSpec k loc ps ∧ ∀ p ∈ ps, OrderConst S (kpoly k p)

variable {path : Cert.Path} {fams : List (List ℕ)} {req : List Cert.Prod}

/-- A required family whose projection is McCallum's projection of `loc` is checked by McCallum's
projection, with members of constant order on the base. -/
theorem mcFam_of_mem (hgood : McGood path k) (h : projOK .mcCallum path k fam fams req = true)
    {F : List ℕ} (hF : F ∈ fams) {loc : List KPoly}
    (hloc : ∀ ps, mcProjectionOf k fam F = some ps → Hex.CAD.Cert.mcProjection k loc = some ps) :
    McFam k (pathSet path k) loc := by
  simp only [projOK] at h
  split at h
  · rename_i qs hqs
    obtain ⟨qss, hqss, rfl⟩ := Option.map_eq_some_iff.1 hqs
    obtain ⟨ps, hps, he⟩ := exists_of_mapM hqss F hF
    have hs := mcSpec_of (hloc ps he)
    refine ⟨ps, hs, fun p hp ↦ ?_⟩
    have hmem : p ∈ qss.flatten.eraseDups :=
      List.mem_eraseDups.2 (List.mem_flatten.2 ⟨ps, hps, hp⟩)
    rcases Bool.or_eq_true_iff.1 h with h0 | hprods
    · obtain rfl : k = 0 := by simpa using h0
      intro x _ y _
      rw [Subsingleton.elim x y]
    · obtain ⟨pr, hpr⟩ := exists_prod_of_check hprods p hmem
      exact orderConst_of_check hpr hgood.arity (hs.arity p hp) hgood.order
  · contradiction

theorem mcFam_single (hgood : McGood path k) (h : projOK .mcCallum path k fam fams req = true)
    {q : ℕ} {f : KPoly} (hq : [q] ∈ fams) (hf : fam[q]? = some f) :
    McFam k (pathSet path k) [f] :=
  mcFam_of_mem hgood h hq fun ps hps ↦ by simpa [mcProjectionOf, hf] using hps

theorem mcFam_pair (hgood : McGood path k) (h : projOK .mcCallum path k fam fams req = true)
    {q d : ℕ} {f g : KPoly} (hqd : [q, d] ∈ fams) (hf : fam[q]? = some f)
    (hg : fam[d]? = some g) : McFam k (pathSet path k) [f, g] :=
  mcFam_of_mem hgood h hqd fun ps hps ↦ by simpa [mcProjectionOf, hf, hg] using hps

/-! ## Delineations of the required families -/

/-- A level member over the base, as the fibre of its real form. -/
theorem onBase_eq_rmember {S : Set (Fin k → ℝ)} (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    {i : ℕ} {f : KPoly} (hf : fam[i]? = some f) (x : S) :
    onBase fam S i x = (rmember k f).map (MvPolynomial.eval x.1) := by
  rw [fibre_rmember (harity f (List.mem_of_getElem? hf))]
  simp [onBase, famFibre, List.getD_eq_getElem?_getD, hf]

/-- **Delineation of a local family.** A local family `loc` checked by McCallum's projection
whose members are the level members at the indices `M` delineates them over the base, padded by
zeros: every stack cell is an analytic submanifold on which every member of `loc` not nullified
on the base has constant order. -/
theorem _root_.HexCADTheory.McGood.exists_delineation_of [Nonempty (pathSet path k)]
    (hgood : McGood path k) (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    {loc : List KPoly} (hloc : McFam k (pathSet path k) loc) (M : ℕ → Prop) [DecidablePred M]
    (hM : ∀ i, M i → ∃ f ∈ loc, fam[i]? = some f) (hM' : ∀ f ∈ loc, ∃ i, M i ∧ fam[i]? = some f)
    (hM0 : ∃ i, ¬M i) :
    ∃ D : Delineation fun i (x : pathSet path k) ↦
        if M i then onBase fam (pathSet path k) i x else 0,
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ f ∈ loc, (∃ x₀ ∈ pathSet path k, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0) →
          OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)) := by
  classical
  obtain ⟨ps, hs, hord⟩ := hloc
  set S := pathSet path k
  let NN (f : KPoly) : Prop := ∃ x₀ ∈ S, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0
  set loc' := loc.filter fun f ↦ decide (NN f) with hloc'
  have hsub : List.Sublist loc' loc := List.filter_sublist
  have hmem' {f : KPoly} : f ∈ loc' ↔ f ∈ loc ∧ NN f := by simp [loc']
  have hlocar : ∀ f ∈ loc, ∀ u ∈ f, u.1.length = k + 1 := fun f hf ↦ by
    obtain ⟨i, -, hi⟩ := hM' f hf
    exact harity _ (List.mem_of_getElem? hi)
  obtain ⟨D, hD⟩ := hgood.exists_delineation (fam := loc')
    (fun f hf ↦ hlocar f (hsub.subset hf)) (hs.sublist hsub) hord
    (fun f hf ↦ (hmem'.1 hf).2)
  have hP (j : ℕ) (hj : j < loc'.length) (x : S) :
      subBase loc' (List.range loc'.length) S j x = (rmember k loc'[j]).map (MvPolynomial.eval x.1) := by
    simp only [subBase, List.mem_range, hj, ite_true]
    exact onBase_eq_rmember (fun f hf ↦ hlocar f (hsub.subset hf))
      (List.getElem?_eq_getElem hj) x
  refine ⟨D.ofMembers _ (fun i ↦ ?_) (fun j ↦ ?_), fun E hE ↦ ?_⟩
  · by_cases hMi : M i
    · obtain ⟨f, hf, hfi⟩ := hM i hMi
      by_cases hnn : NN f
      · obtain ⟨j, hj, hjf⟩ := List.getElem_of_mem (hmem'.2 ⟨hf, hnn⟩)
        refine Or.inr ⟨j, funext fun x ↦ ?_⟩
        simp only [hMi, ite_true]
        rw [onBase_eq_rmember harity hfi, hP j hj, hjf]
      · refine Or.inl (funext fun x ↦ ?_)
        simp only [hMi, ite_true, Pi.zero_apply]
        rw [onBase_eq_rmember harity hfi]
        by_contra hne
        exact hnn ⟨x.1, x.2, hne⟩
    · exact Or.inl (funext fun x ↦ by simp [hMi])
  · by_cases hj : j < loc'.length
    · obtain ⟨i, hMi, hfi⟩ := hM' _ (hsub.subset (List.getElem_mem hj))
      refine ⟨i, funext fun x ↦ ?_⟩
      simp only [hMi, ite_true]
      rw [onBase_eq_rmember harity hfi, hP j hj]
    · obtain ⟨i, hMi⟩ := hM0
      exact ⟨i, funext fun x ↦ by simp [hMi, subBase, hj]⟩
  · obtain ⟨hE1, hE2⟩ := hD E hE
    exact ⟨hE1, fun f hf hnn ↦ hE2 f (hmem'.2 ⟨hf, hnn⟩)⟩

/-- **Delineation of a required family.** A required singleton `{q}` (`q = d`) or pair `{q, d}`
of a covering checked by McCallum's projection is delineated over the base: every stack cell is
an analytic submanifold on which `q` and `d` have constant order unless nullified on the
base. -/
theorem _root_.HexCADTheory.McGood.exists_pair_delineation [Nonempty (pathSet path k)]
    (hgood : McGood path k) (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (h : projOK .mcCallum path k fam fams req = true) {q d : ℕ} {f g : KPoly}
    (hf : fam[q]? = some f) (hg : fam[d]? = some g)
    (hF : (q = d ∧ [q] ∈ fams) ∨ pairOf q d ∈ fams) :
    ∃ D : Delineation fun i (x : pathSet path k) ↦
        if i = q ∨ i = d then onBase fam (pathSet path k) i x else 0,
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ i, (i = q ∨ i = d) → ∀ f', fam[i]? = some f' →
          (∃ x₀ ∈ pathSet path k, (rmember k f').map (MvPolynomial.eval x₀) ≠ 0) →
          OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f')) := by
  have hM0 : ∃ i, ¬(i = q ∨ i = d) := ⟨q + d + 1, by omega⟩
  have key {loc : List KPoly} (hloc : McFam k (pathSet path k) loc)
      (hM : ∀ i, (i = q ∨ i = d) → ∃ f ∈ loc, fam[i]? = some f)
      (hM' : ∀ f ∈ loc, ∃ i, (i = q ∨ i = d) ∧ fam[i]? = some f) :=
    hgood.exists_delineation_of harity hloc (fun i ↦ i = q ∨ i = d) hM hM' hM0
  have fin {loc : List KPoly}
      (hM : ∀ i, (i = q ∨ i = d) → ∃ f ∈ loc, fam[i]? = some f)
      (h : ∃ D : Delineation fun i (x : pathSet path k) ↦
        if i = q ∨ i = d then onBase fam (pathSet path k) i x else 0,
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ f ∈ loc, (∃ x₀ ∈ pathSet path k, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0) →
          OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f))) :
      ∃ D : Delineation fun i (x : pathSet path k) ↦
        if i = q ∨ i = d then onBase fam (pathSet path k) i x else 0,
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ i, (i = q ∨ i = d) → ∀ f', fam[i]? = some f' →
          (∃ x₀ ∈ pathSet path k, (rmember k f').map (MvPolynomial.eval x₀) ≠ 0) →
          OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f')) := by
    obtain ⟨D, hD⟩ := h
    refine ⟨D, fun E hE ↦ ⟨(hD E hE).1, fun i hi f' hf' hnn ↦ ?_⟩⟩
    obtain ⟨f'', hf'', hi'⟩ := hM i hi
    rw [hf', Option.some.injEq] at hi'
    subst hi'
    exact (hD E hE).2 _ hf'' hnn
  rcases hF with ⟨rfl, hq⟩ | hF
  · refine fin (loc := [f]) ?_ (key (mcFam_single hgood h hq hf) ?_ ?_)
    · rintro i (rfl | rfl) <;> exact ⟨f, by simp, hf⟩
    · rintro i (rfl | rfl) <;> exact ⟨f, by simp, hf⟩
    · intro f' hf'
      rw [List.mem_singleton] at hf'
      exact ⟨q, .inl rfl, hf'.symm ▸ hf⟩
  · unfold pairOf at hF
    split at hF
    · refine fin (loc := [f, g]) ?_ (key (mcFam_pair hgood h hF hf hg) ?_ ?_)
      · rintro i (rfl | rfl)
        · exact ⟨f, by simp, hf⟩
        · exact ⟨g, by simp, hg⟩
      · rintro i (rfl | rfl)
        · exact ⟨f, by simp, hf⟩
        · exact ⟨g, by simp, hg⟩
      · intro f' hf'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
        rcases hf' with rfl | rfl
        · exact ⟨q, .inl rfl, hf⟩
        · exact ⟨d, .inr rfl, hg⟩
    · refine fin (loc := [g, f]) ?_ (key (mcFam_pair hgood h hF hg hf) ?_ ?_)
      · rintro i (rfl | rfl)
        · exact ⟨f, by simp, hf⟩
        · exact ⟨g, by simp, hg⟩
      · rintro i (rfl | rfl)
        · exact ⟨f, by simp, hf⟩
        · exact ⟨g, by simp, hg⟩
      · intro f' hf'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
        rcases hf' with rfl | rfl
        · exact ⟨d, .inr rfl, hg⟩
        · exact ⟨q, .inl rfl, hf⟩

/-- **Required families.** Over a path satisfying `McGood`, the required families of a covering
checked by McCallum's projection are delineated over the base. -/
theorem famsOK_mc [Nonempty (pathSet path k)] (hgood : McGood path k)
    (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (h : projOK .mcCallum path k fam fams req = true) : FamsOK k fam (pathSet path k) fams where
  single hq hf := by
    obtain ⟨D, -⟩ := hgood.exists_pair_delineation harity h hf hf (.inl ⟨rfl, hq⟩)
    exact ⟨D⟩
  pair hF _ _ hf hg := by
    obtain ⟨D, -⟩ := hgood.exists_pair_delineation harity h hf hg (.inr hF)
    exact ⟨D⟩

end Covering

end HexCoveringsTheory
