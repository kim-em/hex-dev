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
path invariant `McGood` (`lifting_mcCallum`). `Covering.checkRefutationWith_sound_not` concludes a
universal statement from a refutation of its negation under either operator, as `nra` uses it.

* `McFam`: McCallum's projection accepts a required family, and its members have constant order
  on the base, by the checked product identities (`mcFam_of_mem`).
* `McGood.exists_pair_delineation`: such a family, `{q}` or `{q, d}`, is delineated over the base,
  with analytic stack cells on which every member not nullified on the base has constant order.
  McCallum's lifting theorem delineates the dense family of the members not nullified on the
  base (`McGood.exists_delineation`), and the delineation is read back at the covering's indices
  (`HexCoveringsTheory.Delineation.ofMembers`). The required families are then delineated
  (`famsOK_mc`).
* `child_mcGood`: a checked child extends the path to one satisfying `McGood`. A section is the
  graph of a root of its defining polynomial `d`, so a section of the stack of `{d}`, and of the
  stack of every required pair `{q, d}`; a member `q` of the child whose pair with `d` is omitted
  has no root over the base, so it has order `0` on the section. A sector is an open band over
  the base, on which no member of the child vanishes.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCoveringsTheory

namespace Covering

open Hex.Coverings.Covering

variable {k : ℕ} {fam : List KPoly}

/-! ## The checked projections -/

/-- McCallum's projection specification of `qs` for a family holds for every sublist of the
family. -/
theorem _root_.HexCoveringsTheory.McSpec.sublist {fam' qs : List KPoly}
    (hs : McSpec k fam qs)
    (h : List.Sublist fam' fam) : McSpec k fam' qs := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  refine ⟨⟨hs.arity, fun f hf ↦ hs.basis f (h.subset hf), fun f hf ↦ hs.discr f (h.subset hf),
    fun i j hij hj ↦ ?_⟩, fun f hf ↦ hs.coeff f (h.subset hf)⟩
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
    rw [mcProjections_eq] at hqss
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

/-- On a path satisfying `McGood`, if the McCallum projection check `projOK .mcCallum` accepts and
the singleton `[q]` is a required family with `fam[q]? = some f`, then McCallum's projection
accepts `[f]` and its members have constant order on the path's set (`McFam`). -/
private theorem mcFam_single (hgood : McGood path k)
    (h : projOK .mcCallum path k fam fams req = true)
    {q : ℕ} {f : KPoly} (hq : [q] ∈ fams) (hf : fam[q]? = some f) :
    McFam k (pathSet path k) [f] :=
  mcFam_of_mem hgood h hq fun ps hps ↦ by simpa [mcProjectionOf, hf] using hps

/-- On a path satisfying `McGood`, if the McCallum projection check `projOK .mcCallum` accepts and
the pair `[q, d]` is a required family with `fam[q]? = some f` and `fam[d]? = some g`, then
McCallum's projection accepts `[f, g]` and its members have constant order on the path's set
(`McFam`). -/
private theorem mcFam_pair (hgood : McGood path k) (h : projOK .mcCallum path k fam fams req = true)
    {q d : ℕ} {f g : KPoly} (hqd : [q, d] ∈ fams) (hf : fam[q]? = some f)
    (hg : fam[d]? = some g) : McFam k (pathSet path k) [f, g] :=
  mcFam_of_mem hgood h hqd fun ps hps ↦ by simpa [mcProjectionOf, hf, hg] using hps

/-! ## Delineations of the required families -/

/-- Let every member of `fam` have exponent lists of length `k + 1`, and let `fam[i]? = some f`.
Over each base point `x ∈ S`, the fibre of member `i` is `rmember k f` with its coefficients
evaluated at `x`. -/
private theorem onBase_eq_rmember {S : Set (Fin k → ℝ)}
    (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    {i : ℕ} {f : KPoly} (hf : fam[i]? = some f) (x : S) :
    onBase fam S i x = (rmember k f).map (MvPolynomial.eval x.1) := by
  rw [fibre_rmember (harity f (List.mem_of_getElem? hf))]
  simp [onBase, famFibre, List.getD_eq_getElem?_getD, hf]

/-- **Delineation of a local family.** A local family `loc` checked by McCallum's projection
whose members are the level members at the indices `M` delineates them over the base, padded by
zeros: every stack cell is an analytic submanifold on which every member of `loc` not nullified
on the base has constant order. -/
theorem _root_.HexCoveringsTheory.McGood.exists_delineation_of [Nonempty (pathSet path k)]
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
  refine ⟨Delineation.ofMembers D _ (fun i ↦ ?_) (fun j ↦ ?_), fun E hE ↦ ?_⟩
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
theorem _root_.HexCoveringsTheory.McGood.exists_pair_delineation [Nonempty (pathSet path k)]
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

/-! ## Children -/

/-- A factor of a path extended by one level is a factor of the original path or a member of the new
level's subfamily. -/
private theorem _root_.HexCoveringsTheory.IsFactor.append_mem {path : Cert.Path} {l : Cert.Level}
    {x : KPoly × ℕ} (h : IsFactor (path ++ [l]) x) :
    IsFactor path x ∨ ∃ m ∈ l.members, l.family[m]? = some x.1 := by
  obtain ⟨j, l', m, hj, hl, hm, hx⟩ := h
  by_cases hlt : j - 1 < path.length
  · rw [List.getElem?_append_left hlt] at hl
    exact Or.inl ⟨j, l', m, hj, hl, hm, hx⟩
  · rw [List.getElem?_append_right (by omega)] at hl
    have : j - 1 - path.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hl
      contradiction
    rw [this] at hl
    obtain rfl : l = l' := by simpa using hl
    exact Or.inr ⟨m, hm, hx⟩

/-- The real form of a member evaluated at a point of the cylinder is its fibre over the base point
evaluated at the last coordinate. -/
private theorem eval_symm_rmember {S : Set (Fin k → ℝ)} (f : KPoly) (z : S × ℝ) :
    MvPolynomial.eval (cylinder S z) ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)) =
      ((rmember k f).map (MvPolynomial.eval z.1.1)).eval z.2 := by
  rw [cylinder_def, MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]

/-- A member with no root on a region of the cylinder has order `0` throughout it. -/
private theorem orderConst_of_not_isRoot {S : Set (Fin k → ℝ)}
    (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {m : ℕ} (hm : m < fam.length)
    {C : Set (S × ℝ)} (h : ∀ z ∈ C, ¬(onBase fam S m z.1).IsRoot z.2) :
    OrderConst (cylinder S '' C) ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k fam[m])) := by
  have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hm
  have h0 {z : S × ℝ} (hz : z ∈ C) :
      ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k fam[m])).orderAt (cylinder S z) = 0 := by
    rw [MvPolynomial.orderAt_eq_zero_iff, eval_symm_rmember, ← onBase_eq_rmember harity hf]
    exact h z hz
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  rw [h0 hz, h0 hz']

/-- Constant order on a region of the cylinder, in Tau Ceti's coordinates, is constant order of
the term list on its rotation, in the certificate's. -/
private theorem orderConst_consToSnoc_image {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1)
    {E : Set (Fin (k + 1) → ℝ)}
    (h : OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f))) :
    OrderConst (consToSnoc k '' E) (kpoly (k + 1) f) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [← orderAt_symm_rmember hf, ← orderAt_symm_rmember hf]
  exact h v hv w hw

/-- **Bands are analytic.** The region of the cylinder over an analytic submanifold strictly
between optional continuous ends, ordered when both are finite, is an analytic submanifold of
one more dimension. -/
theorem isAnalyticSubmanifold_band {n d : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsAnalyticSubmanifold d S) {lo hi : Option (S → ℝ)}
    (hclo : ∀ r ∈ lo, Continuous r) (hchi : ∀ r ∈ hi, Continuous r)
    (hlt : ∀ r ∈ lo, ∀ r' ∈ hi, ∀ x, r x < r' x) :
    IsAnalyticSubmanifold (d + 1)
      (cylinder S '' {z : S × ℝ | (∀ r ∈ lo, r z.1 < z.2) ∧ ∀ r ∈ hi, z.2 < r z.1}) := by
  rcases lo with _ | f <;> rcases hi with _ | g
  · let θ : Fin 0 → S → ℝ := Fin.elim0
    convert isAnalyticSubmanifold_image_cylinder_sectorSet hS (θ := θ) (fun i ↦ i.elim0)
      (fun _ ↦ fun i ↦ i.elim0) 0 using 2
    ext z
    simp
  · let θ : Fin 1 → S → ℝ := ![g]
    have hc : ∀ i, Continuous (θ i) := fun i ↦ by fin_cases i; simpa [θ] using hchi g rfl
    convert isAnalyticSubmanifold_image_cylinder_sectorSet hS hc
      (fun _ ↦ Subsingleton.strictMono _) 0 using 2
    ext z
    simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_one]
    simp [θ]
  · let θ : Fin 1 → S → ℝ := ![f]
    have hc : ∀ i, Continuous (θ i) := fun i ↦ by fin_cases i; simpa [θ] using hclo f rfl
    convert isAnalyticSubmanifold_image_cylinder_sectorSet hS hc
      (fun _ ↦ Subsingleton.strictMono _) 1 using 2
    ext z
    simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_one]
    simp [θ]
  · let θ : Fin 2 → S → ℝ := ![f, g]
    have hc : ∀ i, Continuous (θ i) := fun i ↦ by
      fin_cases i
      · simpa [θ] using hclo f rfl
      · simpa [θ] using hchi g rfl
    have hθ : ∀ x, StrictMono fun i ↦ θ i x := fun x ↦ by
      refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
      fin_cases i
      simpa [θ] using hlt f rfl g rfl x
    convert isAnalyticSubmanifold_image_cylinder_sectorSet hS hc hθ 1 using 2
    ext z
    simp only [mem_ofPred_eq, mem_sectorSet, Fin.forall_fin_two]
    simp [θ]

/-- The bound function of a root of `d` is a root function of every delineation of a family
containing `d`. -/
theorem bound_eq_root {S : Set (Fin k → ℝ)} {q d : ℕ}
    (D : Delineation fun i (x : S) ↦ if i = q ∨ i = d then onBase fam S i x else 0) {a : ℕ}
    {x₀ : S} {s : ℝ} (hs : IsIndexedRoot (onBase fam S d x₀) a s) :
    ∃ j, bound fam S d a = D.root j := by
  have e (x : S) : (if d = q ∨ d = d then onBase fam S d x else 0) = onBase fam S d x := by simp
  obtain ⟨j, -, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D (k := d)
    (by rw [e]; exact hs)
  exact ⟨j, funext fun x ↦ bound_eq (by rw [← e]; exact (hdesc x _).2 rfl)⟩

section Child

variable {path : Cert.Path} {pts : List (Covering.Bound × Cert.Counts)} {children : List Node}
  {req : List Cert.Prod}

/-- **A child.** A checked child of a covering checked by McCallum's projection, over a path
satisfying `McGood`, extends it to a path satisfying `McGood`. -/
theorem child_mcGood (hgood : McGood path k) (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : projOK .mcCallum path k fam (required k fam pts children) req = true)
    (hfams : FamsOK k fam (pathSet path k) (required k fam pts children))
    (hpts : ∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
      Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true)
    {chain : List Covering.Bound} (hch : pts.map Prod.fst = chain) (hlo : Ordered k fam pts)
    {c : Node} (hc : c ∈ children) {cell : Covering.Cell} {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (cell, members, point)) {rc : Cert.Cell}
    (hres : cell.resolve chain = some rc) (hml : ∀ m ∈ members, m < fam.length)
    {cs : Cert.Counts} {y : List ℝ} (hy : PtOK path k cs y)
    (hsec : checkSector cs (k + 1) fam pts members cell = true)
    (hop : childOK .mcCallum fam members cs (k + 1) = true) :
    McGood (path ++ [⟨rc, fam, members⟩]) (k + 1) := by
  have hk := hgood.length
  have hx₀ := hy.mem hk
  have : Nonempty (pathSet path k) := ⟨⟨_, hx₀⟩⟩
  have hpg := child_good hgood.toPathGood harity hfams hpts hch hlo hc hhead hres hml hy hsec
  -- no member of the child is nullified on the base
  have hnz : ∀ m ∈ members, ∀ x, onBase fam (pathSet path k) m x ≠ 0 := by
    intro m hm x hx
    have hml' := hml m hm
    have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hml'
    simp only [childOK, List.all_eq_true] at hop
    have hcm := hop m hm
    simp only [hf] at hcm
    split at hcm
    · rename_i cnt hl
      have hcnt := hy.count hk hf hl
      have h0 := (hfams.single (mem_required_member hc (by rw [hhead]; exact hm)) hf).eq_zero hx
        ⟨_, hx₀⟩
      simp [hcnt.1.2 h0] at hcm
    · contradiction
  have hnn {m : ℕ} (hm : m ∈ members) {f : KPoly} (hf : fam[m]? = some f) :
      ∃ x₀ ∈ pathSet path k, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0 :=
    ⟨_, hx₀, by rw [← onBase_eq_rmember harity hf ⟨_, hx₀⟩]; exact hnz m hm _⟩
  have himage : pathSet (path ++ [⟨rc, fam, members⟩]) (k + 1) =
      consToSnoc k '' (cylinder (pathSet path k) '' rc.toCell.set (onBase fam (pathSet path k))) := by
    rw [pathSet_append_eq_image_onBase hk, snocCylinder_image]
  suffices h : (∃ e, IsAnalyticSubmanifold e
      (cylinder (pathSet path k) '' rc.toCell.set (onBase fam (pathSet path k)))) ∧
      ∀ m ∈ members, ∀ hm : m < fam.length,
        OrderConst (cylinder (pathSet path k) '' rc.toCell.set (onBase fam (pathSet path k)))
          ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k fam[m])) by
    refine ⟨hpg, ?_, fun x hx ↦ ?_⟩
    · obtain ⟨e, he⟩ := h.1
      exact ⟨e, himage ▸ isAnalyticSubmanifold_consToSnoc_image he⟩
    · rcases IsFactor.append_mem hx with hx | ⟨m, hm, hfm⟩
      · -- a factor of a lower level depends on the base coordinates only
        obtain ⟨l, hl, hf⟩ := hx.mem
        have harity' := hgood.arity l hl x.1 hf
        intro v hv v' hv'
        rw [kpoly_succ harity', MvPolynomial.orderAt_rename (Fin.castSucc_injective _),
          MvPolynomial.orderAt_rename (Fin.castSucc_injective _)]
        exact hgood.order x hx _ (init_mem_pathSet hk hv).1 _ (init_mem_pathSet hk hv').1
      · have hml' := hml m hm
        have hx1 : x.1 = fam[m] := by
          simpa [List.getElem?_eq_getElem hml'] using hfm.symm
        rw [himage, hx1]
        exact orderConst_consToSnoc_image (harity _ (List.getElem_mem hml')) (h.2 m hm hml')
  rcases cell with i | ⟨lo, hi⟩
  · obtain ⟨hi, rfl⟩ := resolve_section hch hres
    rw [section_set hgood.toPathGood hfams hpts hi]
    obtain ⟨yd, hyd, hroot⟩ := hpts _ (List.getElem_mem hi)
    obtain ⟨g, hg⟩ := exists_of_isRootOf hroot
    have hs := hyd.isRootOf hk hroot
    -- the section is a section of every delineated family containing its defining polynomial
    have hstack {q : ℕ} (D : Delineation fun j (x : pathSet path k) ↦
        if j = q ∨ j = pts[i].1.member then onBase fam (pathSet path k) j x else 0) :
        cylinder (pathSet path k) '' range (fun x ↦ (x, chainBound fam (pathSet path k) pts i x)) ∈
          stackCells (pathSet path k) D.root := by
      obtain ⟨j, hj⟩ := bound_eq_root D hs
      rw [chainBound_eq hi, hj, ← sectionSet_eq_range]
      exact image_cylinder_sectionSet_mem_stackCells j
    obtain ⟨Dd, hDd⟩ := hgood.exists_pair_delineation harity hproj hg hg
      (.inl ⟨rfl, mem_required_def hi⟩)
    have hE := hDd _ (hstack Dd)
    refine ⟨hE.1, fun m hm hml' ↦ ?_⟩
    have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hml'
    by_cases hmd : m = pts[i].1.member
    · exact hE.2 m (.inl hmd) _ hf (hnn hm hf)
    by_cases hcond : (rootAtOrBelow (Cert.lookup pts[i].2 (k + 1) fam[m]) ||
        rootAtOrAbove (Cert.lookup pts[i].2 (k + 1) fam[m])) = true
    · -- the pair of `m` with the defining polynomial is required
      have hF := mem_required_within hc hhead hm hf (List.getElem?_eq_getElem hi)
        (.inl ⟨rfl, hcond⟩) (Ne.symm hmd)
      obtain ⟨Dp, hDp⟩ := hgood.exists_pair_delineation harity hproj hf hg (.inr hF)
      exact (hDp _ (hstack Dp)).2 m (.inl rfl) _ hf (hnn hm hf)
    · -- the pair is omitted: `m` has no root over the base
      refine orderConst_of_not_isRoot harity hml' ?_
      rintro _ ⟨x, rfl⟩
      have hP := hfams.single (mem_required_member hc (by rw [hhead]; exact hm)) hf
      cases hl : Cert.lookup pts[i].2 (k + 1) fam[m] with
      | none => simp [hl, rootAtOrBelow] at hcond
      | some cnt =>
        have hcnt := count_chain hgood.toPathGood hi hyd hroot hf hl
        have hzero : cnt.zero = false := by
          cases h : cnt.zero
          · rfl
          · exact absurd (hcnt.1.1 h) (hnz m hm _)
        obtain ⟨htot, -, -⟩ := hcnt.2 (hnz m hm _)
        simp only [hl, rootAtOrBelow, rootAtOrAbove, hzero, Bool.not_false, Bool.true_and,
          Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcond
        have h0 : (onBase fam (pathSet path k) m ⟨bx k yd, hyd.mem hk⟩).roots.toFinset.card = 0 := by
          omega
        refine eq_zero_of_card_roots (hnz m hm x) ?_ _
        rw [hP.card_roots x ⟨bx k yd, hyd.mem hk⟩]
        exact h0
  · obtain ⟨hlo', hhi', hord, LO, HI, hLO, hHI, rfl⟩ := resolve_sector hch hres
    rw [sector_set hgood.toPathGood hfams hpts hLO hHI]
    obtain ⟨e, he⟩ := hgood.analytic
    refine ⟨⟨e + 1, isAnalyticSubmanifold_band he ?_ ?_ ?_⟩, fun m hm hml' ↦ ?_⟩
    · simp only [Option.forall_mem_map]
      intro l hl
      rw [chainBound_eq (hlo' l hl)]
      exact (chain_bound hgood.toPathGood hfams hpts _).1
    · simp only [Option.forall_mem_map]
      intro j hj
      rw [chainBound_eq (hhi' j hj)]
      exact (chain_bound hgood.toPathGood hfams hpts _).1
    · simp only [Option.forall_mem_map]
      intro l hl j hj x
      rw [chainBound_eq (hlo' l hl), chainBound_eq (hhi' j hj)]
      exact chain_lt hgood.toPathGood hfams hpts hlo (hord l hl j hj) (hhi' j hj) x
    · exact orderConst_of_not_isRoot harity hml' fun z hz ↦
        child_sector_not_isRoot hgood.toPathGood hfams hpts hlo hc hhead hlo' hhi' hord hy hsec hm
          hml' (hnz m hm) z hz

end Child

/-! ## Soundness -/

/-- Paths satisfying `McGood` lift through the coverings checked with McCallum's projection. -/
theorem lifting_mcCallum : Lifting .mcCallum McGood where
  pathGood h := h.toPathGood
  nil := ⟨pathGood_nil, ⟨0, isAnalyticSubmanifold_pathSet_nil⟩, fun x hx ↦ by
    obtain ⟨j, l, m, -, hl, -⟩ := hx
    simp at hl⟩
  fams hgood harity hne h := by
    have := hne
    exact famsOK_mc hgood harity h
  child hgood harity hproj hfams hpts hch hlo hc hhead hres hml hy hsec hop :=
    child_mcGood hgood harity hproj hfams hpts hch hlo hc hhead hres hml hy hsec hop

/-- **Refutation soundness with McCallum's projection.** A covering-characterization refutation
accepted by `Covering.checkRefutationWith .mcCallum n φ` shows that the kernel formula `φ` has no
real solution. -/
theorem checkRefutationMc_sound {n : ℕ} {φ : Kernel.Body} {cert : RefutationCert}
    (h : checkRefutationWith .mcCallum n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ :=
  checkRefutationWith_sound lifting_mcCallum h

/-- **Refutation soundness for shared formulas, for either operator.** A
covering-characterization refutation of `¬ φ` accepted by `Covering.checkRefutationWith op`
proves `φ` everywhere. -/
theorem checkRefutationWith_sound_not {op : Operator} {n : ℕ} {φ : QF n} {cert : RefutationCert}
    (h : checkRefutationWith op n (QF.not φ).kernelBody cert = true) (ρ : Fin n → ℝ) :
    φ.toProp ρ := by
  by_contra hρ
  have hρ' := (QF.kernel_correct (.not φ) ρ).2 hρ
  cases op
  · exact checkRefutationWith_sound lifting_collins h ⟨ρ, hρ'⟩
  · exact checkRefutationMc_sound h ⟨ρ, hρ'⟩

/-! Trust-surface check. -/

/--
info: 'HexCoveringsTheory.Covering.checkRefutationMc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkRefutationMc_sound

/--
info: 'HexCoveringsTheory.Covering.checkRefutationWith_sound_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkRefutationWith_sound_not

end Covering

end HexCoveringsTheory
