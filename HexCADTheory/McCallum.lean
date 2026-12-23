/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.McCallum
public import HexCADTheory.Cert

/-!
# Soundness of McCallum certificates

McCallum's operator is sound (`levelSound_mcCallum`). McCallum's lifting itself is in
`HexCoveringsTheory.McCallum`.

* `McSpec.exists_fibre_ne_zero`: below the root, the cover's fibre witnesses give every member a
  coefficient nonzero at the parent sample; over `ℝ⁰` a member's fibre is obtained by
  evaluating its coefficients at the unique point, which keeps it nonzero. With
  `McSpec.map_eval_ne_zero`, by which the coefficients have constant order on the base, no
  member is nullified on the base.
* `levelSound_mcCallum`: each child is the rotation of a stack cell of `McGood.exists_delineation`
  (`exists_stackCell_pathSet_append`), which re-establishes `McGood`: new members through
  `orderAt_symm_rmember`, lower ones through `kpoly_succ`.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCADTheory

variable {k : ℕ} {fam qs : List KPoly} {S : Set (Fin k → ℝ)} {path : Cert.Path}

/-- **A fibre at a sample.** Below the root, a checked McCallum cover gives every member a
coefficient that is nonzero at the parent sample, a point of the base; over `ℝ⁰` a member's
fibre is obtained by evaluating its coefficients at the unique point, which keeps it
nonzero. -/
theorem McSpec.exists_fibre_ne_zero (hs : McSpec k fam qs)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) (hlen : path.length = k)
    {parent : Option LiteralSample} {fs : List Hex.CAD.Cert.Fibre} {famL : List KPoly}
    (hP : ParentOK path k parent)
    (h : Hex.CAD.Cert.fibreFamily .mcCallum parent k fam fs = some famL)
    (hne : Nonempty (pathSet path k)) :
    ∀ f ∈ fam, ∃ x₀ ∈ pathSet path k, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0 := by
  intro f hf
  cases parent with
  | none =>
    have hk : k = 0 := hP
    subst hk
    obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    refine ⟨x₀, hx₀, ?_⟩
    have hinj : Function.Injective (MvPolynomial.eval x₀ : MvPolynomial (Fin 0) ℝ → ℝ) := by
      rw [← MvPolynomial.coe_aeval_eq_eval]
      exact MvPolynomial.aeval_injective_iff_of_isEmpty.2 (algebraMap ℝ ℝ).injective
    rw [Ne, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt (n := 0) (hs.natDegree_pos hf)
  | some P =>
    dsimp only [Hex.CAD.Cert.fibreFamily] at h
    split at h
    swap
    · contradiction
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨hlen', hall⟩ := hc
    obtain ⟨e, he⟩ := exists_mem_zip hlen' hf
    have hw : Hex.CAD.Cert.nonzeroAt P k f e = true := (hall _ he).2
    simp only [Hex.CAD.Cert.nonzeroAt, Bool.and_eq_true, bne_iff_ne] at hw
    obtain ⟨hsign, hw0⟩ := hw
    obtain ⟨hPlen, hcs, I, θ, hI, hθ, hin⟩ := hP
    set q := MvPoly.Kernel.normalize (Hex.CAD.Cert.bucket k e.deg f)
    have hb : ∀ t ∈ Hex.CAD.Cert.bucket k e.deg f, t.1.length = k :=
      length_bucket fun u hu ↦ by simp [hfam f hf u hu]
    have hq : ∀ t ∈ q, t.1.length = P.coords.length := fun t ht ↦
      ((MvPoly.Kernel.normalize_canonical hb).1 t ht).trans hPlen.symm
    have hsgn := LiteralSample.checkSign_sound hI hθ hcs hq hsign
    set y := samplePoint P.coords θ
    have hy : y.length = k := by simp [y, samplePoint, hPlen]
    refine ⟨bx k y, bx_mem hlen hy.ge hin, fun h0 ↦ hw0 ?_⟩
    have hql : ∀ t ∈ q, t.1.length ≤ k := fun t ht ↦ (hq t ht).trans_le hPlen.le
    have hc := congrArg (·.coeff e.deg) h0
    simp only [coeff_map, coeff_zero, coeff_rmember, ← kpoly_bucket (hfam f hf)] at hc
    rw [← kpoly_normalize hb, show MvPoly.Kernel.normalize (Hex.CAD.Cert.bucket k e.deg f) = q
      from rfl, eval_kpoly hql, ofFn_bx hy.ge,
      List.take_of_length_le hy.le] at hc
    rw [hsgn]
    simp [sgn, q, hc]

/-- **McCallum's operator is sound**, with the invariant `McGood`. -/
theorem levelSound_mcCallum : LevelSound .mcCallum fun path σ k ↦ σ = path ∧ McGood path k where
  semGood h := h.1 ▸ h.2.toPathGood.semGood
  nil := ⟨rfl, levelSound_collins.nil.2, ⟨0, isAnalyticSubmanifold_pathSet_nil⟩, fun x hx ↦ by
    obtain ⟨j, l, m, -, hl, -⟩ := hx
    simp at hl⟩
  step {path σ k fam famL proj parent fs} hG hfam hproj hP hff members hmem hne := by
    obtain ⟨hσ, hgood⟩ := hG
    subst σ
    have hL := fibreFamily_eq (by decide) hff
    subst famL
    obtain rfl : members = List.range fam.length := by simpa using hmem
    simp only [Hex.CAD.Cert.projOK] at hproj
    split at hproj
    · rename_i qs hqs
      have hs := mcSpec_of hqs
      have hord : ∀ q ∈ qs, OrderConst (pathSet path k) (kpoly k q) := fun q hq ↦ by
        obtain ⟨pr, hpr⟩ := exists_prod_of_check hproj q hq
        exact orderConst_of_check hpr hgood.arity (hs.arity q hq) hgood.order
      obtain ⟨D, hD⟩ := hgood.exists_delineation hfam hs hord
        (McSpec.exists_fibre_ne_zero hs hfam hgood.length hP hff hne)
      refine ⟨⟨Delineation.rootStack D⟩, fun {cell x₀} hbounds hvalid ↦ ?_⟩
      obtain ⟨E, hE, heq⟩ :=
        exists_stackCell_pathSet_append hgood.length hbounds (Delineation.rootStack D) hvalid
      obtain ⟨⟨e, he⟩, hEord⟩ := hD E hE
      refine ⟨rfl, hgood.toPathGood.snoc hfam hbounds D hvalid,
        ⟨e, heq ▸ isAnalyticSubmanifold_consToSnoc_image he⟩, fun x hx ↦ ?_⟩
      rcases IsFactor.append hx with hx | hx
      · obtain ⟨l, hl, hf⟩ := hx.mem
        have harity := hgood.arity l hl x.1 hf
        intro y hy y' hy'
        rw [kpoly_succ harity, MvPolynomial.orderAt_rename (Fin.castSucc_injective _),
          MvPolynomial.orderAt_rename (Fin.castSucc_injective _)]
        exact hgood.order x hx _ (init_mem_pathSet hgood.length hy).1 _
          (init_mem_pathSet hgood.length hy').1
      · rw [heq]
        rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
        rw [← orderAt_symm_rmember (hfam _ hx), ← orderAt_symm_rmember (hfam _ hx)]
        exact hEord _ hx z hz z' hz'
    · simp at hproj

end HexCADTheory
