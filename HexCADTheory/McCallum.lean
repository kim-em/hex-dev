/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Order
public import HexCADTheory.Cert
public import HexCADTheory.Analytic
public import HexResultantTheory.Primitive
public import TauCeti.Geometry.RealAlgebraic.Projection.McCallum.Lifting

/-!
# Soundness of McCallum certificates

McCallum's operator is sound (`levelSound_mcCallum`), so `checkQE_sound` holds for every
operator a certificate can carry.

* `McSpec`, `mcSpec_of`: what `Hex.CAD.Cert.mcProjection` accepts. Every member's dense view has
  positive degree and a nonzero integer constant coefficient; every nonzero coefficient, every
  `Res(f, f′)` of a member of degree at least two, and every `Res(f, g)` of a pair of members is
  a projection member, the resultants nonzero.
* `McSpec.isSquarefreeBasis`: the members, as real polynomials (`mcBasis`), are a squarefree
  basis of themselves. The constant coefficient makes each primitive, and the nonzero resultants
  then give squarefree and relatively prime (`HexResultantTheory.Primitive`).
* `McSpec.orderConst_mcCallumProjection`: every member of Tau Ceti's McCallum projection of the
  basis has constant order where the checked projection members do. Contents are `1`, zero
  coefficients have order `⊤` everywhere, `Res(f, f′) = ±lc(f) · disc(f)` with `lc(f) ≠ 0`, a
  linear member's discriminant is `1`, and swapped pairs differ by a sign.
* `McGood`: the path invariant, `PathGood` with an analytic base on which every path factor has
  constant order. Through the product witnesses, the checked projection members then have
  constant order (`orderConst_of_check`), and Tau Ceti's lifting theorem delineates the family
  with analytic, order-invariant stack cells (`McGood.exists_delineation`). Each child is the
  rotation of such a cell (`exists_stackCell_pathSet_append`), which re-establishes `McGood`:
  new members through `orderAt_symm_rmember`, lower ones through `kpoly_succ`.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCADTheory

variable {k : ℕ}

/-- The checker's natural-number casts are the theory's. -/
theorem instNatCast_eq :
    (MvPoly.instNatCast : NatCast (RealFormula.Poly k)) = HexMvPolyTheory.instNatCastMvPoly := by
  have h (n : ℕ) : (MvPoly.instNatCast : NatCast (RealFormula.Poly k)).natCast n =
      HexMvPolyTheory.instNatCastMvPoly.natCast n := by
    rcases n with _ | _ | n
    · exact MvPoly.C_zero.symm
    · rfl
    · rfl
  cases h' : (MvPoly.instNatCast : NatCast (RealFormula.Poly k))
  rw [h'] at h
  cases h'' : (HexMvPolyTheory.instNatCastMvPoly : NatCast (RealFormula.Poly k))
  rw [h''] at h
  exact congrArg NatCast.mk (funext h)

/-- The derivative as the checker computes it. -/
abbrev derivK (v : DensePoly (RealFormula.Poly k)) : DensePoly (RealFormula.Poly k) :=
  @DensePoly.derivative _ _ _ MvPoly.instNatCast _ v

theorem derivK_eq (v : DensePoly (RealFormula.Poly k)) : derivK v = v.derivative := by
  unfold derivK
  rw [instNatCast_eq]

/-- The checker's resultant of two dense views, at index `0` and their actual degrees. -/
abbrev res (f g : DensePoly (RealFormula.Poly k)) : KPoly :=
  MvPoly.Kernel.toList
    (DensePoly.Subresultant.pscWith Poly.detSquare f.natDegree g.natDegree 0 f g)

/-- What the checked McCallum projection `qs` of a level family `fam` provides. -/
structure McSpec (k : ℕ) (fam qs : List KPoly) : Prop where
  arity : ∀ q ∈ qs, Arity k q
  basis : ∀ f ∈ fam, 0 < (view k f).natDegree ∧
    ∃ j ≤ (view k f).natDegree, Hex.CAD.Cert.isUnitK (MvPoly.Kernel.toList ((view k f).coeff j))
  coeff : ∀ f ∈ fam, ∀ j ≤ (view k f).natDegree, MvPoly.Kernel.toList ((view k f).coeff j) ≠ [] →
    MvPoly.Kernel.toList ((view k f).coeff j) ∈ qs
  discr : ∀ f ∈ fam, 2 ≤ (view k f).natDegree →
    res (view k f) (derivK (view k f)) ≠ [] ∧ res (view k f) (derivK (view k f)) ∈ qs
  pair : ∀ i j (hij : i < j) (hj : j < fam.length),
    res (view k fam[i]) (view k fam[j]) ≠ [] ∧ res (view k fam[i]) (view k fam[j]) ∈ qs

theorem zip_map_self {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map fun a ↦ (a, g a) := by
  induction l <;> simp [*]

theorem mcSpec_of {fam qs : List KPoly} (h : Hex.CAD.Cert.mcProjection k fam = some qs) :
    McSpec k fam qs := by
  unfold Hex.CAD.Cert.mcProjection at h
  simp only [views_eq, zip_map_self] at h
  split at h
  · contradiction
  rename_i hall
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_map, List.all_eq_true,
    Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.any_map, List.any_eq_true,
    List.mem_range] at hall
  rw [Option.map_eq_some_iff] at h
  obtain ⟨rs, hrs, rfl⟩ := h
  have hnz {fg : DensePoly (RealFormula.Poly k) × DensePoly (RealFormula.Poly k)} {r : KPoly}
      (h : (if (res fg.1 fg.2).isEmpty = true then none else some (res fg.1 fg.2)) = some r) :
      r = res fg.1 fg.2 ∧ res fg.1 fg.2 ≠ [] := by
    split at h
    · contradiction
    · rename_i hne
      exact ⟨(Option.some.inj h).symm, by simpa using hne⟩
  -- every argument's resultant is nonzero and stored
  have harg {fg} (hfg : fg ∈ Hex.CAD.Cert.mcArgs (fam.map (view k))) :
      res fg.1 fg.2 ≠ [] ∧ res fg.1 fg.2 ∈ rs := by
    obtain ⟨r, hr, he⟩ := exists_of_mapM hrs fg hfg
    obtain ⟨rfl, hne⟩ := hnz he
    exact ⟨hne, hr⟩
  refine ⟨fun q hq ↦ ?_, fun f hf ↦ ?_, fun f hf j hj hne ↦ ?_, fun f hf h2 ↦ ?_,
    fun i j hij hj ↦ ?_⟩
  · rw [List.mem_eraseDups, List.mem_append, List.mem_filter, List.mem_flatten] at hq
    rcases hq with ⟨⟨l, hl, hql⟩, -⟩ | hq
    · simp only [List.mem_map] at hl
      obtain ⟨v, -, rfl⟩ := hl
      simp only [List.mem_map] at hql
      obtain ⟨j, -, rfl⟩ := hql
      exact (MvPoly.Kernel.toList_canonical _).1
    · obtain ⟨fg, -, he⟩ := mem_of_mapM hrs q hq
      obtain ⟨rfl, -⟩ := hnz he
      exact (MvPoly.Kernel.toList_canonical _).1
  · obtain ⟨hd, j, hj, hu⟩ := hall f hf
    exact ⟨hd, j, by omega, hu⟩
  · rw [List.mem_eraseDups, List.mem_append, List.mem_filter, List.mem_flatten]
    refine Or.inl ⟨⟨_, List.mem_map.2 ⟨view k f, List.mem_map.2 ⟨f, hf, rfl⟩, rfl⟩,
      List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩, by simpa using hne⟩
  · have := harg (fg := (view k f, derivK (view k f))) (by
      rw [Hex.CAD.Cert.mcArgs]
      exact List.mem_append_left _
        (List.mem_filterMap.2 ⟨view k f, List.mem_map.2 ⟨f, hf, rfl⟩, by simp [h2]⟩))
    exact ⟨this.1, List.mem_eraseDups.2 (List.mem_append_right _ this.2)⟩
  · have hi : i < fam.length := by omega
    have := harg (fg := (view k fam[i], view k fam[j])) (by
      rw [Hex.CAD.Cert.mcArgs]
      exact List.mem_append_right _
        (List.mem_flatMap.2 ⟨(view k fam[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]),
          List.mem_map.2 ⟨view k fam[j], List.mem_iff_getElem?.2 ⟨j - (i + 1), by
            simp [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, hj]⟩, rfl⟩⟩))
    exact ⟨this.1, List.mem_eraseDups.2 (List.mem_append_right _ this.2)⟩

/-! ## The basis -/

theorem unitCoeff {p : RealFormula.Poly k}
    (h : Hex.CAD.Cert.isUnitK (MvPoly.Kernel.toList p) = true) :
    ∃ c : ℤ, c ≠ 0 ∧ toReal k p = MvPolynomial.C (c : ℝ) := by
  have hcan := MvPoly.Kernel.toList_canonical p
  rw [← kpoly_toList]
  generalize MvPoly.Kernel.toList p = l at h hcan
  unfold Hex.CAD.Cert.isUnitK at h
  split at h
  · rename_i e c
    refine ⟨c, hcan.2.2 _ (List.mem_singleton_self _),
      kpoly_const ?_ (hcan.1 _ (List.mem_singleton_self _))⟩
    simpa using h
  · contradiction

theorem resultant_rmember (f g : KPoly) :
    resultant (rmember k f) (rmember k g) = kpoly k (res (view k f) (view k g)) := by
  rw [rmember_eq, rmember_eq, resultant_map_toReal, kpoly_toList]

theorem resultant_derivative_rmember (f : KPoly) :
    resultant (rmember k f) (derivative (rmember k f)) =
      kpoly k (res (view k f) (derivK (view k f))) := by
  rw [derivative_rmember, rmember_eq, ← derivK_eq, resultant_map_toReal, kpoly_toList]

theorem kpoly_res_ne_zero {P Q : DensePoly (RealFormula.Poly k)} (h : res P Q ≠ []) :
    kpoly k (res P Q) ≠ 0 := by
  rw [kpoly_toList, ← map_zero (toReal k)]
  intro he
  apply h
  unfold res
  rw [toReal_injective he]
  rfl

variable {fam qs : List KPoly} {S : Set (Fin k → ℝ)}

theorem McSpec.orderConst_coeff (hs : McSpec k fam qs)
    (hord : ∀ q ∈ qs, OrderConst S (kpoly k q)) {f : KPoly} (hf : f ∈ fam) (i : ℕ) :
    OrderConst S ((rmember k f).coeff i) := by
  by_cases hi : i ≤ (rmember k f).natDegree
  · rw [natDegree_rmember] at hi
    rw [coeff_rmember]
    by_cases hne : MvPoly.Kernel.toList ((view k f).coeff i) = []
    · rw [eq_zero_of_toList_eq_nil hne, map_zero]
      exact orderConst_zero
    · rw [← kpoly_toList]
      exact hord _ (hs.coeff f hf i hi hne)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact orderConst_zero

theorem McSpec.natDegree_pos (hs : McSpec k fam qs) {f : KPoly} (hf : f ∈ fam) :
    0 < (rmember k f).natDegree := by
  rw [natDegree_rmember]
  exact (hs.basis f hf).1

theorem McSpec.orderConst_discr (hs : McSpec k fam qs)
    (hord : ∀ q ∈ qs, OrderConst S (kpoly k q)) {f : KPoly} (hf : f ∈ fam) :
    OrderConst S (rmember k f).discr := by
  set b := rmember k f
  have hd : 0 < b.natDegree := hs.natDegree_pos hf
  rcases Nat.lt_or_ge b.natDegree 2 with h1 | h2
  · rw [discr_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 (by omega))]
    exact orderConst_one
  · have hR : OrderConst S (resultant b (derivative b)) := by
      rw [resultant_derivative_rmember]
      exact hord _ (hs.discr f hf (by rw [← natDegree_rmember]; exact h2)).2
    have e := resultant_deriv (f := b) (natDegree_pos_iff_degree_pos.1 hd)
    rw [← natDegree_derivative] at e
    rw [e, mul_assoc] at hR
    have hlc0 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hd)
    refine OrderConst.of_mul_left hlc0 (hs.orderConst_coeff hord hf _)
      (OrderConst.of_associated ?_ hR)
    exact (associated_unit_mul_left _ _ (isUnit_neg_one.pow _)).symm

theorem McSpec.resultant_derivative_ne_zero (hs : McSpec k fam qs) {f : KPoly} (hf : f ∈ fam) :
    resultant (rmember k f) (derivative (rmember k f)) ≠ 0 := by
  set b := rmember k f
  have hd : 0 < b.natDegree := hs.natDegree_pos hf
  rcases Nat.lt_or_ge b.natDegree 2 with h1 | h2
  · have e := resultant_deriv (f := b) (natDegree_pos_iff_degree_pos.1 hd)
    rw [← natDegree_derivative,
      discr_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 (by omega))] at e
    rw [e, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hd))
  · rw [resultant_derivative_rmember]
    exact kpoly_res_ne_zero (hs.discr f hf (by rw [← natDegree_rmember]; exact h2)).1

theorem McSpec.orderConst_resultant (hs : McSpec k fam qs)
    (hord : ∀ q ∈ qs, OrderConst S (kpoly k q)) {i j : ℕ} (hi : i < fam.length)
    (hj : j < fam.length) (hij : i ≠ j) :
    OrderConst S (resultant (rmember k fam[i]) (rmember k fam[j])) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [resultant_rmember]
    exact hord _ (hs.pair i j h hj).2
  · rw [resultant_comm]
    refine OrderConst.of_associated (associated_unit_mul_left _ _ (isUnit_neg_one.pow _)) ?_
    rw [resultant_rmember]
    exact hord _ (hs.pair j i h hi).2

theorem McSpec.isPrimitive (hs : McSpec k fam qs) {f : KPoly} (hf : f ∈ fam) :
    (rmember k f).IsPrimitive := by
  obtain ⟨-, j, -, hu⟩ := hs.basis f hf
  obtain ⟨c, hc, he⟩ := unitCoeff hu
  refine isPrimitive_of_isUnit_coeff (i := j) ?_
  rw [coeff_rmember, he]
  exact (Int.cast_ne_zero.2 hc).isUnit.map _

theorem McSpec.map_eval_ne_zero (hs : McSpec k fam qs) {f : KPoly} (hf : f ∈ fam)
    (x : Fin k → ℝ) : (rmember k f).map (MvPolynomial.eval x) ≠ 0 := by
  obtain ⟨-, j, -, hu⟩ := hs.basis f hf
  obtain ⟨c, hc, he⟩ := unitCoeff hu
  intro h
  have := congrArg (·.coeff j) h
  simp only [coeff_map, coeff_rmember, he, MvPolynomial.eval_C, coeff_zero] at this
  exact hc (by exact_mod_cast this)

/-- The basis of a checked McCallum level: its members as real polynomials. -/
noncomputable def mcBasis (k : ℕ) (fam : List KPoly) : Finset (MvPolynomial (Fin k) ℝ)[X] :=
  open Classical in (fam.map (rmember k)).toFinset

theorem mem_mcBasis {b : (MvPolynomial (Fin k) ℝ)[X]} :
    b ∈ mcBasis k fam ↔ ∃ (i : ℕ) (hi : i < fam.length), rmember k fam[i] = b := by
  simp only [mcBasis, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.getElem_mem hi, rfl⟩

theorem McSpec.isSquarefreeBasis (hs : McSpec k fam qs) :
    (mcBasis k fam).IsSquarefreeBasis (mcBasis k fam) where
  isPrimitive b hb := by
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact hs.isPrimitive (List.getElem_mem hi)
  natDegree_pos b hb := by
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact hs.natDegree_pos (List.getElem_mem hi)
  squarefree b hb := by
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact (hs.isPrimitive (List.getElem_mem hi)).squarefree_of_resultant_derivative_ne_zero
      (hs.resultant_derivative_ne_zero (List.getElem_mem hi))
  isRelPrime b hb b' hb' hne := by
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    obtain ⟨j, hj, rfl⟩ := mem_mcBasis.1 hb'
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact (hs.isPrimitive (List.getElem_mem hi)).isRelPrime_of_resultant_ne_zero (by
        rw [resultant_rmember]; exact kpoly_res_ne_zero (hs.pair i j h hj).1)
    · exact ((hs.isPrimitive (List.getElem_mem hj)).isRelPrime_of_resultant_ne_zero (by
        rw [resultant_rmember]; exact kpoly_res_ne_zero (hs.pair j i h hi).1)).symm
  exists_eq_C_mul_prod f hf := by
    classical
    refine ⟨1, fun b ↦ if b = f then 1 else 0, ?_⟩
    simp [pow_ite, Finset.prod_ite_eq', hf]

theorem McSpec.orderConst_mcCallumProjection [NormalizedGCDMonoid (MvPolynomial (Fin k) ℝ)]
    (hs : McSpec k fam qs) (hord : ∀ q ∈ qs, OrderConst S (kpoly k q)) :
    ∀ q ∈ (mcBasis k fam).mcCallumProjection (mcBasis k fam), OrderConst S q := by
  intro q hq
  rcases Finset.mem_mcCallumProjection.1 hq with ⟨b, hb, rfl⟩ | ⟨b, hb, i, -, rfl⟩ |
    ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    rw [isPrimitive_iff_content_eq_one.1 (hs.isPrimitive (List.getElem_mem hi))]
    exact orderConst_one
  · obtain ⟨j, hj, rfl⟩ := mem_mcBasis.1 hb
    exact hs.orderConst_coeff hord (List.getElem_mem hj) i
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact hs.orderConst_discr hord (List.getElem_mem hi)
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    obtain ⟨j, hj, rfl⟩ := mem_mcBasis.1 hb'
    exact hs.orderConst_resultant hord hi hj (by rintro rfl; exact hne rfl)

/-! ## Coordinates -/

/-- A lower-level term list, read in one more variable. -/
theorem kpoly_succ {f : KPoly} (hf : ∀ u ∈ f, u.1.length ≤ k) :
    kpoly (k + 1) f = MvPolynomial.rename Fin.castSucc (kpoly k f) := by
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_rename, eval_kpoly (fun u hu ↦ (hf u hu).trans k.le_succ),
    eval_kpoly hf, ← evalPoly_take _ hf]
  have e : List.ofFn z = List.ofFn (Fin.init z) ++ [z (Fin.last k)] := by
    rw [← ofFn_snoc, Fin.snoc_init_self]
  rw [e, List.take_left' List.length_ofFn]
  rfl

theorem cons_comp_finRotate (s : Fin k → ℝ) (t : ℝ) :
    (Fin.cons t s : Fin (k + 1) → ℝ) ∘ finRotate (k + 1) = Fin.snoc s t := by
  rw [Fin.snoc_eq_cons_rotate]
  rfl

/-- A level member in Tau Ceti's coordinates, its main variable first, is the rotation of the
term list read in `k + 1` variables. -/
theorem symm_rmember {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) :
    (MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f) =
      MvPolynomial.rename (finRotate (k + 1)) (kpoly (k + 1) f) := by
  apply MvPolynomial.funext
  intro y
  rw [← Fin.cons_self_tail y, MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply,
    fibre_rmember hf, eval_fibre (fun u hu ↦ by simp [hf u hu]), MvPolynomial.eval_rename,
    cons_comp_finRotate, eval_kpoly (fun u hu ↦ (hf u hu).le), ofFn_snoc]

theorem orderAt_symm_rmember {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1)
    (y : Fin (k + 1) → ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)).orderAt y =
      (kpoly (k + 1) f).orderAt (consToSnoc k y) := by
  rw [symm_rmember hf, MvPolynomial.orderAt_rename (finRotate (k + 1)).injective,
    consToSnoc_apply]

theorem IsFactor.append {path : Cert.Path} {l : Cert.Level} {x : KPoly × ℕ}
    (h : IsFactor (path ++ [l]) x) : IsFactor path x ∨ x.1 ∈ l.family := by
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
    exact Or.inr (List.mem_of_getElem? hx)

/-! ## The path invariant and the lifting step -/

/-- **The McCallum path invariant.** Besides `PathGood`, the path's set is an analytic
submanifold and every path factor has constant order on it. -/
structure McGood (path : Cert.Path) (k : ℕ) : Prop extends PathGood path k where
  analytic : ∃ d, IsAnalyticSubmanifold d (pathSet path k)
  order : ∀ x, IsFactor path x → OrderConst (pathSet path k) (kpoly k x.1)

variable {path : Cert.Path}

/-- **McCallum lifting** at a checked level: the family is delineated over the base, and every
stack cell is an analytic submanifold on which every member has constant order. -/
theorem McGood.exists_delineation (hgood : McGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) (hs : McSpec k fam qs)
    (hord : ∀ q ∈ qs, OrderConst (pathSet path k) (kpoly k q)) [Nonempty (pathSet path k)] :
    ∃ D : Delineation (subBase fam (List.range fam.length) (pathSet path k)),
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ f ∈ fam, OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin k) ℝ) := Classical.arbitrary _
  obtain ⟨d, hd⟩ := hgood.analytic
  obtain ⟨D, hD⟩ :=
    hs.isSquarefreeBasis.exists_delineation_orderAt_eq_of_mcCallumProjection hd hgood.conn
      (fun b hb x _ ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
        exact hs.map_eval_ne_zero (List.getElem_mem hi) x)
      (hs.orderConst_mcCallumProjection hord)
  have hQ (i : ℕ) (hi : i < fam.length) (x : pathSet path k) :
      subBase fam (List.range fam.length) (pathSet path k) i x =
        (rmember k fam[i]).map (MvPolynomial.eval x.val) := by
    simp [subBase, hi, famFibre, fibre_rmember (hfam _ (List.getElem_mem hi)),
      List.getD_eq_getElem?_getD]
  refine ⟨D.ofMembers _ (fun g ↦ ?_) (fun b ↦ ?_), fun E hE ↦ ?_⟩
  · by_cases hg : g < fam.length
    · exact Or.inr ⟨⟨rmember k fam[g], mem_mcBasis.2 ⟨g, hg, rfl⟩⟩, funext (hQ g hg)⟩
    · exact Or.inl (funext fun x ↦ by simp [subBase, hg])
  · obtain ⟨b, hb⟩ := b
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact ⟨i, funext (hQ i hi)⟩
  · obtain ⟨⟨e, -, he⟩, hE2⟩ := hD E hE
    refine ⟨⟨e, he⟩, fun f hf ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact (hE2 _ (mem_mcBasis.2 ⟨i, hi, rfl⟩)).1

/-- **McCallum's operator is sound**, with the invariant `McGood`. -/
theorem levelSound_mcCallum : LevelSound .mcCallum McGood where
  pathGood h := h.toPathGood
  nil := ⟨levelSound_collins.nil, ⟨0, isAnalyticSubmanifold_pathSet_nil⟩, fun x hx ↦ by
    obtain ⟨j, l, m, -, hl, -⟩ := hx
    simp at hl⟩
  step {path k fam proj} hgood hfam hproj members hmem hne := by
    obtain rfl : members = List.range fam.length := by simpa using hmem
    simp only [Hex.CAD.Cert.projOK] at hproj
    split at hproj
    · rename_i qs hqs
      have hs := mcSpec_of hqs
      have hord : ∀ q ∈ qs, OrderConst (pathSet path k) (kpoly k q) := fun q hq ↦ by
        obtain ⟨pr, hpr⟩ := exists_prod_of_check hproj q hq
        exact orderConst_of_check hpr hgood.arity (hs.arity q hq) hgood.order
      obtain ⟨D, hD⟩ := hgood.exists_delineation hfam hs hord
      refine ⟨⟨D⟩, fun {cell x₀} hbounds hvalid ↦ ?_⟩
      obtain ⟨E, hE, heq⟩ := exists_stackCell_pathSet_append hgood.length hbounds D hvalid
      obtain ⟨⟨e, he⟩, hEord⟩ := hD E hE
      refine ⟨hgood.toPathGood.snoc hfam hbounds D hvalid,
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

open Hex.CAD.Cert in
/-- **Quantifier-elimination soundness.** A certificate accepted by `checkQE S`, under either of
its operators, shows that the quantified matrix of `S` and its answer agree at every point of the
free coordinates. -/
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x := by
  rcases hop : S.operator with _ | _ | _
  · exact checkQE_sound_of (by rw [hop]; exact levelSound_collins) h x
  · exact checkQE_sound_of (by rw [hop]; exact levelSound_mcCallum) h x
  · simp [checkQE, hop] at h

/-! Trust-surface check. -/

/--
info: 'HexCADTheory.checkQE_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkQE_sound

end HexCADTheory
