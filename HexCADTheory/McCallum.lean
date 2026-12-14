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
  positive degree and passes `primIn` in every base variable; every nonzero coefficient, every
  `Res(f, f′)` of a member of degree at least two, and every `Res(f, g)` of a pair of members is
  a projection member, the resultants nonzero.
* `isPrimitive_of_primIn`: `primIn` makes a member primitive. A common divisor of the
  coefficients divides a coefficient of degree zero in `x_j`, or two with a nonzero resultant in
  `x_j`, so it has degree zero in every base variable (`degreeOf_eq_zero_of_primIn`).
* `McSpec.isSquarefreeBasis`: the members, as real polynomials (`mcBasis`), are a squarefree
  basis of themselves. The nonzero resultants of primitive members give squarefree and
  relatively prime (`HexResultantTheory.Primitive`).
* `McSpec.exists_fibre_ne_zero`, `McSpec.map_eval_ne_zero`: the cover's fibre witnesses give
  every member a coefficient nonzero at the parent sample; coefficients have constant order on
  the base, so no member is nullified on it.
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

/-- The nonzero coefficients of a member in its main variable, as the checker lists them. -/
abbrev coeffLists (k : ℕ) (f : KPoly) : List KPoly :=
  ((List.range ((view k f).natDegree + 1)).map fun i ↦
    MvPoly.Kernel.toList ((view k f).coeff i)).filter (!·.isEmpty)

/-- What the checked McCallum projection `qs` of a level family `fam` provides. -/
structure McSpec (k : ℕ) (fam qs : List KPoly) : Prop where
  arity : ∀ q ∈ qs, Arity k q
  basis : ∀ f ∈ fam, 0 < (view k f).natDegree ∧
    ∀ j < k, Hex.CAD.Cert.primIn k j (coeffLists k f) = true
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
  simp only [views_eq, zip_map_self, List.getD_nil, nonzeroRes_eq, Chain.laplace,
    Poly.psc] at h
  split at h
  · contradiction
  rename_i hall
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
  have hall' (f : KPoly) (hf : f ∈ fam) : 0 < (view k f).natDegree ∧
      ∀ j < k, Hex.CAD.Cert.primIn k j (coeffLists k f) = true := by
    obtain ⟨⟨a, i⟩, hp, he⟩ := List.mem_map.1 (by
      rw [List.zipIdx_map_fst]
      exact List.mem_map_of_mem (List.mem_map_of_mem hf) :
      (view k f, (List.range ((view k f).natDegree + 1)).map fun j ↦
        MvPoly.Kernel.toList ((view k f).coeff j)) ∈
        ((fam.map (view k)).map fun a ↦ (a, (List.range (a.natDegree + 1)).map fun j ↦
          MvPoly.Kernel.toList (a.coeff j))).zipIdx.map Prod.fst)
    dsimp only at he
    subst he
    simpa [coeffLists] using hall _ hp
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
  · exact hall' f hf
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
      rw [Hex.CAD.Cert.mcArgs, Hex.CAD.Cert.pairs]
      exact List.mem_append_right _
        (List.mem_flatMap.2 ⟨(view k fam[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]),
          List.mem_map.2 ⟨view k fam[j], List.mem_iff_getElem?.2 ⟨j - (i + 1), by
            simp [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, hj]⟩, rfl⟩⟩))
    exact ⟨this.1, List.mem_eraseDups.2 (List.mem_append_right _ this.2)⟩

/-! ## The basis -/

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

/-! ## Primitivity, one variable at a time -/

theorem evalMono_ofFn {n : ℕ} (z : Fin n → ℝ) {e : List ℕ} (he : e.length = n) :
    MvPoly.Kernel.evalMono (List.ofFn z) e = ∏ i : Fin n, z i ^ e.getD i 0 := by
  induction n generalizing e with
  | zero =>
    cases e with
    | nil => simp [MvPoly.Kernel.evalMono]
    | cons => simp at he
  | succ n ih =>
    cases e with
    | nil => simp at he
    | cons a e =>
      simp only [List.ofFn_succ, MvPoly.Kernel.evalMono, kernel_pow_eq, Fin.prod_univ_succ]
      rw [ih (fun i ↦ z i.succ) (by simpa using he)]
      simp

theorem getD_swap {n : ℕ} {e : List ℕ} (he : e.length = n) (i j m : Fin n) :
    ((e.set i (e.getD j 0)).set j (e.getD i 0)).getD (Equiv.swap i j m) 0 = e.getD m 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Equiv.swap_apply_def]
  have hm := m.isLt
  have hi := i.isLt
  have hj := j.isLt
  by_cases hmi : m = i
  · subst hmi
    simp [he, hm, hj]
  · by_cases hmj : m = j
    · subst hmj
      have : (m : ℕ) ≠ i := fun h ↦ hmi (Fin.ext h)
      simp [hmi, he, hi, this]
    · have h1 : (m : ℕ) ≠ j := fun h ↦ hmj (Fin.ext h)
      have h2 : (m : ℕ) ≠ i := fun h ↦ hmi (Fin.ext h)
      simp [hmi, hmj, h1.symm, h2.symm]

theorem evalPoly_swapK {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    ∀ {f : KPoly}, (∀ u ∈ f, u.1.length = n) →
      Kernel.evalPoly (List.ofFn z) (Hex.CAD.Cert.swapK i j f) =
        Kernel.evalPoly (List.ofFn (z ∘ Equiv.swap i j)) f
  | [], _ => rfl
  | (e, c) :: f, hf => by
    have he := hf _ (List.mem_cons_self ..)
    simp only [Hex.CAD.Cert.swapK, List.map_cons] at he ⊢
    simp only [Kernel.evalPoly]
    rw [← Hex.CAD.Cert.swapK, evalPoly_swapK z i j fun u hu ↦ hf u (List.mem_cons_of_mem _ hu)]
    congr 2
    rw [evalMono_ofFn _ (by simp [he]), evalMono_ofFn _ he,
      ← Equiv.prod_comp (Equiv.swap i j)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [getD_swap he]
    rfl

theorem kpoly_swapK {n : ℕ} {f : KPoly} (hf : ∀ u ∈ f, u.1.length = n) (i j : Fin n) :
    kpoly n (Hex.CAD.Cert.swapK i j f) = MvPolynomial.rename (Equiv.swap i j) (kpoly n f) := by
  have hs : ∀ u ∈ Hex.CAD.Cert.swapK i j f, u.1.length = n := by
    intro u hu
    simp only [Hex.CAD.Cert.swapK, List.mem_map] at hu
    obtain ⟨⟨e, c⟩, he, rfl⟩ := hu
    simp [hf _ he]
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_rename, eval_kpoly (fun u hu ↦ (hs u hu).le),
    eval_kpoly (fun u hu ↦ (hf u hu).le), evalPoly_swapK z i j hf]

/-- A polynomial in `k' + 1` variables as a polynomial in `x_j` over the others: the dense view
of a coefficient read in `x_j` (`Hex.CAD.Cert.primIn`). -/
theorem rmember_swapK {k' : ℕ} {q : KPoly} (hq : ∀ u ∈ q, u.1.length = k' + 1)
    (j : Fin (k' + 1)) :
    rmember k' (Hex.CAD.Cert.swapK j k' q) = MvPolynomial.finSuccEquiv ℝ k'
      (MvPolynomial.rename (finRotate (k' + 1) ∘ Equiv.swap j (Fin.last k'))
        (kpoly (k' + 1) q)) := by
  have hs : ∀ u ∈ Hex.CAD.Cert.swapK j k' q, u.1.length = k' + 1 := by
    intro u hu
    simp only [Hex.CAD.Cert.swapK, List.mem_map] at hu
    obtain ⟨⟨e, c⟩, he, rfl⟩ := hu
    simp [hq _ he]
  rw [← MvPolynomial.rename_rename, ← kpoly_swapK hq j (Fin.last k'), Fin.val_last,
    ← symm_rmember hs, AlgEquiv.apply_symm_apply]

theorem natDegree_rmember_swapK {k' : ℕ} {q : KPoly} (hq : ∀ u ∈ q, u.1.length = k' + 1)
    (j : Fin (k' + 1)) :
    (rmember k' (Hex.CAD.Cert.swapK j k' q)).natDegree = (kpoly (k' + 1) q).degreeOf j := by
  have hinj : Function.Injective (finRotate (k' + 1) ∘ Equiv.swap j (Fin.last k')) :=
    (finRotate (k' + 1)).injective.comp (Equiv.swap j (Fin.last k')).injective
  rw [rmember_swapK hq, MvPolynomial.natDegree_finSuccEquiv]
  have h0 : (finRotate (k' + 1) ∘ Equiv.swap j (Fin.last k')) j = 0 := by
    simp
  rw [← h0, MvPolynomial.degreeOf_rename_of_injective hinj]

theorem mem_coeffLists {f q : KPoly} (hq : q ∈ coeffLists k f) :
    (∀ u ∈ q, u.1.length = k) ∧ kpoly k q ≠ 0 ∧ ∃ i, kpoly k q = (rmember k f).coeff i := by
  simp only [coeffLists, List.mem_filter, List.mem_map, List.mem_range] at hq
  obtain ⟨⟨i, -, rfl⟩, hne⟩ := hq
  refine ⟨(MvPoly.Kernel.toList_canonical _).1, ?_, i, by rw [kpoly_toList, coeff_rmember]⟩
  rw [kpoly_toList, ← map_zero (toReal k)]
  intro he
  have h0 : MvPoly.Kernel.toList (0 : RealFormula.Poly k) = [] := rfl
  rw [toReal_injective he, h0] at hne
  simp at hne

theorem mem_pairs {α : Type} {vs : List α} {v w : α} (h : (v, w) ∈ Hex.CAD.Cert.pairs vs) :
    v ∈ vs ∧ w ∈ vs := by
  simp only [Hex.CAD.Cert.pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨u, i⟩, hu, x, hx, rfl, rfl⟩ := h
  exact ⟨List.fst_mem_of_mem_zipIdx hu, List.mem_of_mem_drop hx⟩

/-- A divisor of every coefficient has degree zero in `x_j` when `primIn` certifies `x_j`. -/
theorem degreeOf_eq_zero_of_primIn {f : KPoly} {r : MvPolynomial (Fin k) ℝ} (hr0 : r ≠ 0)
    (hr : ∀ i, r ∣ (rmember k f).coeff i) (j : Fin k)
    (hp : Hex.CAD.Cert.primIn k j (coeffLists k f) = true) : r.degreeOf j = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := j.isLt; omega⟩
  have hdvd {q : KPoly} (hq : q ∈ coeffLists (k' + 1) f) : r ∣ kpoly (k' + 1) q := by
    obtain ⟨-, -, i, he⟩ := mem_coeffLists hq
    rw [he]
    exact hr i
  -- the ring map reading `x_j` as the main variable
  set τ := finRotate (k' + 1) ∘ Equiv.swap j (Fin.last k')
  have hτ : Function.Injective τ :=
    (finRotate (k' + 1)).injective.comp (Equiv.swap j (Fin.last k')).injective
  have hψ (p : MvPolynomial (Fin (k' + 1)) ℝ) :
      (MvPolynomial.finSuccEquiv ℝ k' (MvPolynomial.rename τ p)).natDegree = p.degreeOf j := by
    have h0 : τ j = 0 := by simp [τ]
    rw [MvPolynomial.natDegree_finSuccEquiv, ← h0, MvPolynomial.degreeOf_rename_of_injective hτ]
  unfold Hex.CAD.Cert.primIn Hex.CAD.Cert.viewsIn at hp
  simp only [Nat.add_sub_cancel, views_eq, List.map_map, Bool.or_eq_true, List.any_eq_true,
    List.mem_map, Function.comp_apply, beq_iff_eq, Bool.and_eq_true, anyNonzero_eq,
    Chain.laplace, Poly.psc] at hp
  rcases hp with ⟨-, ⟨v, ⟨q, hq, rfl⟩, hv⟩ | ⟨⟨v, w⟩, hvw, hres⟩⟩
  · -- a coefficient free of `x_j`
    obtain ⟨har, hne, -⟩ := mem_coeffLists hq
    have hdeg : (kpoly (k' + 1) q).degreeOf j = 0 := by
      rw [← natDegree_rmember_swapK har, natDegree_rmember]
      exact hv
    obtain ⟨s, hs⟩ := hdvd hq
    have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hne hs
    rw [hs, MvPolynomial.degreeOf_mul_eq hr0 hs0] at hdeg
    omega
  · -- two coefficients with a nonzero resultant in `x_j`
    obtain ⟨hv, hw'⟩ := mem_pairs hvw
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨har₁, hne₁, -⟩ := mem_coeffLists hq₁
    obtain ⟨har₂, -, -⟩ := mem_coeffLists hq₂
    have hR : resultant (rmember k' (Hex.CAD.Cert.swapK j k' q₁))
        (rmember k' (Hex.CAD.Cert.swapK j k' q₂)) ≠ 0 := by
      rw [resultant_rmember]
      refine kpoly_res_ne_zero ?_
      simpa using hres
    have hmap (q : KPoly) (hq : ∀ u ∈ q, u.1.length = k' + 1) :
        rmember k' (Hex.CAD.Cert.swapK j k' q) =
          MvPolynomial.finSuccEquiv ℝ k' (MvPolynomial.rename τ (kpoly (k' + 1) q)) :=
      rmember_swapK hq j
    have hd₁ := map_dvd (MvPolynomial.finSuccEquiv ℝ k')
      (map_dvd (MvPolynomial.rename τ) (hdvd hq₁))
    have hd₂ := map_dvd (MvPolynomial.finSuccEquiv ℝ k')
      (map_dvd (MvPolynomial.rename τ) (hdvd hq₂))
    rw [← hmap q₁ har₁] at hd₁
    rw [← hmap q₂ har₂] at hd₂
    have hf₁ : rmember k' (Hex.CAD.Cert.swapK j k' q₁) ≠ 0 := by
      rw [hmap q₁ har₁]
      intro h
      apply hne₁
      have := (MvPolynomial.finSuccEquiv ℝ k').injective (h.trans (map_zero _).symm)
      exact MvPolynomial.rename_injective τ hτ (this.trans (map_zero _).symm)
    rw [← hψ]
    exact natDegree_eq_zero_of_resultant_ne_zero hf₁ hR hd₁ hd₂

/-- **Primitivity certified one variable at a time.** A member of positive degree whose
coefficients pass `primIn` in every base variable is primitive. -/
theorem isPrimitive_of_primIn {f : KPoly} (hd : 0 < (view k f).natDegree)
    (hp : ∀ j < k, Hex.CAD.Cert.primIn k j (coeffLists k f) = true) :
    (rmember k f).IsPrimitive := by
  intro r hr
  have hcoeff := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr
  have hne : rmember k f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_rmember])
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_dvd_iff] at hr
    exact hne hr
  have hdeg (j : Fin k) : r.degreeOf j = 0 :=
    degreeOf_eq_zero_of_primIn hr0 hcoeff j (hp j j.isLt)
  have hvars : r.vars = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, ← Multiset.count_pos,
      ← MvPolynomial.degreeOf_def, hdeg] at hx
    exact lt_irrefl 0 hx
  rw [MvPolynomial.vars_eq_empty_iff_eq_C.1 hvars] at hr0 ⊢
  exact (Ne.isUnit fun h ↦ hr0 (by rw [h, map_zero])).map _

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
    (rmember k f).IsPrimitive :=
  isPrimitive_of_primIn (hs.basis f hf).1 (hs.basis f hf).2

/-- **No nullification on the base.** Every coefficient is a projection member, so it has
constant order on `S`, so it vanishes at every point of `S` or at none: a member whose fibre
is nonzero at one point of `S` is nonzero at every point. -/
theorem McSpec.map_eval_ne_zero (hs : McSpec k fam qs)
    (hord : ∀ q ∈ qs, OrderConst S (kpoly k q)) {f : KPoly} (hf : f ∈ fam) {x₀ : Fin k → ℝ}
    (hx₀ : x₀ ∈ S) (h₀ : (rmember k f).map (MvPolynomial.eval x₀) ≠ 0) {x : Fin k → ℝ}
    (hx : x ∈ S) : (rmember k f).map (MvPolynomial.eval x) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ((rmember k f).map (MvPolynomial.eval x₀)).coeff i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h₀ (by ext i; rw [hc i, coeff_zero])
  rw [coeff_map, ← MvPolynomial.orderAt_eq_zero_iff] at hi
  intro h
  have hc := congrArg (·.coeff i) h
  simp only [coeff_map, coeff_zero] at hc
  exact MvPolynomial.orderAt_eq_zero_iff.1 ((hs.orderConst_coeff hord hf i x hx x₀ hx₀).trans hi)
    hc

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
    (hord : ∀ q ∈ qs, OrderConst (pathSet path k) (kpoly k q))
    (hnn : ∀ f ∈ fam, ∃ x₀ ∈ pathSet path k, (rmember k f).map (MvPolynomial.eval x₀) ≠ 0)
    [Nonempty (pathSet path k)] :
    ∃ D : Delineation (subBase fam (List.range fam.length) (pathSet path k)),
      ∀ E ∈ stackCells (pathSet path k) D.root, (∃ e, IsAnalyticSubmanifold e E) ∧
        ∀ f ∈ fam, OrderConst E ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin k) ℝ) := Classical.arbitrary _
  obtain ⟨d, hd⟩ := hgood.analytic
  obtain ⟨D, hD⟩ :=
    hs.isSquarefreeBasis.exists_delineation_orderAt_eq_of_mcCallumProjection hd hgood.conn
      (fun b hb x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
        obtain ⟨x₀, hx₀, h₀⟩ := hnn _ (List.getElem_mem hi)
        exact hs.map_eval_ne_zero hord (List.getElem_mem hi) hx₀ h₀ hx)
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

/-- **A fibre at a sample.** Below the root, a checked McCallum cover gives every member a
coefficient that is nonzero at the parent sample, a point of the base; over `ℝ⁰` a member of
positive degree is its own nonzero fibre. -/
theorem McSpec.exists_fibre_ne_zero (hs : McSpec k fam qs) (hlen : path.length = k)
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
    set q := MvPoly.Kernel.toList ((view k f).coeff e.deg)
    have hq : ∀ t ∈ q, t.1.length = P.coords.length := fun t ht ↦
      ((MvPoly.Kernel.toList_canonical _).1 t ht).trans hPlen.symm
    have hsgn := LiteralSample.checkSign_sound hI hθ hcs hq hsign
    set y := samplePoint P.coords θ
    have hy : y.length = k := by simp [y, samplePoint, hPlen]
    refine ⟨bx k y, bx_mem hlen hy.ge hin, fun h0 ↦ hw0 ?_⟩
    have hc := congrArg (·.coeff e.deg) h0
    simp only [coeff_map, coeff_zero, coeff_rmember, ← kpoly_toList,
      eval_kpoly (fun t ht ↦ ((MvPoly.Kernel.toList_canonical _).1 t ht).le),
      ofFn_bx hy.ge, List.take_of_length_le hy.le] at hc
    rw [hsgn]
    simp [sgn, q, hc]

/-- **McCallum's operator is sound**, with the invariant `McGood`. -/
theorem levelSound_mcCallum : LevelSound .mcCallum McGood where
  pathGood h := h.toPathGood
  nil := ⟨levelSound_collins.nil, ⟨0, isAnalyticSubmanifold_pathSet_nil⟩, fun x hx ↦ by
    obtain ⟨j, l, m, -, hl, -⟩ := hx
    simp at hl⟩
  step {path k fam proj} hgood hfam hproj hfib members hmem hne := by
    obtain rfl : members = List.range fam.length := by simpa using hmem
    simp only [Hex.CAD.Cert.projOK] at hproj
    split at hproj
    · rename_i qs hqs
      have hs := mcSpec_of hqs
      have hord : ∀ q ∈ qs, OrderConst (pathSet path k) (kpoly k q) := fun q hq ↦ by
        obtain ⟨pr, hpr⟩ := exists_prod_of_check hproj q hq
        exact orderConst_of_check hpr hgood.arity (hs.arity q hq) hgood.order
      obtain ⟨parent, fs, famL, hP, hff⟩ := hfib
      obtain ⟨D, hD⟩ := hgood.exists_delineation hfam hs hord
        (hs.exists_fibre_ne_zero hgood.length hP hff hne)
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
