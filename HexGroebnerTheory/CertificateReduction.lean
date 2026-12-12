/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateReduction
public import HexGroebnerTheory.CertificatePair
public import HexGroebnerTheory.Groebner
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod

public section

namespace HexGroebnerTheory.Certificate
open Hex.Groebner.Certificate
open scoped HexMvPolyTheory

variable {C : Hex.Groebner.Coefficients} {K : Type*} [Field K] [DecidableEq K]
  (L : Presentation C K) {n : Nat} (order : Hex.Groebner.TermOrder)
local notation "denote" => L.denote (n := n) (cmp := order.cmp n)
local notation "Canonical" => C.Canonical n
local notation "m" => toMonomialOrder (order.cmp n)

/-- Degree comparison retains the bottom value for zero polynomials. -/
theorem degreeLE_sound {f g : Polynomial} (hf : Canonical f) (hg : Canonical g)
    (h : degreeLE order f g = true) :
    (m).toWithBotSyn ((m).withBotDegree (denote f)) ≤
      (m).toWithBotSyn ((m).withBotDegree (denote g)) := by
  cases ha : leading order f with
  | none =>
    have hz := leading_eq_none.mp ha
    subst f
    simp
  | some a =>
    cases hb : leading order g with
    | none => simp [degreeLE, ha, hb] at h
    | some b =>
      have gn : denote g ≠ 0 := by
        intro hz
        have := (L.denote_eq_zero_iff hg).mp hz
        subst g
        simp [leading] at hb
      rw [MonomialOrder.withBotDegree_le_withBotDegree_iff_of_ne_zero _ gn,
        leading_degree L order hf ha, leading_degree L order hg hb]
      apply (compare_le (order.cmp n) _ _).mp
      have hc : (compare order a.1 b.1).isLE := by simpa [degreeLE, ha, hb] using h
      rwa [compare_mono order (hf.1.1 _ (leading_mem ha)) (hg.1.1 _ (leading_mem hb))] at hc

include L in
private theorem fold_canonical (rows : List Polynomial) (h : ∀ row ∈ rows, Canonical row)
    (acc : Polynomial) (ha : Canonical acc) :
    Canonical (rows.foldl C.addPoly acc) := by
  induction rows generalizing acc with
  | nil => exact ha
  | cons row rows ih =>
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _
      (L.addPoly_canonical ha (h row (by simp)))

private theorem fold_denote (rows : List Polynomial) (h : ∀ row ∈ rows, Canonical row)
    (acc : Polynomial) (ha : Canonical acc) :
    denote (rows.foldl C.addPoly acc) = denote acc + (rows.map denote).sum := by
  induction rows generalizing acc with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _
        (L.addPoly_canonical ha (h row (by simp))),
      L.denote_addPoly ha (h row (by simp))]
    simp only [List.map_cons, List.sum_cons, add_assoc]

include L in
private theorem pairUp_canonical : ∀ (rows : List Polynomial), (∀ row ∈ rows, Canonical row) →
    ∀ row ∈ pairUp C rows, Canonical row
  | a :: b :: rest, h => by
    intro row hr
    simp only [pairUp, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact L.addPoly_canonical (h a (by simp)) (h b (by simp))
    · exact pairUp_canonical rest (fun r hr => h r (by simp [hr])) row hr
  | [], h => by simp [pairUp]
  | [a], h => by simpa [pairUp] using h

private theorem pairUp_denote : ∀ (rows : List Polynomial), (∀ row ∈ rows, Canonical row) →
    ((pairUp C rows).map denote).sum = (rows.map denote).sum
  | a :: b :: rest, h => by
    simp only [pairUp, List.map_cons, List.sum_cons,
      L.denote_addPoly (h a (by simp)) (h b (by simp)),
      pairUp_denote rest (fun r hr => h r (by simp [hr])), add_assoc]
  | [], _ => rfl
  | [_], _ => rfl

include L in
private theorem sumRounds_canonical : ∀ (fuel : Nat) (rows : List Polynomial),
    (∀ row ∈ rows, Canonical row) → Canonical (sumRounds C fuel rows)
  | _, [], _ => by
    simp [sumRounds, Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical]
  | _, [a], h => by simpa [sumRounds] using h a (by simp)
  | 0, a :: b :: rest, h => fold_canonical L _ h []
    (by simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical])
  | fuel + 1, a :: b :: rest, h =>
    sumRounds_canonical fuel _ (pairUp_canonical L _ h)

private theorem sumRounds_denote : ∀ (fuel : Nat) (rows : List Polynomial),
    (∀ row ∈ rows, Canonical row) → denote (sumRounds C fuel rows) = (rows.map denote).sum
  | _, [], _ => by simp [sumRounds, L.denote_nil]
  | _, [a], _ => by simp [sumRounds]
  | 0, a :: b :: rest, h => by
    simpa [sumRounds] using fold_denote L order (a :: b :: rest) h []
      (by simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical])
  | fuel + 1, a :: b :: rest, h => by
    simp only [sumRounds]
    rw [sumRounds_denote fuel _ (pairUp_canonical L _ h), pairUp_denote L order _ h]

include L in
/-- Summation of canonical serialized polynomials remains canonical. -/
theorem sum_canonical (rows : List Polynomial) (h : ∀ row ∈ rows, Canonical row) :
    Canonical (sum C rows) :=
  sumRounds_canonical L _ rows h

/-- Serialized summation transports to ordinary polynomial summation. -/
theorem sum_denote (rows : List Polynomial) (h : ∀ row ∈ rows, Canonical row) :
    denote (sum C rows) = (rows.map denote).sum :=
  sumRounds_denote L order _ rows h

private theorem lookup_canonical (values : Array Polynomial)
    (h : ∀ value ∈ values, Canonical value) (i : Nat) :
    Canonical (values[i]?.getD []) := by
  cases hv : values[i]? with
  | none => simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical]
  | some value => simpa [hv] using h value (Array.mem_of_getElem? hv)

include L in
/-- Every cofactor-times-divisor product has canonical serialization. -/
theorem products_canonical (basis cofactors : Array Polynomial)
    (hb : ∀ value ∈ basis, Canonical value) (hc : ∀ value ∈ cofactors, Canonical value) :
    ∀ row ∈ products C basis cofactors, Canonical row := by
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  exact L.mulPoly_canonical (lookup_canonical cofactors hc i.val)
    (hb _ (Array.getElem_mem i.isLt))

private theorem representation_remainder {σ ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (termOrder : MonomialOrder σ) (f : MvPolynomial σ K) (b q : ι → MvPolynomial σ K)
    (identity : f = ∑ i, q i * b i)
    (bounds : ∀ i, termOrder.toWithBotSyn (termOrder.withBotDegree (q i * b i)) ≤
      termOrder.toWithBotSyn (termOrder.withBotDegree f)) :
    termOrder.IsRemainder f (Set.range b) 0 := by
  classical
  rw [MonomialOrder.IsRemainder.isRemainder_range]
  let cof := Finsupp.equivFunOnFinite.symm q
  refine ⟨⟨cof, ?_, ?_⟩, by simp⟩
  · simpa [cof, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using identity
  · intro i
    change termOrder.toWithBotSyn (termOrder.withBotDegree (b i)) +
      termOrder.toWithBotSyn (termOrder.withBotDegree (q i)) ≤ _
    calc
      _ = termOrder.toWithBotSyn (termOrder.withBotDegree (q i * b i)) := by
        rw [MonomialOrder.withBotDegree_mul, map_add, add_comm]
      _ ≤ _ := bounds i

/-- Acceptance gives a bounded zero-remainder representation. In particular,
applying this theorem to all final S-polynomials supplies Buchberger's actual
criterion rather than unrestricted ideal membership. -/
theorem checkReduction_sound (basis cofactors : Array Polynomial)
    (target : Polynomial) (h : checkReduction C n order basis cofactors target = true) :
    (m).IsRemainder (denote target)
      (Set.range fun i : Fin basis.size => denote basis[i]) 0 := by
  simp only [checkReduction] at h
  split at h
  · contradiction
  · rename_i valid
    have checks : basis.size = cofactors.size ∧
        basis.toList.all (C.isCanonical n) = true ∧
        cofactors.toList.all (C.isCanonical n) = true ∧
        C.isCanonical n target = true := by
      simpa [and_assoc] using valid
    have hb : ∀ value ∈ basis, Canonical value := fun value hv =>
      (C.isCanonical_iff).mp
        (List.all_eq_true.mp checks.2.1 value (Array.mem_def.mp hv))
    have hc : ∀ value ∈ cofactors, Canonical value := fun value hv =>
      (C.isCanonical_iff).mp
        (List.all_eq_true.mp checks.2.2.1 value (Array.mem_def.mp hv))
    have ht := (C.isCanonical_iff).mp checks.2.2.2
    have hp := products_canonical L basis cofactors hb hc
    have accepted : (products C basis cofactors).all (fun row => degreeLE order row target) = true ∧
        Hex.MvPoly.Kernel.beq (sum C (products C basis cofactors)) target = true := by
      simpa only [Bool.and_eq_true, degreeLELeading_eq] using h
    have identity := (L.beq_iff
      (cmp := order.cmp n) (sum_canonical L _ hp) ht).mp accepted.2
    have sum_identity := identity.symm.trans (sum_denote L order _ hp)
    have product_eq (i : Fin basis.size) :
        denote (C.mulPoly (cofactors[i.val]?.getD []) basis[i]) =
          denote (cofactors[i.val]?.getD []) * denote basis[i] :=
      L.denote_mulPoly (lookup_canonical cofactors hc i.val)
        (hb _ (Array.getElem_mem i.isLt))
    simp only [products, List.map_ofFn, List.sum_ofFn] at sum_identity
    change denote target = ∑ i : Fin basis.size,
      denote (C.mulPoly (cofactors[i.val]?.getD []) basis[i]) at sum_identity
    simp_rw [product_eq] at sum_identity
    refine representation_remainder (σ := Fin n) (K := K) (m) (denote target)
      (fun i : Fin basis.size => denote basis[i])
      (fun i => denote (cofactors[i.val]?.getD [])) sum_identity ?_
    intro i
    rw [← product_eq i]
    apply degreeLE_sound L order
      (L.mulPoly_canonical (lookup_canonical cofactors hc i.val)
        (hb _ (Array.getElem_mem i.isLt))) ht
    exact List.all_eq_true.mp accepted.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end HexGroebnerTheory.Certificate
