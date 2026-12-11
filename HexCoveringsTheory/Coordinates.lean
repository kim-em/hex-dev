/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.MvPolynomial.Equiv
public import Mathlib.GroupTheory.Perm.Fin
public import HexRealFormulaTheory.Semantics
public import HexMvPolyTheory.Recursive
public import HexMvPolyTheory.Aeval

/-!
# Coordinate order

The Hex formula language appends each new coordinate after the existing ones
(`Hex.RealFormula.append`, which is `Fin.snoc`), and a covering level eliminates the last
coordinate with the executable recursive view `Hex.MvPoly.toUnivariate (Fin.last n)`.

Tau Ceti's delineability theorem is stated for an arbitrary family
`F : Finset (MvPolynomial (Fin n) A)[X]` over a base `S ⊆ ℝⁿ`; only its ambient cell lemma singles
out coordinate `0`. So no reversal of coordinates is needed: singling out the last variable
with `MvPolynomial.finSuccEquiv' A (Fin.last n)` keeps the base coordinates in Hex order, and a
point of the cylinder over `S` sits in `ℝ^(n + 1)` as `Fin.snoc x t`.

* `HexCoveringsTheory.append_eq_snoc`: Hex's `append` is `Fin.snoc`.
* `HexCoveringsTheory.recursiveMap_toUnivariate`: the executable recursive view at any
  variable `i` agrees with `MvPolynomial.finSuccEquiv' R i`.
* `HexCoveringsTheory.eval_map_finSuccEquiv'_last`: evaluating the fibre of
  `finSuccEquiv' A (Fin.last n) f` over `x` at `t` is evaluating `f` at `Fin.snoc x t`.
* `HexCoveringsTheory.eval_map_recursiveMap`: the same for a Hex integer polynomial and its
  recursive view.
-/

@[expose] public section

open Hex Hex.MvPoly HexMvPolyTheory

open scoped HexMvPolyTheory

namespace HexCoveringsTheory

variable {n : ℕ}

/-- Hex's `append` is `Fin.snoc`. -/
theorem append_eq_snoc (ρ : Fin n → ℝ) (x : ℝ) : Hex.RealFormula.append ρ x = Fin.snoc ρ x := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Hex.RealFormula.append]
  · simp [Hex.RealFormula.append, Fin.snoc_castSucc]

section Coefficients

variable {R : Type*} [CommSemiring R]

/-- Singling out variable `i` is singling out variable `0` after the cyclic permutation
`Fin.cycleRange i`, which moves `i` to `0` and keeps the other variables in order. -/
theorem finSuccEquiv'_eq (i : Fin (n + 1)) :
    MvPolynomial.finSuccEquiv' R i =
      (MvPolynomial.renameEquiv R i.cycleRange).trans (MvPolynomial.finSuccEquiv R n) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp [Fin.cycleRange_self, MvPolynomial.finSuccEquiv_X_zero]
  · simp [Fin.cycleRange_succAbove, MvPolynomial.finSuccEquiv_X_succ]

/-- Coefficients of `MvPolynomial.finSuccEquiv' R i f`: the exponent `e` of the singled-out
variable is placed at position `i` among the remaining exponents `d`. -/
theorem finSuccEquiv'_coeff_coeff (i : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) (e : ℕ)
    (d : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv' R i f).coeff e).coeff d =
      f.coeff (Finsupp.equivMapDomain i.cycleRange.symm (d.cons e)) := by
  rw [finSuccEquiv'_eq, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_coeff_coeff,
    MvPolynomial.renameEquiv_apply]
  obtain ⟨g, hg⟩ : ∃ g, g = Finsupp.equivMapDomain i.cycleRange.symm (d.cons e) := ⟨_, rfl⟩
  have h : d.cons e = g.mapDomain i.cycleRange := by
    rw [hg, ← Finsupp.equivMapDomain_eq_mapDomain]
    ext j
    simp
  rw [← hg, h, MvPolynomial.coeff_rename_mapDomain _ i.cycleRange.injective]

/-- Inserting the exponent `e` at position `i` of a Hex monomial is the Mathlib exponent vector
read by `MvPolynomial.finSuccEquiv' R i`. -/
theorem monoEquiv_insertVar (i : Fin (n + 1)) (e : ℕ) (m : Mono n) :
    monoEquiv (insertVar i e m) =
      Finsupp.equivMapDomain i.cycleRange.symm ((monoEquiv m).cons e) := by
  ext j
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · rw [Fin.cycleRange_self, Finsupp.cons_zero, monoEquiv_apply]
    exact degreeOf_insertVar i e m
  · rw [Fin.cycleRange_succAbove, Finsupp.cons_succ, monoEquiv_apply, monoEquiv_apply]
    by_cases h : k.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have h' : k.val < i.val := h
      simp [insertVar, Nat.ne_of_lt h']
      rw [dite_eq_left (Fin.lt_def.2 h')]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
      have h' : i.val ≤ k.val := not_lt.1 h
      have h1 : ¬ (k.val + 1 = i.val) := by omega
      have h2 : ¬ (k.val + 1 < i.val) := by omega
      simp [insertVar, h1]
      rw [dite_eq_right (fun h3 ↦ h2 (Fin.lt_def.1 h3))]

end Coefficients

variable {R : Type*} [CommSemiring R] [DecidableEq R]
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']

/-- The executable recursive view at variable `i` agrees with `MvPolynomial.finSuccEquiv' R i`.
For `i = 0` this is `HexMvPolyTheory.recursiveMap_toUnivariate`. -/
theorem recursiveMap_toUnivariate (i : Fin (n + 1)) (p : MvPoly (n + 1) R cmp) :
    recursiveMap (cmp' := cmp') (toUnivariate i cmp' p) =
      MvPolynomial.finSuccEquiv' R i (toMvPolynomial p) := by
  apply Polynomial.ext
  intro e
  apply MvPolynomial.ext
  intro d
  rcases monoEquiv.surjective d with ⟨m, rfl⟩
  rw [coeff_coeff_recursiveMap, toUnivariate_coeff, finSuccEquiv'_coeff_coeff,
    ← monoEquiv_insertVar, coeff_toMvPolynomial]

/-- The fibre of `f` over `x`, with the last variable singled out, evaluates at `t` to `f` at
`Fin.snoc x t`. -/
theorem eval_map_finSuccEquiv'_last {A : Type*} [CommRing A] (φ : A →+* ℝ) (x : Fin n → ℝ)
    (t : ℝ) (f : MvPolynomial (Fin (n + 1)) A) :
    ((MvPolynomial.finSuccEquiv' A (Fin.last n) f).map (MvPolynomial.eval₂Hom φ x)).eval t =
      MvPolynomial.eval₂ φ (Fin.snoc x t) f := by
  rw [MvPolynomial.polynomial_eval_map_finSuccEquiv', Fin.insertNth_last']

/-- The fibre over `x` of the recursive view of a Hex integer polynomial at its last variable
evaluates at `t` to the polynomial at `Fin.snoc x t`. -/
theorem eval_map_recursiveMap (p : Hex.RealFormula.Poly (n + 1)) (x : Fin n → ℝ) (t : ℝ) :
    ((recursiveMap (cmp' := Mono.lex) (toUnivariate (Fin.last n) Mono.lex p)).map
        (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x)).eval t =
      p.eval (Fin.snoc x t) := by
  rw [recursiveMap_toUnivariate, eval_map_finSuccEquiv'_last, Hex.RealFormula.Poly.eval,
    eval₂_toMvPolynomial]

end HexCoveringsTheory
