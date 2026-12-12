/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor
public import HexMvHenselTheory
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

/-!
Transport of the Mathlib-free decomposition and irreducibility checkers to
`MvPolynomial (Fin n) ℤ`.

`e` is hex-mv-poly-theory's ring equivalence and `eZ` is hex-poly-z-theory's.
The decomposition statement keeps the univariate obligations as an explicit
hypothesis, exactly as `checkComplete_sound` does: product replay alone never
certifies irreducibility.
-/

namespace HexMvFactorTheory

open Hex
open Hex.MvFactor
open MvPolynomial

open scoped HexMvPolyTheory

noncomputable section

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)

/-- A Mathlib factorization into nonconstant irreducibles up to an integer
content: the product identity, positive multiplicities, irreducible
nonconstant factors, and pairwise non-association. -/
def IsFactorization (P : MvPolynomial (Fin n) ℤ) (c : ℤ)
    (fs : List (MvPolynomial (Fin n) ℤ × Nat)) : Prop :=
  P ≠ 0 ∧
    P = C c * (fs.map fun x => x.1 ^ x.2).prod ∧
    (∀ x ∈ fs, Irreducible x.1 ∧ 0 < x.1.totalDegree ∧ 0 < x.2) ∧
    fs.Pairwise fun x y => ¬ Associated x.1 y.1

/-- The Mathlib image of a decomposition's factor list. -/
def factorList (D : Decomp n cmp) : List (MvPolynomial (Fin n) ℤ × Nat) :=
  D.factors.map fun x => (e x.factor, x.multiplicity)

private theorem foldl_eq (a : MvPoly n Int cmp) (l : List (Factor n cmp)) :
    e (l.foldl (fun acc x => acc * x.factor ^ x.multiplicity) a) =
      e a * (l.map fun x => e x.factor ^ x.multiplicity).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, map_mul,
        map_pow, mul_assoc]

/-- A decomposition's product is the content times the factor powers. -/
theorem product_eq (D : Decomp n cmp) :
    e D.product =
      C D.content * ((factorList D).map fun x => x.1 ^ x.2).prod := by
  rw [Decomp.product, foldl_eq, factorList, List.map_map]
  simp only [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_C]
  rfl

/-- Mathlib-free constancy is total degree zero after transport. -/
theorem isConst_iff (p : MvPoly n Int cmp) :
    MvPoly.IsConst p ↔ (e p).totalDegree = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C, ← vars_eq_empty_iff_eq_C,
    Finset.eq_empty_iff_forall_notMem, MvPoly.IsConst,
    List.eq_nil_iff_forall_not_mem]
  refine forall_congr' fun i => not_congr ?_
  rw [HexMvPolyTheory.mem_vars_iff_degreeOf, MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
    HexMvPolyTheory.equiv_apply]

/-- The units of `MvPolynomial (Fin n) ℤ` are `C 1` and `C (-1)`. -/
theorem isUnit_iff (P : MvPolynomial (Fin n) ℤ) :
    IsUnit P ↔ ∃ u : ℤ, u * u = 1 ∧ P = C u := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine exists_congr fun u => and_congr_left fun _ => ?_
  rw [Int.isUnit_iff]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h | h <;> simp [h]

/-- The Mathlib-free non-association clause is Mathlib's. -/
theorem not_associated {a b : MvPoly n Int cmp}
    (h : ∀ u : Int, u * u = 1 → a ≠ b * MvPoly.C u) :
    ¬ Associated (e a) (e b) := by
  rintro ⟨v, hv⟩
  obtain ⟨u, hu, hvu⟩ := (isUnit_iff (v : MvPolynomial (Fin n) ℤ)).mp v.isUnit
  apply h u hu
  apply (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective
  rw [map_mul, ← hv, hvu, HexMvPolyTheory.equiv_apply (MvPoly.C u),
    HexMvPolyTheory.toMvPolynomial_C, mul_assoc, ← C_mul, hu, C_1, mul_one]

/-- A checked irreducibility certificate, together with its univariate
obligations stated in Mathlib, proves Mathlib irreducibility. -/
theorem checkIrred_irreducible {g : MvPoly n Int cmp} {c : IrredCert n cmp}
    (h : checkIrred g c = true)
    (ho : ∀ F ∈ obligations g c, Irreducible (HexPolyZTheory.equiv F)) :
    Irreducible (e g) :=
  (HexMvHenselTheory.irred_iff g).mp
    (checkIrred_sound h fun F hF => (HexMvHenselTheory.irred_iff_zpoly F).mpr (ho F hF))

/-- A checked split refutes Mathlib irreducibility. -/
theorem checkSplit_not_irreducible {g : MvPoly n Int cmp} {S : Split n cmp}
    (h : checkSplit g S = true) : ¬ Irreducible (e g) := by
  rw [← HexMvHenselTheory.irred_iff]
  exact checkSplit_sound h

/-- The Mathlib-free factorization predicate is the Mathlib one. -/
theorem isFactorization_of {f : MvPoly n Int cmp} {D : Decomp n cmp}
    (h : IsFactorizationOf f D) :
    IsFactorization (e f) D.content (factorList D) := by
  obtain ⟨hf, ⟨hprod, hentries⟩, hirred, hpair⟩ := h
  refine ⟨fun h0 => hf ((HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective
      (h0.trans (map_zero _).symm)), ?_, ?_, ?_⟩
  · rw [← product_eq, hprod]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine ⟨(HexMvHenselTheory.irred_iff _).mp (hirred y hy), ?_, (hentries y hy).1⟩
    exact Nat.pos_of_ne_zero fun h0 => (hentries y hy).2 ((isConst_iff _).mpr h0)
  · rw [factorList, List.pairwise_map]
    exact hpair.imp fun h => not_associated h

/-- The transported factorization statement.  It takes the same obligation
hypothesis `checkComplete_sound` does, because `checkComplete` does not
establish it. -/
theorem factorization_spec {f : MvPoly n Int cmp} {K : Complete n cmp}
    (h : checkComplete f K = true)
    (ho : ∀ x ∈ K.decomp.factors.zip K.certs,
      ∀ F ∈ obligations x.1.factor x.2, Irreducible (HexPolyZTheory.equiv F)) :
    IsFactorization (e f) K.decomp.content (factorList K.decomp) :=
  isFactorization_of (checkComplete_sound h fun x hx F hF =>
    (HexMvHenselTheory.irred_iff_zpoly F).mpr (ho x hx F hF))

end

end HexMvFactorTheory
