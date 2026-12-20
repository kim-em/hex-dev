/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcdTheory.Squarefree
public import Mathlib.Data.Nat.Squarefree

public section

/-!
Decision procedures for divisibility and squarefreeness in
`MvPolynomial (Fin n) ℤ` and `MvPolynomial (Fin n) ℚ`.

Each instance converts its arguments to the executable representation under
the lexicographic order and runs the checked executable test: exact division
for divisibility, and the gcd-of-derivatives test for squarefreeness.  Over
`ℤ` squarefreeness additionally needs the integer content to be squarefree,
which Mathlib's decision procedure on `ℕ` settles.

The instances are noncomputable. The conversion `HexMvPolyTheory.equiv.symm`
rebuilds the executable polynomial from the support of a Mathlib polynomial
through the choice-based `Finset.toList`, so the instances cannot be evaluated
and serve only to make these predicates decidable for classical reasoning.
Executable decisions run on `MvPoly` directly, through `divExact?` and
`isSquarefree`.
-/

namespace HexMvGcdTheory

open Hex
open Hex.MvPoly

noncomputable section

variable {n : Nat}

/-- The executable representative of a Mathlib integer polynomial. -/
abbrev toLex (P : MvPolynomial (Fin n) ℤ) : MvPoly n Int Mono.lex :=
  (HexMvPolyTheory.equiv (R := Int) (cmp := Mono.lex)).symm P

/-- The executable representative of a Mathlib rational polynomial. -/
abbrev toLexRat (P : MvPolynomial (Fin n) ℚ) : MvPoly n Rat Mono.lex :=
  (HexMvPolyTheory.equiv (R := Rat) (cmp := Mono.lex)).symm P

/-- Divisibility in `MvPolynomial (Fin n) ℤ` is decided by checked exact
division. -/
instance decidableDvd : DecidableRel (α := MvPolynomial (Fin n) ℤ) (· ∣ ·) :=
  fun P Q =>
    @decidable_of_iff _ _
      ((dvd_iff (toLex P) (toLex Q)).trans (by
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]))
      (MvPoly.instDecidableDvd (toLex P) (toLex Q))

/-- Squarefreeness in `MvPolynomial (Fin n) ℤ`: the integer content is
squarefree and the executable relative test succeeds. -/
theorem squarefree_iff_isSquarefree (P : MvPolynomial (Fin n) ℤ) :
    Squarefree P ↔
      Squarefree (MvPoly.content (toLex P)).natAbs ∧ isSquarefree (toLex P) = true := by
  rw [Int.squarefree_natAbs, isSquarefree_iff]
  have h := squarefree_iff (toLex P)
  rwa [RingEquiv.apply_symm_apply] at h

/-- Squarefreeness in `MvPolynomial (Fin n) ℤ` is decidable. -/
instance decidableSquarefree : DecidablePred (Squarefree : MvPolynomial (Fin n) ℤ → Prop) :=
  fun P => decidable_of_iff _ (squarefree_iff_isSquarefree P).symm

/-- Squarefreeness in `MvPolynomial (Fin n) ℚ` is the executable relative
test, since every nonzero content is a unit. -/
theorem squarefree_iff_isSquarefree_rat (P : MvPolynomial (Fin n) ℚ) :
    Squarefree P ↔ isSquarefree (toLexRat P) = true := by
  rw [isSquarefree_iff]
  have h := squarefree_iff_field (toLexRat P)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

/-- Squarefreeness in `MvPolynomial (Fin n) ℚ` is decidable. -/
instance decidableSquarefreeRat :
    DecidablePred (Squarefree : MvPolynomial (Fin n) ℚ → Prop) :=
  fun P => decidable_of_iff _ (squarefree_iff_isSquarefree_rat P).symm

end

end HexMvGcdTheory
