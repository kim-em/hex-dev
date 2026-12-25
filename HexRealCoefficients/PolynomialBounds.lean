/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealFormula
public import HexOrderedFn.Oracle
public section
/-! `Poly` is the sparse multivariate polynomial type over the rationals.
`enclose` evaluates its monomials by interval arithmetic using the scoped
`One` and `Mul` instances for `Bounds`, then sums the enclosures. At fixed
coordinate bounds, `sign?` returns a sign when the result excludes zero or
is the singleton zero. -/

namespace Hex.RCF.RealCoefficients.PolynomialBounds
open Hex.OrderedFn.Oracle

/-- The singleton enclosure of `1`. -/
scoped instance instOneBounds : One Bounds := ⟨Bounds.singleton 1⟩
/-- Interval multiplication of enclosures (`Bounds.mul`). -/
scoped instance instMulBounds : Mul Bounds := ⟨Bounds.mul⟩

open scoped Hex.RCF.RealCoefficients.PolynomialBounds

/-- The enclosure `1` is the singleton `Bounds.singleton 1`. -/
@[simp] theorem one_eq : (1 : Bounds) = Bounds.singleton 1 := rfl

/-- Multiplication of enclosures is `Bounds.mul`. -/
@[simp] theorem mul_eq (a b : Bounds) : a * b = a.mul b := rfl

/-- Existing polynomial storage over rational coefficients. The source
formula syntax remains the shared integer schema. Rational constants in this
coefficient ring also represent every dyadic isolation endpoint exactly. -/
abbrev Poly (n : Nat) := MvPoly n Rat Mono.lex

/-- Enclose the existing polynomial representation at fixed coefficient bounds.
Monomial powers reuse the shared logarithmic exponentiation; no ring or field
laws are asserted for interval arithmetic. -/
@[expose] def enclose (bounds : Fin n → Bounds) (p : Poly n) : Bounds :=
  p.termsList.foldl (fun acc term =>
    acc.add ((Bounds.singleton term.2).mul (Mono.prod bounds term.1)))
    (Bounds.singleton 0)

/-- A fixed finite observation. An interval containing zero declines unless
it is the exact singleton zero. This function performs no refinement. -/
@[expose] def sign? (bounds : Fin n → Bounds) (p : Poly n) : Option Int :=
  (enclose bounds p).exactSign?

section Ticked

variable {m : Type → Type} [Monad m]

/-- `enclose` in a monad, running `tick` before each term and before each interval
multiplication of its monomial (`Mono.prodM`). -/
@[expose] def encloseM (tick : m Unit) (bounds : Fin n → Bounds) (p : Poly n) : m Bounds :=
  p.termsList.foldlM (fun acc term => do
    tick
    let power ← Mono.prodM tick bounds term.1
    pure (acc.add ((Bounds.singleton term.2).mul power)))
    (Bounds.singleton 0)

/-- With the trivial tick in `Id`, `encloseM` is `enclose`. -/
theorem encloseM_id (bounds : Fin n → Bounds) (p : Poly n) :
    Id.run (encloseM (pure ()) bounds p) = enclose bounds p := by
  unfold encloseM enclose
  generalize Bounds.singleton 0 = init
  induction p.termsList generalizing init with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    rw [← ih, ← Mono.prodM_id]
    rfl

/-- `sign?` in a monad (`encloseM`). -/
@[expose] def sign?M (tick : m Unit) (bounds : Fin n → Bounds) (p : Poly n) :
    m (Option Int) :=
  return (← encloseM tick bounds p).exactSign?

/-- With the trivial tick in `Id`, `sign?M` is `sign?`. -/
theorem sign?M_id (bounds : Fin n → Bounds) (p : Poly n) :
    Id.run (sign?M (pure ()) bounds p) = sign? bounds p := by
  unfold sign?M sign?
  rw [← encloseM_id]
  rfl

end Ticked

end Hex.RCF.RealCoefficients.PolynomialBounds
