/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.LasVegas
public import HexGroebnerTheory.Basis

public section

namespace HexGroebnerTheory.LasVegas
open Hex.Groebner

/-- A Las Vegas success, from either route, is the reduced Gröbner basis of the
exact original ideal. The proof uses only the accepted certificate; it has no
hypothesis on the seed, the sampling policy or the pseudorandom generator. -/
theorem basisWith_sound (context : Context) (budget : Producer.Budget)
    (generators : Array Certificate.Polynomial) (random : Hex.Rand) (config : LasVegas.Config)
    (basis : Checked.Basis context generators none) (route : LasVegas.Route) (usage : Certificate.Usage)
    (statistics : LasVegas.Statistics) (final : Hex.Rand)
    (_h : LasVegas.basisWith context budget generators random config =
      .success basis route usage statistics final) :
    IsReducedBasis context generators basis.value.polynomials :=
  Checked.basis_sound basis

/-- Resumed Las Vegas computations have the same guarantee. -/
theorem resumeWith_sound {context : Context} {generators : Array Certificate.Polynomial}
    (budget : Producer.Budget) (state : LasVegas.State context generators)
    (basis : Checked.Basis context generators none) (route : LasVegas.Route) (usage : Certificate.Usage)
    (statistics : LasVegas.Statistics) (final : Hex.Rand)
    (_h : LasVegas.resumeWith budget state = .success basis route usage statistics final) :
    IsReducedBasis context generators basis.value.polynomials :=
  Checked.basis_sound basis

end HexGroebnerTheory.LasVegas
