/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.TraceBasis
public import HexGroebnerTheory.Basis

public section

namespace HexGroebnerTheory.Trace
open Hex.Groebner

/-- A checked success through a learned trace, from either route, is the
reduced Gröbner basis of the exact original ideal. The trace, the field it was
learned over and its validation are not hypotheses. -/
theorem basisWith_sound (trace : Hex.Groebner.Trace) (context : Context) (budget : Producer.Budget)
    (generators : Array Certificate.Polynomial) (basis : Checked.Basis context generators none)
    (route : Trace.Route) (usage : Certificate.Usage) (statistics : Trace.Statistics)
    (_h : Trace.basisWith trace context budget generators = .success basis route usage statistics) :
    IsReducedBasis context generators basis.value.polynomials :=
  Checked.basis_sound basis

/-- Resumed checked trace reuse has the same guarantee. -/
theorem resumeWith_sound {context : Context} {generators : Array Certificate.Polynomial}
    (budget : Producer.Budget) (state : Trace.State context generators)
    (basis : Checked.Basis context generators none) (route : Trace.Route) (usage : Certificate.Usage)
    (statistics : Trace.Statistics)
    (_h : Trace.resumeWith budget state = .success basis route usage statistics) :
    IsReducedBasis context generators basis.value.polynomials :=
  Checked.basis_sound basis

end HexGroebnerTheory.Trace
