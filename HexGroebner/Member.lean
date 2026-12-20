/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateDivisionCheck
public import HexGroebner.CertificateContainment

@[expose] public section

namespace Hex.Groebner
namespace Certificate

/-- A shared forward containment and explicit zero-remainder representation.
No Gröbner-basis claim is needed for this positive membership certificate. -/
structure Combination where
  basis : Array Polynomial
  forward : Containment
  division : Division
  deriving Repr, Inhabited

/-- Positive certificates support direct shared derivations and composition of
an accepted forward containment with explicit cofactors. -/
inductive Member where
  | derivation (value : Derivation)
  | combination (value : Combination)
  deriving Repr, Inhabited

end Certificate

/-- Independent positive membership checking. Composition validates the shared
forward derivation, the exact cofactor identity and the zero remainder. -/
def Setting.checkMember (s : Setting) (generators : Array Certificate.Polynomial)
    (target : Certificate.Polynomial) : Certificate.Member → Bool
  | .derivation value => s.checkDerivation generators target value
  | .combination value =>
    Certificate.checkContainment s.coefficients s.variables
      generators value.basis value.forward &&
    Certificate.checkDivision s.coefficients s.variables s.order
      value.basis target value.division && Hex.MvPoly.Kernel.isZero value.division.remainder

/-- Positive membership replay over the context's prime field. -/
def checkMember (context : Context) (generators : Array Certificate.Polynomial)
    (target : Certificate.Polynomial) (witness : Certificate.Member) : Bool :=
  context.setting.checkMember generators target witness

end Hex.Groebner
