/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.ContainmentDigits
public import HexGroebner.Certificate
public import HexGroebner.PairsDigits
public import HexGroebner.CertificatePacked

@[expose] public section

namespace Hex.Groebner
namespace Certificate

/-- Both ideal containments and an ordered list of S-pair justifications.
Each justification is a sparse quotient row strictly below the pair LCM, a
division that the checker performs itself and whose quotients form such a row,
or a chain-criterion reference to earlier justified pairs; pairs with coprime
leading monomials and diagonal pairs need no entry. -/
structure Basis where
  forward : Containment
  backward : Containment
  pairs : List Pair
  deriving Repr, BEq, Inhabited

/-- Monic, nonzero, reduced and sorted basis shape. Every divisibility test uses
exact exponents; a term may be divisible only by its own leading monomial. -/
def checkShape (order : TermOrder) (basis : Array Polynomial) : Bool :=
  let heads := basis.map (leading order)
  (List.finRange basis.size).all fun i =>
    match heads[i.val]'(by simp [heads]) with
    | none => false
    | some a => a.2 == 1 && (List.finRange basis.size).all fun j =>
      match heads[j.val]'(by simp [heads]) with
      | none => false
      | some b =>
        (if i.val < j.val then compare order a.1 b.1 == .gt else true) &&
        basis[i].all fun term =>
          !divides b.1 term.1 || (i.val == j.val && term.1 == a.1)

end Certificate

/-- Independent complete basis replay. Both containment directions, all final
S-pair degree bounds, canonical coefficients, reducedness and decreasing leading
order are checked from literal data. The S-pair identities are decided on packed
monomials (`Certificate.Packed.checkPairs`, equal to `Certificate.checkPairs`). This function does not rerun F4 and gives
no special trust to the candidate producer or a native success flag. -/
def Setting.checkBasis (s : Setting) (generators basis : Array Certificate.Polynomial)
    (certificate : Certificate.Basis) : Bool :=
  let C := s.coefficients
  let n := s.variables
  Certificate.containment C n generators basis certificate.forward &&
    Certificate.containment C n basis generators certificate.backward &&
    Certificate.checkShape s.order basis &&
    Certificate.Packed.checkPairs C n s.order basis certificate.pairs

/-- `Setting.checkBasis` from its four conditions, so the kernel can decide them,
and the parts of the S-pair check (`Certificate.Packed.checkPairs_of_stages`), as
separate declarations. -/
theorem Setting.checkBasis_of_stages {s : Setting} {generators basis : Array Certificate.Polynomial}
    {certificate : Certificate.Basis}
    (hf : Certificate.containment s.coefficients s.variables generators basis certificate.forward = true)
    (hb : Certificate.containment s.coefficients s.variables basis generators certificate.backward = true)
    (hs : Certificate.checkShape s.order basis = true)
    (hp : Certificate.Packed.checkPairs s.coefficients s.variables s.order basis certificate.pairs = true) :
    s.checkBasis generators basis certificate = true := by
  simp only [Setting.checkBasis, hf, hb, hs, hp, Bool.and_self]

/-- Complete basis replay over the context's prime field. -/
def checkBasis (context : Context) (generators basis : Array Certificate.Polynomial)
    (certificate : Certificate.Basis) : Bool :=
  context.setting.checkBasis generators basis certificate

/-- `checkBasis` with both shared derivations already replayed. -/
def checkBasisFrom (context : Context) (generators basis : Array Certificate.Polynomial)
    (certificate : Certificate.Basis) (forward backward : Array Certificate.Polynomial) : Bool :=
  let C := Coefficients.prime context.field.modulus.toNat
  let n := context.variables
  Certificate.checkContainmentFrom C n generators basis certificate.forward.roots forward &&
    Certificate.checkContainmentFrom C n basis generators certificate.backward.roots backward &&
    Certificate.checkShape context.order basis &&
    Certificate.checkPairs C n context.order basis certificate.pairs

/-- Native replay evaluates each shared derivation once and reuses its values. -/
theorem checkBasis_eq_from {context : Context} {generators basis : Array Certificate.Polynomial}
    {certificate : Certificate.Basis} {forward backward : Array Certificate.Polynomial}
    (hf : Certificate.replay (.prime context.field.modulus.toNat) context.variables generators
      certificate.forward.nodes #[] = some forward)
    (hb : Certificate.replay (.prime context.field.modulus.toNat) context.variables basis
      certificate.backward.nodes #[] = some backward) :
    checkBasis context generators basis certificate =
      checkBasisFrom context generators basis certificate forward backward := by
  simp only [checkBasis, Setting.checkBasis, Context.setting, checkBasisFrom, Certificate.containment_eq,
    Certificate.Packed.checkPairs_eq,
    Certificate.checkContainment_eq_from hf,
    Certificate.checkContainment_eq_from hb]

end Hex.Groebner
