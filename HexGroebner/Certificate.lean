/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Runtime
public import HexGroebner.CertificateNode

@[expose] public section

/-! Certificate settings and positive ideal-membership checks over the shared
derivations of `CertificateNode`. -/

namespace Hex.Groebner

/-- Coefficient codes, variable count and monomial order fixed by one
certificate check. Prime computations use residues; field adapters supply
their own code arithmetic. -/
structure Setting where
  coefficients : Coefficients
  variables : Nat
  order : TermOrder := .grevlex

/-- The residue certificate setting of a prime-field computation context. -/
def Context.setting (context : Context) : Setting :=
  ⟨.prime context.field.modulus.toNat, context.variables, context.order⟩

/-- Independently replay a positive ideal-membership witness. Input polynomials,
the target and every explicit multiplication factor must be canonical code
term lists. Acceptance proves a formal polynomial identity, without requiring
or claiming a complete Gröbner basis. Values are kept newest first for kernel
reduction (`Certificate.replayList`). -/
def Setting.checkDerivation (s : Setting) (generators : Array Certificate.Polynomial)
    (target : Certificate.Polynomial) (certificate : Certificate.Derivation) : Bool :=
  let C := s.coefficients
  let n := s.variables
  if !generators.toList.all (C.isCanonical n) || !C.isCanonical n target then false else
    match Certificate.replayList C n generators certificate.nodes [] 0 with
    | none => false
    | some (values, size) => match Certificate.fetch values size certificate.root with
      | none => false
      | some value => Hex.MvPoly.Kernel.beq value target

/-- Positive derivation replay over the context's prime field. -/
def checkDerivation (context : Context) (generators : Array Certificate.Polynomial)
    (target : Certificate.Polynomial) (certificate : Certificate.Derivation) : Bool :=
  context.setting.checkDerivation generators target certificate

end Hex.Groebner
