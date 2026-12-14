/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.RefuteExport

@[expose] public section

/-!
Decision with certificates: search, export, and self-check.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Solver outcome. A model is certified by `checkModel` and a refutation by
`Cert.checkRefutation`. -/
inductive Outcome (n : Nat) where
  | sat (cert : ModelCert)
  | unsat (cert : Cert.RefutationCert)
  | unknown (reason : String)

/-- Search, then export and self-check the certificate. -/
def solve (φ : QF n) (budget : Budget := {}) : Outcome n :=
  match search φ budget with
  | .sat m =>
    match modelCert φ.kernelBody m budget with
    | some cert =>
      if checkModel n φ.kernelBody cert then .sat cert
      else .unknown "exported model rejected"
    | none => .unknown "model export failed"
  | .unsat c =>
    if budget.characterization = .covering then
      .unknown "covering characterization has no certificate"
    else
      match Cert.refutation φ c budget with
      | some cert =>
        if Cert.checkRefutation n φ.kernelBody cert then .unsat cert
        else .unknown "exported refutation rejected"
      | none => .unknown "refutation export failed"
  | .unknown r => .unknown r

end Hex.Coverings
