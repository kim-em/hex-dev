/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.CoveringExport

@[expose] public section

/-!
Decision with certificates: search, export, and self-check.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Solver outcome. A model is certified by `checkModel` and a refutation by
`Covering.checkRefutation`. -/
inductive Outcome (n : Nat) where
  | sat (cert : ModelCert)
  | unsat (cert : Covering.RefutationCert)
  | unknown (reason : String)

/-- The certificate for a search outcome, exported and self-checked, running
`tick` before the refutation export. -/
def certifyM {m : Type → Type} [Monad m] (tick : m Unit) (φ : QF n) (budget : Budget) :
    SearchOutcome n → m (Outcome n)
  | .sat model =>
    pure <| match modelCert φ.kernelBody model budget with
    | some cert =>
      if checkModel n φ.kernelBody cert then .sat cert
      else .unknown "exported model rejected"
    | none => .unknown "model export failed"
  | .unsat c => do
    tick
    return match Covering.refutation φ c budget with
    | some cert =>
      if Covering.checkRefutation n φ.kernelBody cert then .unsat cert
      else .unknown "exported refutation rejected"
    | none => .unknown "refutation export failed"
  | .unknown r => pure (.unknown r)

/-- The certificate for a search outcome, exported and self-checked. -/
def certify (φ : QF n) (budget : Budget) (o : SearchOutcome n) : Outcome n :=
  Id.run (certifyM (pure ()) φ budget o)

/-- Search, then export and self-check the certificate, running `tick` through
the search and the refutation export. -/
def solveM {m : Type → Type} [Monad m] (tick : m Unit) (φ : QF n) (budget : Budget := {}) : m (Outcome n) := do
  certifyM tick φ budget (← searchWithStatsM tick φ budget).1

/-- Search, then export and self-check the certificate. -/
def solve (φ : QF n) (budget : Budget := {}) : Outcome n :=
  certify φ budget (search φ budget)

end Hex.Coverings
