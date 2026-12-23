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
`Covering.checkRefutationWith op`. -/
inductive Outcome (n : Nat) where
  /-- A model certificate, accepted by `checkModel`. -/
  | sat (cert : ModelCert)
  /-- A refutation certificate, accepted by `Covering.checkRefutationWith op`. -/
  | unsat (op : Covering.Operator) (cert : Covering.RefutationCert)
  /-- Undecided, with the reason; a guard decline names the guard. -/
  | unknown (reason : String)

/-- The certificate for a search outcome, exported and self-checked, running
`tick` before the model export, through the model and refutation exports and their
checks. -/
def certifyM {m : Type → Type} [Monad m] [MonadCharge m] [Factorizer m] (tick : m Unit) (φ : QF n) (budget : Budget) :
    SearchOutcome n → m (Outcome n)
  | .sat model => do
    tick
    match ← modelCertM tick φ.kernelBody model budget with
    | .ok cert =>
      return if ← checkModelM tick n φ.kernelBody cert then .sat cert
        else .unknown "internal error: exported model rejected"
    | .error e => return .unknown s!"model export failed: {e}"
  | .unsat c => do
    return match ← Covering.refutationAutoM tick φ c budget with
    | .ok (op, cert) => .unsat op cert
    | .error e => .unknown e
  | .unknown r => pure (.unknown r)

/-- The certificate for a search outcome, exported and self-checked. -/
def certify (φ : QF n) (budget : Budget) (o : SearchOutcome n) : Outcome n :=
  Id.run (certifyM (pure ()) φ budget o)

/-- Search, then export and self-check the certificate, running `tick` through
the search and the refutation export. -/
def solveM {m : Type → Type} [Monad m] [MonadCharge m] [Factorizer m] (tick : m Unit) (φ : QF n) (budget : Budget := {}) : m (Outcome n) := do
  certifyM tick φ budget (← searchWithStatsM tick φ budget).1

/-- `solveM` in `EIO ε`, compiled in this library. A caller in a library that is not
precompiled, such as the `nra` tactic, calls this rather than `solveM` at its own monad: the
compiler would specialize `solveM` to that monad in the caller's module, and the search would
then run in the interpreter. -/
@[noinline] def solveEIO {ε : Type} (tick : EIO ε Unit) (φ : QF n) (budget : Budget := {}) :
    EIO ε (Outcome n) :=
  solveM tick φ budget

/-- Search, then export and self-check the certificate. -/
def solve (φ : QF n) (budget : Budget := {}) : Outcome n :=
  certify φ budget (search φ budget)

end Hex.Coverings
