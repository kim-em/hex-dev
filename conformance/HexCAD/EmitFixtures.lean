/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Corpus
import Lean.Data.Json

/-!
Quantifier-elimination fixtures.

Each record carries the prenex input (its free arity, quantifier prefix and
normalized matrix over coordinates `x0, x1, …`, binders after the free
coordinates in prefix order) and the quantifier-free formula `qe` returns,
or the failure reason. `scripts/oracle/cad_z3.py` checks every answer with
pinned Z3: a sentence's answer must be its truth value, and an elimination
must satisfy `∀ free. φ ↔ ψ`, both decided by Z3's own quantifier
procedures.
-/

namespace Hex.CAD.Emit

open Lean Hex Hex.RealFormula

private def obj := Json.mkObj
private def arr (xs : List Json) : Json := .arr xs.toArray
private def cmp : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
private def terms (ts : MvPoly.Kernel.PolyList Int) : Json :=
  arr (ts.map fun t => arr [toJson t.1, toJson t.2])

private def body : Kernel.Body → Json
  | .atom p c => obj [("op", toJson "atom"), ("terms", terms p), ("cmp", toJson (cmp c))]
  | .tt => obj [("op", toJson "true")]
  | .ff => obj [("op", toJson "false")]
  | .not p => obj [("op", toJson "not"), ("arg", body p)]
  | .and p q => obj [("op", toJson "and"), ("left", body p), ("right", body q)]
  | .or p q => obj [("op", toJson "or"), ("left", body p), ("right", body q)]

private def quant : Quantifier → String
  | .existsReal => "exists" | .forallReal => "forall"

private def emitCase (case : Corpus.Case) : IO Unit := do
  let v := case.formula.toView
  let (status, answer, cells) := match qe case.formula with
    | .ok r => ("ok", body r.formula.kernelBody, r.stats.total)
    | .error e => (e, Json.null, 0)
  IO.println (obj [("schema", toJson "hex-cad"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexCAD"), ("profile", toJson "ci"), ("case", toJson case.name),
    ("kind", toJson "qe"), ("free", toJson case.free),
    ("prefix", toJson (v.prefix.map quant)),
    ("matrix", body v.matrix.kernelBody), ("status", toJson status),
    ("answer", answer), ("cells", toJson cells)]).compress

def run : IO Unit := Corpus.all.forM emitCase

end Hex.CAD.Emit

def main : IO Unit := Hex.CAD.Emit.run
