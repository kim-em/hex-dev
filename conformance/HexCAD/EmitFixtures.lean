/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD
public import HexCAD.Corpus
public import Lean.Data.Json

public section

/-!
Quantifier-elimination fixtures.

Each record carries the prenex input (its free arity, quantifier prefix and
normalized matrix over coordinates `x0, x1, …`, binders after the free
coordinates in prefix order) and the quantifier-free formula `qe` returns,
or the failure reason, with Collins', McCallum's and Lazard's operators
requested (`requested`, with `operator` the operator that produced the
answer after any fallback). `scripts/oracle/cad_z3.py` checks every answer
against a hand-derived reference answer with pinned Z3.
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
  | .iff p q => obj [("op", toJson "iff"), ("left", body p), ("right", body q)]

private def quant : Quantifier → String
  | .existsReal => "exists" | .forallReal => "forall"

private def operator : Operator → String
  | .collins => "collins" | .mcCallum => "mccallum" | .lazard => "lazard"

private def emitCase (op : Operator) (case : Corpus.Case) : IO Unit := do
  let v := case.formula.toView
  let (status, answer, cells, used) := match qe case.formula { operator := op } with
    | .ok r => ("ok", body r.formula.kernelBody, r.stats.total, operator r.operator)
    | .error e => (e, Json.null, 0, "")
  IO.println (obj [("schema", toJson "hex-cad"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexCAD"), ("profile", toJson "ci"), ("case", toJson case.name),
    ("kind", toJson "qe"), ("requested", toJson (operator op)), ("operator", toJson used),
    ("free", toJson case.free), ("prefix", toJson (v.prefix.map quant)),
    ("matrix", body v.matrix.kernelBody), ("status", toJson status),
    ("answer", answer), ("cells", toJson cells)]).compress

def run : IO Unit := do
  Corpus.all.forM (emitCase .collins)
  Corpus.all.forM (emitCase .mcCallum)
  Corpus.all.forM (emitCase .lazard)
  for op in [Operator.collins, .mcCallum, .lazard] do
    Corpus.biconditionals.forM (emitCase op)

end Hex.CAD.Emit

def main : IO Unit := Hex.CAD.Emit.run
