/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexRealFormula
import HexCoverings.Corpus
import Lean.Data.Json

/-!
Satisfiability fixtures for the covering search.

Each record carries the normalized formula, its variable order, the search
verdict and, for `sat`, the exact model: every coordinate as its canonical
minimal polynomial with a rational isolating interval (or an exact rational).
`scripts/oracle/coverings_z3.py` decides each formula independently with
pinned Z3 and checks every model by asserting the formula at the unique
root in each interval. `unknown` is not a disagreement.
-/

namespace Hex.Coverings.Emit

open Lean Hex Hex.RealFormula

private def obj := Json.mkObj
private def arr (xs : List Json) : Json := .arr xs.toArray
private def cmp : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
private def rat (q : Rat) : Json := arr [toJson q.num, toJson q.den]
private def terms (ts : MvPoly.Kernel.PolyList Int) : Json :=
  arr (ts.map fun t => arr [toJson t.1, toJson t.2])

private def body : Kernel.Body → Json
  | .atom p c => obj [("op", toJson "atom"), ("terms", terms p), ("cmp", toJson (cmp c))]
  | .tt => obj [("op", toJson "true")]
  | .ff => obj [("op", toJson "false")]
  | .not p => obj [("op", toJson "not"), ("arg", body p)]
  | .and p q => obj [("op", toJson "and"), ("left", body p), ("right", body q)]
  | .or p q => obj [("op", toJson "or"), ("left", body p), ("right", body q)]

/-- A coordinate as an exact rational or a minimal polynomial with an
isolating rational interval. -/
private def coord (v : RAN) : Json :=
  match v.toRat? with
  | some q => obj [("rat", rat q)]
  | none =>
    let (lo, hi) := ratBounds v 64
    obj [("poly", toJson v.toAlgebraic.p.coeffs.toList), ("lo", rat lo), ("hi", rat hi)]

private def emitCase (case : Corpus.Case) : IO Unit := do
  let φ := case.formula
  let (verdict, model) := match search φ with
    | .sat m => ("sat", some m)
    | .unsat _ => ("unsat", none)
    | .unknown _ => ("unknown", none)
  let checked := model.map fun m => holdsAt m φ
  IO.println (obj [("schema", toJson "hex-coverings"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexCoverings"), ("profile", toJson "ci"),
    ("seed", toJson (20261211 : Nat)), ("case", toJson case.name), ("kind", toJson "search"),
    ("arity", toJson case.arity),
    ("order", toJson ((List.range case.arity).map fun i => s!"x{i}")),
    ("body", body φ.kernelBody), ("verdict", toJson verdict),
    ("model", toJson (model.map fun m => m.toList.map coord)),
    ("modelChecked", toJson checked)]).compress

def run : IO Unit := Corpus.all.forM emitCase

end Hex.Coverings.Emit

def main : IO Unit := Hex.Coverings.Emit.run
