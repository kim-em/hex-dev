/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexRealFormula
import HexCoverings.Corpus
import HexCoverings.Literal
import Lean.Data.Json

/-!
Satisfiability fixtures for the covering search.

Each record carries the normalized formula, its variable order, the search
verdict and, for `sat`, the exact model: every coordinate as its canonical
minimal polynomial with a rational isolating interval (or an exact rational),
and the literal sample of the `checkModel`-accepted model certificate with
each atom's sign witness (scale, remainder modulo `m` and sign). An
`unsat` record states whether the refutation certificate exported by
`Covering.refutationAuto` passed `Covering.checkRefutationWith`, and with
which projection operator.
`scripts/oracle/coverings_z3.py` decides each formula independently with
pinned Z3 and checks every model by asserting the formula at the unique
root in each interval; `scripts/oracle/coverings_cvc5.py` does the same with
pinned cvc5. `scripts/oracle/coverings_flint.py` recomputes every atom's
univariate residue modulo `m` with python-flint and checks the witness's
remainder and sign at `θ`. `unknown` is not a disagreement.
-/

namespace Hex.Coverings.Emit

open Lean Hex Hex.RealFormula

private def obj := Json.mkObj
private def arr (xs : List Json) : Json := .arr xs.toArray
private def cmp : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
private def opName : Covering.Operator → String
  | .collins => "collins" | .mcCallum => "mcCallum"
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
  let (verdict, model, refutation) := match search φ with
    | .sat m => ("sat", some m, none)
    | .unsat c => ("unsat", none, some (Covering.refutationAuto φ c).toOption)
    | .unknown _ => ("unknown", none, none)
  let refuted := refutation.map Option.isSome
  let operator := refutation.join.map fun (op, _) => opName op
  -- Literal refutations are recorded by size and hash: they run from kilobytes to
  -- megabytes. `KernelRefutations` replays a representative set in the kernel.
  let literalRefutation := refutation.join.map fun (_, cert) => Literal.Covering.cover cert
  let checked := model.map fun m => holdsAt m φ
  -- The literal sample of the model certificate, checked by `checkModel`.
  let literal := model.bind fun m => (modelCert φ.kernelBody m).toOption.bind fun cert =>
    if checkModel case.arity φ.kernelBody cert then
      let sm := cert.sample
      some (obj [("m", toJson sm.m.toArray.toList), ("lo", rat sm.lo.toRat),
        ("hi", rat sm.hi.toRat),
        ("coords", arr (sm.coords.map fun (a, d) =>
          obj [("num", toJson a.toArray.toList), ("den", toJson d)])),
        ("signs", arr (cert.signs.map fun w =>
          obj [("scale", toJson w.scale), ("remainder", toJson w.remainder.toArray.toList),
            ("sign", toJson w.sign)]))])
    else none
  IO.println (obj [("schema", toJson "hex-coverings"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexCoverings"), ("profile", toJson "ci"),
    ("seed", toJson (20261211 : Nat)), ("case", toJson case.name), ("kind", toJson "search"),
    ("arity", toJson case.arity),
    ("order", toJson ((List.range case.arity).map fun i => s!"x{i}")),
    ("body", body φ.kernelBody), ("verdict", toJson verdict),
    ("model", toJson (model.map fun m => m.toList.map coord)),
    ("modelChecked", toJson checked), ("certificate", toJson literal),
    ("refutationChecked", toJson refuted), ("refutationOperator", toJson operator),
    ("refutationBytes", toJson (literalRefutation.map String.utf8ByteSize)),
    ("refutationHash", toJson (literalRefutation.map fun t => toString (hash t)))]).compress

def run : IO Unit := Corpus.all.forM emitCase

/-- Declarations checking one exported model certificate in the kernel. -/
def leanModel (index : Nat) (name : String) : IO (Option String) := do
  let some case := Corpus.all.find? (·.name == name)
    | IO.eprintln s!"unknown case {name}"; return none
  let φ := case.formula
  let .sat m := search φ | IO.eprintln s!"{name} is not sat"; return none
  let .ok cert := modelCert φ.kernelBody m | IO.eprintln "export failed"; return none
  unless checkModel case.arity φ.kernelBody cert do
    IO.eprintln "compiled check failed"; return none
  let certText := Literal.model cert
  return some s!"
/-- `{name}`: certificate {certText.utf8ByteSize} bytes. -/
def formula{index} : Kernel.Body := {Literal.body φ.kernelBody}

def certificate{index} : ModelCert := {certText}

theorem accepted{index} : checkModel {case.arity} formula{index} certificate{index} = true := by
  decide +kernel"

/-- Declarations checking one exported refutation certificate in the kernel. -/
def leanRefutation (index : Nat) (name : String) : IO (Option String) := do
  let some case := Corpus.all.find? (·.name == name)
    | IO.eprintln s!"unknown case {name}"; return none
  let φ := case.formula
  let .unsat c := search φ | IO.eprintln s!"{name} is not unsat"; return none
  let .ok (op, cert) := Covering.refutationAuto φ c
    | IO.eprintln s!"{name}: no exported refutation checks"; return none
  let certText := Literal.Covering.cover cert
  return some s!"
/-- `{name}`: certificate {certText.utf8ByteSize} bytes. -/
def rformula{index} : Kernel.Body := {Literal.body φ.kernelBody}

def refutation{index} : Covering.RefutationCert := {certText}

theorem refuted{index} :
    Covering.checkRefutationWith .{opName op} {case.arity} rformula{index} refutation{index} = true := by
  decide +kernel"

/-- A module of kernel-checked refutation certificates for the named cases. -/
def leanRefutations (names : List String) : IO UInt32 := do
  let mut body := ""
  for (name, i) in names.zipIdx do
    let some decl ← leanRefutation i name | return 1
    body := body ++ decl
  IO.println s!"/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings

/-! Kernel replay of exported refutation certificates, generated by
`hexcoverings_emit_fixtures lean-refutations {" ".intercalate names}`. -/

open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Cert
{body}"
  return 0

/-- A module of kernel-checked model certificates for the named cases. -/
def leanModels (names : List String) : IO UInt32 := do
  let mut body := ""
  for (name, i) in names.zipIdx do
    let some decl ← leanModel i name | return 1
    body := body ++ decl
  IO.println s!"/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings

/-! Kernel replay of exported model certificates, generated by
`hexcoverings_emit_fixtures lean-models {" ".intercalate names}`. Each
`checkModel` call is reduced by the kernel on the literal certificate. -/

open Hex Hex.RealFormula Hex.Coverings
{body}"
  return 0

end Hex.Coverings.Emit

def main (args : List String) : IO UInt32 :=
  match args with
  | "lean-models" :: names => Hex.Coverings.Emit.leanModels names
  | "lean-refutations" :: names => Hex.Coverings.Emit.leanRefutations names
  | [] => do Hex.Coverings.Emit.run; return 0
  | _ => do IO.eprintln "usage: hexcoverings_emit_fixtures [lean-models CASE... | lean-refutations CASE...]"; return 2
