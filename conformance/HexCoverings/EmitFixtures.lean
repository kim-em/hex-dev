/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings
public import HexRealFormula
public import HexCoverings.Corpus
public import HexCoverings.Literal
public import Lean.Data.Json

public section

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

`hexcoverings_emit_fixtures refutations` writes the content of each exported
refutation certificate (`refutations.jsonl`), which
`scripts/oracle/coverings_refutation_flint.py` checks independently with
python-flint: root counts, cells, chain order, coverage, atom signs and
factorizations, and the projection of the required families under the record's
operator with its product identities. In the committed fixtures every
unsatisfiable case of `Corpus.all` exports a McCallum certificate (satisfiable
cases export models);
`Covering.refutationAuto` falls back to Collins' projection whenever the McCallum
export fails or its replay rejects the certificate, which the cases of
`Corpus.fallback`, emitted after `Corpus.all` in both streams, do. The biconditional cases of
`Corpus.biconditionals` come last.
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
  | .iff p q => obj [("op", toJson "iff"), ("left", body p), ("right", body q)]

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
  -- megabytes. `KernelRefutations` replays a representative set in the kernel, and the
  -- `refutations` stream carries their content without the checker's internal witnesses.
  -- In that set, `quartic` has an algebraic chain point, `m = t⁴ - 2`. Its kernel check takes
  -- about 1.9 s; most of the roughly 12 s it adds to the module's `lake lean` time is
  -- elaboration of the certificate term.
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
  -- `library`, `profile` and `seed` are provenance metadata, recorded so that a failure is
  -- replayable (SPEC/testing.md); no oracle reads them.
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

def run : IO Unit := (Corpus.all ++ Corpus.fallback ++ Corpus.biconditionals).forM emitCase

/-! # Refutation certificates

The `refutations` stream carries the content of every exported refutation certificate
that `scripts/oracle/coverings_refutation_flint.py` checks independently: each covering's
family, product identities, chain, children and assignment, every point's literal sample
with the root counts that `Cert.Point.counts` derives from its facts, and each conflict's
atom signs and factorizations. The internal witnesses that let Lean's checker establish
these facts (the remainder sequences of `Fact`, the Tarski certificates of sign witnesses,
and the subresultant-chain certificates of `Cover.certs`) are not emitted: the oracle
recomputes what they certify. -/

private def sample (s : LiteralSample) : Json :=
  obj [("m", toJson s.m.toArray.toList), ("lo", rat s.lo.toRat), ("hi", rat s.hi.toRat),
    ("coords", arr (s.coords.map fun (a, d) =>
      obj [("num", toJson a.toArray.toList), ("den", toJson d)]))]

private def count (j : Nat) (f : KPoly) (c : Count) : Json :=
  obj [("level", toJson j), ("poly", terms f), ("zero", toJson c.zero),
    ("total", toJson c.total), ("below", toJson c.below), ("isRoot", toJson c.isRoot)]

private def point (p : Cert.Point) : Json :=
  obj [("sample", sample p.sample),
    ("counts", toJson (p.counts.map (·.map fun (j, f, c) => count j f c)))]

private def prod (p : Cert.Prod) : Json :=
  obj [("c", toJson p.c), ("d", toJson p.d),
    ("factors", arr (p.factors.map fun (j, i, e) => toJson [j, i, e]))]

private def cell : Covering.Cell → Json
  | .section i => obj [("section", toJson i)]
  | .sector lo hi => obj [("lo", toJson lo), ("hi", toJson hi)]

private def known (w : Cert.Known) : Json :=
  obj [("sign", toJson w.sign.sign), ("factors", prod w.factors)]

mutual
private partial def node : Covering.Node → Json
  | .conflict c m p a => obj [("cell", cell c), ("members", toJson m), ("point", point p),
      ("atoms", arr (a.map fun w => (w.map known).getD Json.null))]
  | .split c m p s => obj [("cell", cell c), ("members", toJson m), ("point", point p),
      ("cover", cover s)]

private partial def cover : Covering.Cover → Json
  | .mk fam req chain children assign _ =>
    obj [("family", arr (fam.map terms)), ("req", arr (req.map prod)),
      ("chain", arr (chain.map fun b =>
        obj [("member", toJson b.member), ("index", toJson b.index), ("point", point b.point)])),
      ("children", arr (children.map node)), ("assign", toJson assign)]
end

/-- One record per `unsat` case: the refutation `Covering.refutationAuto` exports, its
operator, and whether `Covering.checkRefutationWith` accepts it. -/
private def emitRefutation (case : Corpus.Case) : IO Unit := do
  let φ := case.formula
  let .unsat c := search φ | return
  let (operator, checked, cert) := match Covering.refutationAuto φ c with
    | .ok (op, cert) =>
      (toJson (opName op), toJson (Covering.checkRefutationWith op case.arity φ.kernelBody cert),
        cover cert)
    | .error _ => (Json.null, Json.null, Json.null)
  -- `library`, `profile` and `seed` are provenance metadata, as in `emitCase`.
  IO.println (obj [("schema", toJson "hex-coverings"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexCoverings"), ("profile", toJson "ci"),
    ("seed", toJson (20261211 : Nat)), ("case", toJson case.name), ("kind", toJson "refutation"),
    ("arity", toJson case.arity), ("body", body φ.kernelBody), ("operator", operator),
    ("checked", checked), ("cover", cert)]).compress

def refutations : IO Unit := (Corpus.all ++ Corpus.fallback ++ Corpus.biconditionals).forM emitRefutation

/-- Declarations checking one exported model certificate in the kernel. -/
def leanModel (index : Nat) (name : String) : IO (Option String) := do
  let some case := (Corpus.all ++ Corpus.fallback ++ Corpus.biconditionals).find? (·.name == name)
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
  let some case := (Corpus.all ++ Corpus.fallback ++ Corpus.biconditionals).find? (·.name == name)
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
  | ["refutations"] => do Hex.Coverings.Emit.refutations; return 0
  | [] => do Hex.Coverings.Emit.run; return 0
  | _ => do
    IO.eprintln ("usage: hexcoverings_emit_fixtures " ++
      "[refutations | lean-models CASE... | lean-refutations CASE...]")
    return 2
