/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Lazard
public import HexCoveringsTheory.Tactic
public meta import HexCAD.Cert
public meta import HexCAD.LaplaceWork
public meta import HexRealFormulaTheory.Reify

/-!
# The `cad` tactic

`cad` proves a first-order goal over `ℝ` by cylindrical algebraic decomposition. Quantifiers
may alternate. The real variables of the local context are free parameters.

* A goal `P ↔ R` whose right-hand side reifies quantifier-free is a quantifier elimination: `P` is
  reified as a prenex formula over the parameters, `R` as its answer, and a certificate shows that
  they agree at every value of the parameters.
* Any other goal is proved true at every value of the parameters, with the answer `True`.

In both modes the hypotheses of the local context that reify quantifier-free over the
parameters are used, as with `nra`. A goal `G` under hypotheses `H` is proved as `H → G`. For
an equivalence the hypotheses are reverted into both sides: `(H → P) ↔ (H → R)` is eliminated,
which is equivalent to `H → (P ↔ R)` pointwise (both sides are true where `H` fails), so no
case changes what is asked. Other hypotheses are dropped, and a false verdict reached without
them reports the goal undecided, naming each one. A certificate states the answer through
the projection factors of `P`, so the answer's atoms must be products of them; when export, after
any fallback, fails with `Hex.CAD.Cert.answerUnfactored` (an answer atom is not such a product, or
its sign witness cannot be formed), `cad` tries to prove the equivalence true instead, as a goal
whose two sides are both projected.

Elimination runs as compiled code (`Hex.CAD.Cert.proveEIO` under `Hex.CAD.Cert.certOptions`), with
`Core.checkSystem` before every projection level, factorization, principal subresultant coefficient
evaluated through `Hex.Coverings.Poly.pscM` and inside it as `pscM` does (for a resultant, inside
Brown's sequence before each step, coefficient product and exact division other than sign changes;
Collins self pairs are in closed form and run none), stack member and lifted cell, so
`maxHeartbeats` and cancellation interrupt it. The dense-coefficient limit bounds the input and
every projection polynomial of the run and of its export (`Hex.Coverings.denseName`,
`Hex.Coverings.projectionName`); export also has its own guards on sample degrees and refinement
(`Hex.Coverings.Budget.exportDegree`, `exportFuel`). The projection operator is Lazard's by default
(`cad (operator := .mcCallum)` or `.collins` chooses another); a level that is not a certified
squarefree basis, a nullified member that McCallum's lifting refuses, or a certificate that fails to
export or check falls back to Collins'. A free cell at whose sample the stated answer differs from
the run's is a compiled diagnosis that the goal is false somewhere, which is reported, never proved;
the report waits until the compiled checker accepts a certificate of the run's own answer. A stated
answer that agrees with the run's at every free sample can still differ inside a free cell, since
the cells are sign-invariant only for the projection of `P`; such an answer has an atom that is not
a product of projection factors, so `cad` tries to prove the equivalence true instead. Export checks
the system before every sample point, root-count fact, stack root isolation, projection member,
resultant certificate (and before each step, coefficient product and exact division of its Brown
sequence other than sign changes, `Hex.Coverings.Chain.produceM`) and cell, and its error names an
export limit that was hit. The exported certificate is vetted by the compiled checker
(`Hex.CAD.Cert.checkQEM`, which checks the system at every cover, node and resultant), its resultant
witnesses are checked canonical (`Hex.CAD.Cert.Cover.canonicalEIO`), it is quoted as a shared
literal, the kernel evaluates `Hex.CAD.Cert.checkQE` under the certificate's operator, and
`HexCADTheory.checkQE_sound_prenex` concludes. The reifier of `nra` supplies the formulas and their
equivalence with the goal; the certificate syntax shares `nra`'s quoting.

Before the kernel check, the compiled estimate of the kernel's Laplace expansion work
(`Hex.CAD.Cert.LaplaceWork.qe`) is traced under `trace.cad.laplace` and reported as information
above `Hex.Coverings.LaplaceWork.laplaceInfo`; it never declines.
-/

public meta section

namespace Hex.CAD.Tactic

open Lean Meta Elab Lean.Elab.Tactic Qq Hex Hex.RealFormula
open Hex.Coverings.Tactic (kernelCheck localReals)

/-! ## Quoting certificates -/

namespace Quote
open Hex.Coverings.Tactic Hex.Coverings.Tactic.Quote

variable (Q : Hex.Coverings.Tactic.Quote)

/-- Quote a link to the parent sample. -/
def link (l : Hex.CAD.Cert.Link) : Expr :=
  mkAppN (mkConst ``Hex.CAD.Cert.Link.mk) #[Q.zpoly l.r, toExpr l.e, Q.witness l.root,
    Q.witness l.loSide, Q.witness l.hiSide,
    listExpr q(Hex.Coverings.SignWitness) (l.coords.map Q.witness)]

/-- Quote fibre evidence. -/
def fibre (e : Hex.CAD.Cert.Fibre) : Expr :=
  mkAppN (mkConst ``Hex.CAD.Cert.Fibre.mk) #[toExpr e.exps,
    listExpr q(Hex.Coverings.SignWitness) (e.zeros.map Q.witness), toExpr e.deg,
    Q.witness e.nonzero]

mutual
/-- Quote a child of a covering. -/
partial def node : Hex.CAD.Cert.Node → Expr
  | .leaf c m p a v ans =>
    mkAppN (mkConst ``Hex.CAD.Cert.Node.leaf) #[cell c, toExpr m, Q.point p,
      listExpr q(Option Hex.Coverings.Cert.Known) (a.map Q.optKnown), toExpr v,
      listExpr q(Hex.Coverings.Cert.Known) (ans.map Q.known)]
  | .split c m p s ans =>
    mkAppN (mkConst ``Hex.CAD.Cert.Node.split) #[cell c, toExpr m, Q.point p, cover s,
      listExpr q(Hex.Coverings.Cert.Known) (ans.map Q.known)]

/-- Quote a covering. -/
partial def cover : Hex.CAD.Cert.Cover → Expr
  | .mk fam proj chain chainLinks children childLinks assign nus rc =>
    mkAppN (mkConst ``Hex.CAD.Cert.Cover.mk) #[toExpr fam,
      listExpr q(Hex.Coverings.Cert.Prod) (proj.map prod),
      listExpr q(Hex.Coverings.Cert.Boundary) (chain.map Q.boundary),
      listExpr q(Hex.CAD.Cert.Link) (chainLinks.map (link Q)),
      listExpr q(Hex.CAD.Cert.Node) (children.map node),
      listExpr q(Hex.CAD.Cert.Link) (childLinks.map (link Q)), toExpr assign,
      listExpr q(Hex.CAD.Cert.Fibre) (nus.map (fibre Q)), resCerts rc]
end

end Quote

/-! ## Running the procedure -/

/-- The executable prenex formula of a reification over `n` parameters; an internal error if the
reification has a different number of parameters. -/
private def formulaAt (n : Nat) (r : Reify.Result) : MetaM (Prenex n) :=
  if h : r.parameters.size = n then pure (h ▸ r.formulaValue)
  else throwError "cad: internal error: the reification has {r.parameters.size} parameters, not {n}"

/-- The executable quantifier-free formula of a reification over `n` parameters, if it has `n`
parameters and is quantifier-free; `none` otherwise. -/
private def qfAt? (n : Nat) (r : Reify.Result) : Option (QF n) :=
  if h : r.parameters.size = n then (h ▸ r.scopedValue).toQF? else none

initialize registerTraceClass `cad
initialize registerTraceClass `cad.laplace

/-- Options of the `cad` tactic. -/
structure Config where
  /-- The projection operator tried first; Collins' operator is the fallback. -/
  operator : Hex.CAD.Operator := .lazard

/-- The elaborator of `cad`'s options. -/
declare_config_elab elabConfig Config

/-- The name of `op` in messages. -/
private def operatorName : Hex.CAD.Operator → String
  | .collins => "Collins'"
  | .mcCallum => "McCallum's"
  | .lazard => "Lazard's"

/-- A certificate that the prenex formula `φ` is equivalent to the caller's answer `ψ`, from a
compiled run under the operator of `cfg`, checked by the compiled checker before it is quoted.
`truth` is the mode: with it the caller proves a goal true and passes `ψ = True`. A false verdict is
reported only after the compiled checker accepts a certificate of the run's own answer
(`Hex.CAD.Cert.Outcome.wrong`); when that certificate fails to export or check, the tactic fails as
for any other failure. A false verdict is final only when no hypothesis was dropped (`dropped`).
Without `truth`, an export failure `Hex.CAD.Cert.answerUnfactored` after any fallback (an answer
atom is not a product of projection factors, or its sign witness cannot be formed) gives `none`, so
that the caller proves the equivalence true instead. -/
private def certificate {n : Nat} (cfg : Config) (φ : Prenex n) (ψ : QF n) (truth : Bool)
    (dropped : Array Reify.Dropped) :
    MetaM (Option (Hex.CAD.Cert.Statement × Hex.CAD.Cert.QECert)) := do
  let refute (verdict : String) :
      MetaM (Option (Hex.CAD.Cert.Statement × Hex.CAD.Cert.QECert)) := do
    if let some msg ← Reify.undecided? "cad" m!"{verdict}" dropped then throwError msg
    throwError "cad: {verdict}"
  -- Projection allocates `degIn k p + 1` dense coefficients in one step, which no heartbeat
  -- check interrupts.
  let limit ← Hex.RealFormula.Reify.denseLimit
  let remedy := Hex.Reflect.denseRemedy
  if let some e := (Hex.Coverings.denseDecline? limit remedy φ.toView.matrix).orElse fun _ =>
      Hex.Coverings.denseDecline? limit remedy ψ then
    throwError "cad: {e}"
  if let some left ← Hex.RealFormula.Reify.heartbeatsLeft then
    if ((Hex.Coverings.denseDecline? left "" φ.toView.matrix).orElse fun _ =>
        Hex.Coverings.denseDecline? left "" ψ).isSome then
      Core.throwMaxHeartbeat `cad `maxHeartbeats (← readThe Core.Context).maxHeartbeats
  -- The `EIO` entry points: at `MetaM` the solver would be specialized into this module,
  -- which is not precompiled, and run in the interpreter.
  let tick ← Reify.tickEIO "cad"
  -- Projection can raise degrees far above the input's; the same limit bounds every raw
  -- projection polynomial before it is factored.
  let (run, r) ← match ← (Hex.CAD.Cert.proveEIO tick φ ψ
      { operator := cfg.operator, projectionSize := limit
        projectionRemedy := Hex.Reflect.denseRemedy } : EIO Exception _) with
    | .ok x => pure x
    | .error e => throwError "cad: failed: {e}"
  -- `proveM` returns the run that its outcome is about; its operator differs from the requested
  -- one exactly when the run fell back to Collins'.
  let fellBack := run.result.operator != cfg.operator
  if fellBack then
    trace[cad] "fell back from {operatorName cfg.operator} operator to \
      {operatorName run.result.operator}: {Hex.CAD.Cert.fallbackCauses}"
  let under := if fellBack then
      s!" (under {operatorName run.result.operator} operator, the fallback from \
        {operatorName cfg.operator})"
    else ""
  match r with
  | .wrong =>
    -- A false verdict: `proveM` has checked a certificate of the run's own answer.
    refute (if !truth then "the stated answer disagrees with the elimination"
      else if run.result.formula matches .ff then "the goal is false"
      else "the goal is false for some value of the parameters")
  | .unexported e =>
    if !truth && e == Hex.CAD.Cert.answerUnfactored then
      trace[cad] "the answer's atoms are not products of projection factors; \
        proving the equivalence true"
      return none
    throwError "cad: certificate export failed: {e}{under}"
  | .rejected =>
    throwError "cad: internal error: the checker rejects the exported certificate{under}"
  | .certified S cert =>
    trace[cad] "certified under {repr S.operator}"
    Hex.Coverings.Tactic.reportLaplace "cad" `cad.laplace fun _ =>
      Hex.CAD.Cert.LaplaceWork.qe S cert
    return some (S, cert)

/-- The quoted operator `op`. -/
def quoteOperator : Hex.CAD.Operator → Expr
  | .collins => mkConst ``Hex.CAD.Operator.collins
  | .mcCallum => mkConst ``Hex.CAD.Operator.mcCallum
  | .lazard => mkConst ``Hex.CAD.Operator.lazard

/-- The kernel-checked equivalence `∀ ρ, φ.toProp ρ ↔ ψ.toProp ρ` of the quoted prenex formula
`φ` and quantifier-free formula `ψ` of arity `n`, from a certificate under `op`. A certificate
with a resultant witness whose point is not `Kron.pointFor`'s is declined before it is quoted,
by the compiled check `Hex.CAD.Cert.Cover.canonicalEIO`, which ticks before each witness. The
quoted certificate is maximally shared before it is used: quoting duplicates the subcertificates
the certificate shares, which can make a tree many times the size of its distinct subterms, and
the sharing pass of each declaration that contains it is cheaper on a shared term. -/
def soundness (n : Nat) (φ ψ : Expr) (op : Hex.CAD.Operator) (cert : Hex.CAD.Cert.QECert) :
    MetaM Expr := do
  let tick ← Reify.tickEIO "cad"
  unless ← (Hex.CAD.Cert.Cover.canonicalEIO tick cert : EIO Exception Bool) do
    throwError "cad: {Hex.CAD.Cert.nonCanonical}"
  let certE := ShareCommon.shareCommon' (Quote.cover (← Hex.Coverings.Tactic.Quote.make) cert)
  let nE := toExpr n
  let opE := quoteOperator op
  let view ← mkAppOptM ``Prenex.toView #[nE, φ]
  let S ← mkAppM ``Hex.CAD.Cert.Statement.mk #[nE, ← mkAppM ``Prenex.View.prefix #[view],
    ← mkAppOptM ``QF.kernelBody #[none, ← mkAppM ``Prenex.View.matrix #[view]],
    ← mkAppOptM ``QF.kernelBody #[nE, ψ], opE]
  let checked ← kernelCheck (mkApp2 (mkConst ``Hex.CAD.Cert.checkQE) S certE)
  return mkAppN (mkConst ``HexCADTheory.checkQE_sound_prenex) #[nE, φ, ψ, opE, certE, checked]

/-- Prove `P ↔ R` over the real parameters `params`, under the antecedents `hyps`, by
eliminating `hyps → P` with the answer `ψE`, the quantifier-free reification of `hyps → R`
with value `ψ` and equivalence `hψ` with `hyps → R` at the valuation of the parameters. The
hypotheses `dropped` are unused. When export fails with `Hex.CAD.Cert.answerUnfactored`
(`certificate` returns `none`), `whole` runs instead: it proves the equivalence true, projecting
both sides. -/
private def proveIff (cfg : Config) (goal : MVarId) (params hyps : Array Expr)
    (dropped : Array Reify.Dropped)
    (p : Expr) (ψE : Expr) (ψ : QF params.size) (hψ : Expr) (whole : MetaM Unit) : MetaM Unit := do
  let n := params.size
  let rp ← Reify.reify! p params hyps
  let some (S, cert) ← certificate cfg (← formulaAt n rp) ψ false dropped | whole
  let sound ← soundness n rp.formula ψE S.operator cert
  let ρ := rp.valuation
  -- `(H → P) ↔ φ ↔ ψ ↔ (H → R)` at the valuation of the parameters, then discharge `H`
  let mut proof ← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[rp.localProof],
    ← mkAppM ``Iff.trans #[mkApp sound ρ, hψ]]
  for h in hyps do
    proof ← mkAppM ``HexCADTheory.iff_of_imp_iff #[proof, h]
  let target ← instantiateMVars (← goal.getType)
  unless ← isDefEq (← inferType proof) target do
    throwError "cad: internal error: the proof does not match the goal"
  goal.assign proof

/-- Prove `target` at every value of the real parameters `params`, under the antecedents `hyps`,
with the answer `True`; the hypotheses `dropped` are unused, and make a false verdict
undecided. -/
private def proveTrue (cfg : Config) (goal : MVarId) (params hyps : Array Expr)
    (dropped : Array Reify.Dropped)
    (target : Expr) : MetaM Unit := do
  let n := params.size
  let r ← Reify.reify! target params hyps
  let ψE ← mkAppOptM ``QF.tt #[toExpr n]
  let some (S, cert) ← certificate cfg (← formulaAt n r) .tt true dropped
    | throwError "cad: internal error: no certificate"
  let sound ← soundness n r.formula ψE S.operator cert
  let ρ := r.valuation
  let holds ← mkAppM ``Iff.mpr #[mkApp sound ρ, mkConst ``True.intro]
  let proof := mkAppN (← mkAppM ``Iff.mp #[r.localProof, holds]) hyps
  unless ← isDefEq (← inferType proof) target do
    throwError "cad: internal error: the proof does not match the goal"
  goal.assign proof

/-- Prove a first-order goal over `ℝ`, with alternating quantifiers, by a kernel-checked cylindrical
algebraic decomposition. A goal `P ↔ R` with `R` quantifier-free is checked as the quantifier
elimination of `P`, or, when export, after any fallback, fails with `Hex.CAD.Cert.answerUnfactored`,
proved true as a whole; any other goal, including an equivalence with a quantified right-hand side,
is proved true. `cad (operator := op)` chooses the projection operator tried first (`Config`). -/
syntax (name := cadTac) "cad" optConfig : tactic

/-- Run `cad` with the options `cfg` on the main goal. -/
def run (cfg : Config := {}) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let params ← localReals
    let (hyps, dropped) ← Reify.contextHyps params
    let qe? ← match target.iff? with
      | some (p, r) => do
        let rr ← Reify.reify! r params hyps
        pure <| match rr.qf?, qfAt? params.size rr, rr.localQfProof? with
          | some ψE, some ψ, some hψ => some (p, ψE, ψ, hψ)
          | _, _, _ => none
      | none => pure none
    match qe? with
    | some (p, ψE, ψ, hψ) =>
      proveIff cfg goal params hyps dropped p ψE ψ hψ (proveTrue cfg goal params hyps dropped target)
    | none => proveTrue cfg goal params hyps dropped target
  replaceMainGoal []

/-- The elaborator of the `cad` tactic: `run` with the elaborated options. -/
@[tactic cadTac] def evalCad : Tactic := fun stx ↦ do
  run (← elabConfig stx[1])

end Hex.CAD.Tactic
