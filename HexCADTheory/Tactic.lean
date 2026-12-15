/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Cert
public import HexCoveringsTheory.Tactic
public meta import HexCAD.Cert
public meta import HexRealFormulaTheory.Reify

/-!
# The `cad` tactic

`cad` proves a first-order goal over `ℝ` by cylindrical algebraic decomposition. Quantifiers
may alternate. The real variables of the local context are free parameters.

* A goal `P ↔ R` whose right-hand side reifies quantifier-free is a quantifier elimination: `P` is reified as a
  prenex formula over the parameters, `R` as its answer, and a certificate shows that they
  agree at every value of the parameters.
* Any other goal is proved true at every value of the parameters, with the answer `True`.

In both modes the hypotheses of the local context that reify quantifier-free over the
parameters are used, as with `nra`. A goal `G` under hypotheses `H` is proved as `H → G`. For
an equivalence the hypotheses are reverted into both sides: `(H → P) ↔ (H → R)` is eliminated,
which is equivalent to `H → (P ↔ R)` pointwise (both sides are true where `H` fails), so no
case changes what is asked. Other hypotheses are dropped, and a false verdict reached without
them reports the goal undecided, naming each one. The answer's atoms must be
products of projection factors; when they are not, export fails and the goal is refused.

Elimination runs as compiled code (`Hex.CAD.qeRunEIO` under `Hex.CAD.Cert.certOptions`:
Collins' operator, refusing projection levels above the kernel's determinant budget before
expanding them), with `Core.checkSystem` before every projection level, factorization,
determinant minor and lifted cell, so `maxHeartbeats` and cancellation interrupt it. Its free
cells decide whether the stated answer is right, so a goal that is false somewhere is reported,
never proved. The exported certificate is vetted by the compiled
checker, quoted as a literal, the kernel evaluates `Hex.CAD.Cert.checkQE`, and
`HexCADTheory.checkQE_sound_prenex` concludes. The reifier of `nra` supplies the formulas and
their equivalence with the goal; the certificate syntax shares `nra`'s quoting.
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

/-- Quote the optional evaluation point of a chain certificate. -/
def kronPoint : Option Hex.Coverings.Chain.Kron.Point → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Hex.Coverings.Chain.Kron.Point)
  | some p =>
    mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Hex.Coverings.Chain.Kron.Point)
      (mkApp2 (mkConst ``Hex.Coverings.Chain.Kron.Point.mk) (toExpr p.W) (toExpr p.vars))

/-- Quote an optional subresultant-chain certificate with its inputs. -/
def chainCert : Option Hex.Coverings.Chain.Witness → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Hex.Coverings.Chain.Witness)
  | some w =>
    let c := w.cert
    mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Hex.Coverings.Chain.Witness)
      (mkApp4 (mkConst ``Hex.Coverings.Chain.Witness.mk) (toExpr w.f) (toExpr w.g)
        (mkAppN (mkConst ``Hex.Coverings.Chain.Cert.mk) #[toExpr c.h₂, toExpr c.g₃,
          listExpr q(Hex.Coverings.Chain.Step) (c.steps.map fun s =>
            mkApp2 (mkConst ``Hex.Coverings.Chain.Step.mk) (toExpr s.h) (toExpr s.next))])
        (kronPoint w.point))

/-- Quote the chain certificates of a covering. -/
def resCerts (rc : Hex.CAD.Cert.ResCerts) : Expr :=
  mkApp2 (mkConst ``Hex.CAD.Cert.ResCerts.mk)
    (listExpr q(Option Hex.Coverings.Chain.Witness) (rc.args.map chainCert))
    (listExpr q(List (List (Option Hex.Coverings.Chain.Witness))) (rc.prim.map fun m =>
      listExpr q(List (Option Hex.Coverings.Chain.Witness)) (m.map fun ps =>
        listExpr q(Option Hex.Coverings.Chain.Witness) (ps.map chainCert))))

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

private unsafe def evalPrenexUnsafe (n : Nat) (e : Expr) : MetaM (Prenex n) :=
  evalExpr (Prenex n) (mkApp (mkConst ``Prenex) (toExpr n)) e

@[implemented_by evalPrenexUnsafe]
private opaque evalPrenex (n : Nat) (e : Expr) : MetaM (Prenex n)

private unsafe def evalQFUnsafe (n : Nat) (e : Expr) : MetaM (QF n) :=
  evalExpr (QF n) (mkApp (mkConst ``QF) (toExpr n)) e

@[implemented_by evalQFUnsafe]
private opaque evalQF (n : Nat) (e : Expr) : MetaM (QF n)

/-- A certificate that the prenex formula `φ` is equivalent to `ψ`, from a compiled run,
checked by the compiled checker before it is quoted. With `truth` the answer `ψ` is `True`.
A false verdict is final only when no hypothesis was dropped (`dropped`). -/
def certificate {n : Nat} (φ : Prenex n) (ψ : QF n) (truth : Bool)
    (dropped : Array Reify.Dropped) : MetaM Hex.CAD.Cert.QECert := do
  let refute (verdict : String) : MetaM Unit := do
    if let some msg ← Reify.undecided? "cad" m!"{verdict}" dropped then throwError msg
    throwError "cad: {verdict}"
  let v := φ.toView
  -- The `EIO` entry points: at `MetaM` the solver would be specialized into this module,
  -- which is not precompiled, and run in the interpreter.
  let tick ← Reify.tickEIO "cad"
  let run ← match ← (Hex.CAD.qeRunEIO tick n v.prefix.toArray v.matrix
      (Hex.CAD.Cert.certOptions) : EIO Exception _) with
    | .ok run => pure run
    | .error e => throwError "cad: failed: {e}"
  let answer := run.result.formula
  if truth && answer matches .ff then refute "the goal is false"
  -- The run's free cells decide whether `ψ` is the answer, independently of the certificate.
  let cells := Hex.CAD.freeCells n run.tree (Hex.Coverings.holdsAt #[] answer)
  unless cells.all fun c => Hex.Coverings.holdsAt c.sample ψ == c.truth do
    if truth then refute "the goal is false for some value of the parameters"
    else refute "the stated answer disagrees with the elimination"
  let S : Hex.CAD.Cert.Statement :=
    { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := ψ.kernelBody }
  let some cert ← (Hex.CAD.Cert.exportCertEIO tick run.problem ψ run.tree : EIO Exception _)
    | throwError "cad: certificate export failed: the answer's atoms must be products of \
        projection factors, within the export fuel and the degree and determinant budgets"
  unless Hex.CAD.Cert.checkQE S cert do
    throwError "cad: internal error: the checker rejects the exported certificate"
  return cert

/-- The kernel-checked equivalence `∀ ρ, φ.toProp ρ ↔ ψ.toProp ρ` of the quoted prenex formula
`φ` and quantifier-free formula `ψ` of arity `n`. -/
def soundness (n : Nat) (φ ψ : Expr) (cert : Hex.CAD.Cert.QECert) : MetaM Expr := do
  let certE := Quote.cover (← Hex.Coverings.Tactic.Quote.make) cert
  let nE := toExpr n
  let view ← mkAppOptM ``Prenex.toView #[nE, φ]
  let S ← mkAppM ``Hex.CAD.Cert.Statement.mk #[nE, ← mkAppM ``Prenex.View.prefix #[view],
    ← mkAppOptM ``QF.kernelBody #[none, ← mkAppM ``Prenex.View.matrix #[view]],
    ← mkAppOptM ``QF.kernelBody #[nE, ψ], mkConst ``Hex.CAD.Operator.collins]
  let checked ← kernelCheck (mkApp2 (mkConst ``Hex.CAD.Cert.checkQE) S certE)
  return mkAppN (mkConst ``HexCADTheory.checkQE_sound_prenex) #[nE, φ, ψ, certE, checked]

/-- Prove `P ↔ R` over the real parameters `params`, under the antecedents `hyps`, by
eliminating `hyps → P` with the answer `ψE`, the quantifier-free reification of `hyps → R`
with equivalence proof `hψ`. The hypotheses `dropped` are unused. -/
def proveIff (goal : MVarId) (params hyps : Array Expr) (dropped : Array Reify.Dropped)
    (p : Expr) (ψE hψ : Expr) : MetaM Unit := do
  let n := params.size
  let rp ← Reify.reify! p params hyps
  let cert ← certificate (← evalPrenex n rp.formula) (← evalQF n ψE) false dropped
  let sound ← soundness n rp.formula ψE cert
  let ρ ← Reify.valuation params
  -- `(H → P) ↔ φ ↔ ψ ↔ (H → R)` at the valuation of the parameters, then discharge `H`
  let mut proof ← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[mkApp rp.proof ρ],
    ← mkAppM ``Iff.trans #[mkApp sound ρ, mkApp hψ ρ]]
  for h in hyps do
    proof ← mkAppM ``HexCADTheory.iff_of_imp_iff #[proof, h]
  let target ← instantiateMVars (← goal.getType)
  unless ← isDefEq (← inferType proof) target do
    throwError "cad: internal error: the proof does not match the goal"
  goal.assign proof

/-- Prove `target` at every value of the real parameters `params`, under the antecedents
`hyps`, with the hypotheses `dropped` unused. -/
def proveTrue (goal : MVarId) (params hyps : Array Expr) (dropped : Array Reify.Dropped)
    (target : Expr) : MetaM Unit := do
  let n := params.size
  let r ← Reify.reify! target params hyps
  let ψE ← mkAppOptM ``QF.tt #[toExpr n]
  let cert ← certificate (← evalPrenex n r.formula) .tt true dropped
  let sound ← soundness n r.formula ψE cert
  let ρ ← Reify.valuation params
  let holds ← mkAppM ``Iff.mpr #[mkApp sound ρ, mkConst ``True.intro]
  let proof := mkAppN (← mkAppM ``Iff.mp #[mkApp r.proof ρ, holds]) hyps
  unless ← isDefEq (← inferType proof) target do
    throwError "cad: internal error: the proof does not match the goal"
  goal.assign proof

/-- Prove a first-order goal over `ℝ`, with alternating quantifiers, by a kernel-checked
cylindrical algebraic decomposition. A goal `P ↔ R` with `R` quantifier-free is checked as the
quantifier elimination of `P`; any other goal, including an equivalence with a quantified
right-hand side, is proved true. -/
syntax (name := cadTac) "cad" : tactic

@[tactic cadTac] def evalCad : Tactic := fun _ ↦ do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let params ← localReals
    let (hyps, dropped) ← Reify.contextHyps params
    let qe? ← match target.iff? with
      | some (p, r) => do
        let rr ← Reify.reify! r params hyps
        pure <| match rr.qf?, rr.qfProof? with
          | some ψE, some hψ => some (p, ψE, hψ)
          | _, _ => none
      | none => pure none
    match qe? with
    | some (p, ψE, hψ) => proveIff goal params hyps dropped p ψE hψ
    | none => proveTrue goal params hyps dropped target
  replaceMainGoal []

end Hex.CAD.Tactic
