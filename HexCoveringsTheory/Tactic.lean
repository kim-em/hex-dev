/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cover
public import HexCoveringsTheory.Model
public meta import HexCoverings.Solve
public meta import HexRealFormulaTheory.Reify

/-!
# The `nra` tactic

`nra` proves a quantifier-free polynomial goal over `ℝ` under a block of universal or a
block of existential real binders, by cylindrical coverings.

* A universal goal `∀ x₁ … xₙ, G` (hypotheses among the binders are allowed) is proved by
  refuting `¬ G`: the search runs as compiled code, its refutation certificate is quoted as a
  literal, the kernel evaluates `Cert.checkRefutation`, and `checkRefutation_sound_not` concludes.
* An existential goal `∃ x₁ … xₙ, G` is proved by a model certificate through `checkModel_sound`.

For a universal goal the real variables of the local context are parameters and its
hypotheses that reify over them are antecedents. An existential goal may not mention them.

The shared reifier supplies the formula and its equivalence with the goal. A model of `¬ G`
(a counterexample) or a refutation of an existential goal is reported, never used as a proof.
-/

public meta section

namespace Hex.Coverings.Tactic

open Lean Meta Elab Lean.Elab.Tactic Qq Hex Hex.RealFormula

/-! ## Quoting certificates -/

/-- A list literal of quoted elements. -/
def listExpr {α : Type} (ty : Expr) (f : α → MetaM Expr) (xs : List α) : MetaM Expr := do
  mkListLit ty (← xs.mapM f)

/-- An array literal of quoted elements. -/
def arrayExpr {α : Type} (ty : Expr) (f : α → MetaM Expr) (xs : Array α) : MetaM Expr := do
  mkArrayLit ty (← xs.toList.mapM f)

def intExpr (z : Int) : MetaM Expr := pure (toExpr z)

/-- The coefficient type and instance arguments `[Zero R] [DecidableEq R]` of the dense
polynomial abbreviation `name`. Quoting reuses them: instance search in this Mathlib context
finds Mathlib's instances, which are definitionally equal but block kernel replay. -/
def polyArgs (name : Name) : MetaM (Array (Option Expr)) := do
  let ty ← whnfR (mkConst name)
  unless ty.isAppOfArity ``DensePoly 3 do throwError "nra: unexpected {name}"
  return ty.getAppArgs.map some

def ofCoeffsExpr (name : Name) (coeffs : Expr) : MetaM Expr := do
  mkAppOptM ``DensePoly.ofCoeffs ((← polyArgs name).push coeffs)

def zpolyExpr (p : ZPoly) : MetaM Expr := do
  ofCoeffsExpr ``ZPoly (← arrayExpr q(Int) intExpr p.toArray)

def bpolyExpr (p : BPoly) : MetaM Expr := do
  ofCoeffsExpr ``BPoly (← arrayExpr q(ZPoly) zpolyExpr p.toArray)

def dyadicExpr (d : Dyadic) : MetaM Expr := do
  let q := d.toRat
  pure (mkApp2 (mkConst ``Dyadic.ofIntWithPrec) (toExpr q.num) (toExpr (q.den.log2 : Int)))

def endpointExpr : Endpoint Dyadic → MetaM Expr
  | .negInf => mkAppOptM ``Endpoint.negInf #[q(Dyadic)]
  | .posInf => mkAppOptM ``Endpoint.posInf #[q(Dyadic)]
  | .finite d => do mkAppM ``Endpoint.finite #[← dyadicExpr d]

def stepExpr (s : RemainderStep Int) : MetaM Expr := do
  mkAppOptM ``RemainderStep.mk ((← polyArgs ``ZPoly) ++
    #[some (toExpr s.leftScale), some (← zpolyExpr s.quotient), some (toExpr s.rightScale)])

def chainExpr (c : SignedRemainderChain Int) : MetaM Expr := do
  let terminal ← match c.terminal with
    | none => mkAppOptM ``Option.none #[q(Int × ZPoly)]
    | some (a, p) => do mkAppM ``Option.some #[← mkAppM ``Prod.mk #[toExpr a, ← zpolyExpr p]]
  let args ← polyArgs ``ZPoly
  let stepTy ← mkAppOptM ``RemainderStep args
  let fields := #[← arrayExpr q(ZPoly) zpolyExpr c.chain, toExpr c.degrees, ← stepExpr c.initial,
    ← arrayExpr stepTy stepExpr c.steps, terminal]
  mkAppOptM ``SignedRemainderChain.mk (args ++ fields.map some)

def tarskiExpr (c : IntTarskiCertificate) : MetaM Expr := do
  let args ← polyArgs ``ZPoly
  mkAppOptM ``TarskiCertificate.mk #[q(Int), q(Dyadic), q(Unit), args[1]!, args[2]!, q(()),
    ← zpolyExpr c.head, ← zpolyExpr c.queryPoly, ← endpointExpr c.lower, ← endpointExpr c.upper,
    ← chainExpr c.squarefree, ← chainExpr c.remainders, toExpr c.lowerSigns,
    toExpr c.upperSigns, toExpr c.lowerVariations, toExpr c.upperVariations, toExpr c.value]

def sampleExpr (s : LiteralSample) : MetaM Expr := do
  let coord (c : ZPoly × Nat) : MetaM Expr := do mkAppM ``Prod.mk #[← zpolyExpr c.1, toExpr c.2]
  mkAppM ``LiteralSample.mk #[← zpolyExpr s.m, ← dyadicExpr s.lo, ← dyadicExpr s.hi,
    ← listExpr q(ZPoly × Nat) coord s.coords, ← tarskiExpr s.count]

def witnessExpr (w : SignWitness) : MetaM Expr := do
  mkAppM ``SignWitness.mk #[toExpr w.scale, ← zpolyExpr w.quotient, ← zpolyExpr w.remainder,
    toExpr w.sign, ← tarskiExpr w.cert]

def modelExpr (c : ModelCert) : MetaM Expr := do
  mkAppM ``ModelCert.mk #[← sampleExpr c.sample, ← listExpr q(SignWitness) witnessExpr c.signs]

def rstepExpr (s : Step) : MetaM Expr := do
  mkAppM ``Step.mk #[toExpr s.scale, ← bpolyExpr s.quotient, ← bpolyExpr s.next,
    toExpr s.nextScale, ← bpolyExpr s.carry, ← witnessExpr s.nextLead]

def rchainExpr (c : Chain) : MetaM Expr := do
  mkAppM ``Chain.mk #[toExpr c.scale, ← bpolyExpr c.head, ← bpolyExpr c.carry,
    ← witnessExpr c.headLead, ← listExpr q(Step) rstepExpr c.steps]

def factExpr (f : Fact) : MetaM Expr := do
  mkAppM ``Fact.mk #[← rchainExpr f.chain, ← dyadicExpr f.lo, ← dyadicExpr f.hi,
    ← witnessExpr f.loSide, ← witnessExpr f.hiSide, ← listExpr q(SignWitness) witnessExpr f.loSigns,
    ← listExpr q(SignWitness) witnessExpr f.hiSigns, ← witnessExpr f.atPoint]

def pointExpr (p : Cert.Point) : MetaM Expr := do
  let entry (e : Nat × KPoly × Fact) : MetaM Expr := do
    mkAppM ``Prod.mk #[toExpr e.1, ← mkAppM ``Prod.mk #[toExpr e.2.1, ← factExpr e.2.2]]
  mkAppM ``Cert.Point.mk #[← sampleExpr p.sample, ← listExpr q(ℕ × KPoly × Fact) entry p.facts]

def cellExpr : Cert.Cell → MetaM Expr
  | .root k a => pure (mkApp2 (mkConst ``Cert.Cell.root) (toExpr k) (toExpr a))
  | .sector lo hi => pure (mkApp2 (mkConst ``Cert.Cell.sector) (toExpr lo) (toExpr hi))

def prodExpr (p : Cert.Prod) : MetaM Expr :=
  pure (mkApp3 (mkConst ``Cert.Prod.mk) (toExpr p.c) (toExpr p.d) (toExpr p.factors))

def knownExpr (k : Cert.Known) : MetaM Expr := do
  mkAppM ``Cert.Known.mk #[← witnessExpr k.sign, ← prodExpr k.factors]

def optKnownExpr : Option Cert.Known → MetaM Expr
  | none => mkAppOptM ``Option.none #[q(Cert.Known)]
  | some k => do mkAppM ``Option.some #[← knownExpr k]

def boundaryExpr (b : Cert.Boundary) : MetaM Expr := do
  mkAppM ``Cert.Boundary.mk #[toExpr b.aliases, ← pointExpr b.point]

mutual
partial def nodeExpr : Cert.Node → MetaM Expr
  | .conflict c m p a => do
    mkAppM ``Cert.Node.conflict #[← cellExpr c, toExpr m, ← pointExpr p,
      ← listExpr q(Option Cert.Known) optKnownExpr a]
  | .split c m p s => do
    mkAppM ``Cert.Node.split #[← cellExpr c, toExpr m, ← pointExpr p, ← coverExpr s]

partial def coverExpr : Cert.Cover → MetaM Expr
  | .mk fam proj chain children assign => do
    mkAppM ``Cert.Cover.mk #[toExpr fam, ← listExpr q(Cert.Prod) prodExpr proj,
      ← listExpr q(Cert.Boundary) boundaryExpr chain, ← listExpr q(Cert.Node) nodeExpr children,
      toExpr assign]
end

/-! ## Running the procedure -/

private unsafe def evalQFUnsafe (n : Nat) (e : Expr) : MetaM (QF n) :=
  evalExpr (QF n) (mkApp (mkConst ``QF) (toExpr n)) e

@[implemented_by evalQFUnsafe]
private opaque evalQF (n : Nat) (e : Expr) : MetaM (QF n)

/-- A kernel-checked proof of `check = true` for a closed Boolean `check`. -/
def kernelCheck (check : Expr) : MetaM Expr := do
  let type ← mkEq check (mkConst ``Bool.true)
  let proof ← mkEqRefl (mkConst ``Bool.true)
  mkAuxTheorem type proof (zetaDelta := true)

/-- Reify a quantifier-free proposition over `params` with antecedents `hyps`. -/
def reifyQF (target : Expr) (params hyps : Array Expr) :
    MetaM (Expr × Expr × QF params.size) := do
  let r ← Reify.reify! target params hyps
  let some qf := r.qf? | throwError "nra: the goal body is not quantifier-free"
  let some h := r.qfProof? | throwError "nra: the goal body is not quantifier-free"
  return (qf, h, ← evalQF params.size qf)

/-- The real variables of the local context, in context order. -/
def localReals : MetaM (Array Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail || d.isLet do
      if ← isDefEq d.type q(ℝ) then xs := xs.push d.toExpr
  return xs

/-- Prove a universal goal, after introducing its binders, by refuting the negated body. The
real variables of the local context are the parameters. The antecedents are the introduced
hypotheses and the hypotheses of the local context that reify on their own over the
parameters. -/
def proveForall (goal : MVarId) : MetaM Unit := do
  let (fvars, goal) ← goal.intros
  goal.withContext do
    for x in fvars do
      let ty ← inferType (.fvar x)
      unless (← isDefEq ty q(ℝ)) || (← isProp ty) do
        throwError "nra: binder {Expr.fvar x} is neither real nor a hypothesis"
    let params ← localReals
    let mut hyps := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet || !(← isProp d.type) then continue
      if fvars.contains d.fvarId then hyps := hyps.push d.toExpr
      else if let .ok r ← Reify.reify (← instantiateMVars d.type) params then
        if r.qf?.isSome then hyps := hyps.push d.toExpr
    let target ← instantiateMVars (← goal.getType)
    let (qf, h, φ) ← reifyQF target params hyps
    let n := params.size
    match solve (QF.not φ) with
    | .unsat cert =>
      let certE ← coverExpr cert
      let body ← mkAppM ``QF.kernelBody #[← mkAppM ``QF.not #[qf]]
      let check := mkApp3 (mkConst ``Cert.checkRefutation) (toExpr n) body certE
      let checked ← kernelCheck check
      let ρ ← Reify.valuation params
      let all ← mkAppM ``HexCoveringsTheory.checkRefutation_sound_not #[checked]
      let proof := mkAppN (← mkAppM ``Iff.mp #[mkApp h ρ, mkApp all ρ]) hyps
      unless ← isDefEq (← inferType proof) target do
        throwError "nra: internal error: the proof does not match the goal"
      goal.assign proof
    | .sat _ => throwError "nra: the goal is false; the search found a counterexample"
    | .unknown reason => throwError "nra: failed: {reason}"

/-- Rebuild the existential `t` over its last `n - i` real binders with witnesses
`ρ i, …, ρ (n - 1)` and a proof `src` of the body. -/
partial def introWitnesses (n : Nat) (ρ src t : Expr) (i : Nat) : MetaM Expr := do
  if i = n then
    unless ← isDefEq (← inferType src) t do
      throwError "nra: internal error: the witness does not match the goal"
    return src
  let some (ty, p) := (← whnfR t).app2? ``Exists | throwError "nra: internal error"
  let w := mkApp ρ (← Reify.quoteFin n i)
  let inner ← introWitnesses n ρ src (p.beta #[w]) (i + 1)
  return mkApp4 (mkConst ``Exists.intro [1]) ty p w inner

/-- Prove the existential `goal`, whose real binders are `xs` and whose body is `body`, from a
model of the body. -/
def proveModel (goal : MVarId) (body : Expr) (xs : Array Expr) : MetaM Unit := do
  if xs.isEmpty then throwError "nra: the goal is neither universal nor existential over ℝ"
  let (qf, h, φ) ← reifyQF body xs #[]
  let n := xs.size
  match solve φ with
  | .sat cert =>
    let certE ← modelExpr cert
    let check := mkApp3 (mkConst ``checkModel) (toExpr n) (← mkAppM ``QF.kernelBody #[qf]) certE
    let checked ← kernelCheck check
    let ex ← mkAppM ``HexCoveringsTheory.checkModel_sound_qf #[checked]
    let target ← instantiateMVars (← goal.getType)
    let nQ : Q(ℕ) := toExpr n
    let proof ← withLocalDeclD `ρ q(Fin $nQ → ℝ) fun ρ ↦ do
      withLocalDeclD `hρ (← mkAppM ``QF.toProp #[qf, ρ]) fun hρ ↦ do
        let src ← mkAppM ``Iff.mp #[mkApp h ρ, hρ]
        mkLambdaFVars #[ρ, hρ] (← introWitnesses n ρ src target 0)
    goal.assign (← mkAppM ``Exists.elim #[ex, proof])
  | .unsat _ => throwError "nra: the goal is false; the formula has no real solution"
  | .unknown reason => throwError "nra: failed: {reason}"

/-- Open the real existential binders of `t` as local constants, then prove the goal from a
model of the body. -/
partial def proveExists (goal : MVarId) (t : Expr) (xs : Array Expr := #[]) : MetaM Unit := do
  match (← whnfR t).app2? ``Exists with
  | some (ty, .lam x _ body _) =>
    if ← isDefEq ty q(ℝ) then
      withLocalDeclD x ty fun v ↦ proveExists goal (body.instantiate1 v) (xs.push v)
    else proveModel goal t xs
  | _ => proveModel goal t xs

/-- Prove a quantifier-free polynomial goal over `ℝ` under universal or existential real binders
by a kernel-checked coverings certificate. -/
syntax (name := nraTac) "nra" : tactic

@[tactic nraTac] def evalNra : Tactic := fun _ ↦ do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    if target.isAppOfArity ``Exists 2 then
      if (← localReals).any fun x => target.containsFVar x.fvarId! then
        throwError "nra: an existential goal may not mention real variables of the local context"
      proveExists goal target
    else proveForall goal
  replaceMainGoal []

end Hex.Coverings.Tactic
