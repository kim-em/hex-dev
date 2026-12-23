/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringMcCallum
public import HexCoveringsTheory.Model
public meta import HexCoverings.Solve
public meta import HexCoverings.LaplaceWork
public meta import HexRealFormulaTheory.Reify

/-!
# The `nra` tactic

`nra` proves a quantifier-free polynomial goal over `ℝ` under a block of universal or a
block of existential real binders, by cylindrical coverings.

* A universal goal `∀ x₁ … xₙ, G` (hypotheses among the binders are allowed) is proved by
  refuting `¬ G`: the search runs as compiled code, its refutation certificate is quoted as a
  literal, the kernel evaluates `Covering.checkRefutationWith op`, and
  `Covering.checkRefutationWith_sound_not` concludes. The operator `op` is McCallum's
  projection when the exported certificate checks with it, and Collins' otherwise
  (`Covering.refutationAuto`).
* An existential goal `∃ x₁ … xₙ, G` is proved by a model certificate through `checkModel_sound`.

Before the kernel check of a refutation, the compiled estimate of the kernel's Laplace expansion
work (`LaplaceWork.refutation`) is traced under `trace.nra.laplace`, and reported as an
information message when it exceeds `LaplaceWork.laplaceInfo`. It never declines a goal.

For a universal goal the real variables of the local context are parameters and its
hypotheses that reify over them are antecedents. An existential goal may not mention them.

The shared reifier supplies the formula and its equivalence with the goal. A model of `¬ G`
(a counterexample) or a refutation of an existential goal is reported, never used as a proof.
-/

public meta section

namespace Hex.Coverings.Tactic

open Lean Meta Elab Lean.Elab.Tactic Qq Hex Hex.RealFormula

/-! ## Quoting certificates

Certificates are quoted by direct constant applications with explicit universe levels and
type arguments: inferring them with `mkAppM` dominates the quoting time of a large certificate.
-/

/-- A list literal of type `List ty`. -/
def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  let cons := mkApp (mkConst ``List.cons [0]) ty
  xs.foldr (mkApp2 cons) (mkApp (mkConst ``List.nil [0]) ty)

/-- An array literal of type `Array ty`. -/
private def arrayExpr (ty : Expr) (xs : List Expr) : Expr :=
  mkApp2 (mkConst ``List.toArray [0]) ty (listExpr ty xs)

/-- The pair `(a, b) : α × β`. -/
def pairExpr (α β a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b

/-- `some a : Option α`. -/
private def someExpr (α a : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) α a

/-- `none : Option α`. -/
private def noneExpr (α : Expr) : Expr := mkApp (mkConst ``Option.none [0]) α

/-- The coefficient type and instance arguments `[Zero R] [DecidableEq R]` of the dense
polynomial abbreviations `ZPoly` and `BPoly`. Quoting reuses them: instance search in this
Mathlib context finds Mathlib's instances, which are definitionally equal but block kernel
replay. -/
structure Quote where
  /-- The arguments of `DensePoly` in `ZPoly`: the coefficient type `Int` and its `Zero` and
  `DecidableEq` instances. -/
  zArgs : Array Expr
  /-- The arguments of `DensePoly` in `BPoly`: the coefficient type `ZPoly` and its `Zero` and
  `DecidableEq` instances. -/
  bArgs : Array Expr

/-- Read the dense polynomial arguments once per certificate. -/
def Quote.make : MetaM Quote := do
  let args (name : Name) : MetaM (Array Expr) := do
    let ty ← whnfR (mkConst name)
    unless ty.isAppOfArity ``DensePoly 3 do throwError "nra: unexpected {name}"
    return ty.getAppArgs
  return { zArgs := ← args ``ZPoly, bArgs := ← args ``BPoly }

namespace Quote

variable (Q : Quote)

/-- Quote an integer dense polynomial as `DensePoly.ofCoeffs` of its coefficient array. -/
def zpoly (p : ZPoly) : Expr :=
  mkAppN (mkConst ``DensePoly.ofCoeffs [0])
    (Q.zArgs.push (arrayExpr q(Int) (p.toArray.toList.map toExpr)))

/-- Quote a dense polynomial with `ZPoly` coefficients as `DensePoly.ofCoeffs` of its array of
quoted coefficients. -/
def bpoly (p : BPoly) : Expr :=
  mkAppN (mkConst ``DensePoly.ofCoeffs [0])
    (Q.bArgs.push (arrayExpr q(ZPoly) (p.toArray.toList.map Q.zpoly)))

/-- `n · 2^(-k)` as `Dyadic.ofIntWithPrec n k`, read off the representation without a detour
through `Rat` and `2^k`. -/
private def dyadic : Dyadic → Expr
  | .zero => mkApp2 (mkConst ``Dyadic.ofIntWithPrec) (toExpr (0 : Int)) (toExpr (0 : Int))
  | .ofOdd n k _ => mkApp2 (mkConst ``Dyadic.ofIntWithPrec) (toExpr n) (toExpr k)

private def endpoint : Endpoint Dyadic → Expr
  | .negInf => mkApp (mkConst ``Endpoint.negInf [0]) q(Dyadic)
  | .posInf => mkApp (mkConst ``Endpoint.posInf [0]) q(Dyadic)
  | .finite d => mkApp2 (mkConst ``Endpoint.finite [0]) q(Dyadic) (dyadic d)

private def step (s : RemainderStep Int) : Expr :=
  mkAppN (mkConst ``RemainderStep.mk [0])
    (Q.zArgs ++ #[toExpr s.leftScale, Q.zpoly s.quotient, toExpr s.rightScale])

/-- Quote a signed remainder chain over `ℤ`: its polynomials, degrees, initial and later division
steps and optional terminal pair. -/
def chain (c : SignedRemainderChain Int) : Expr :=
  let terminal := match c.terminal with
    | none => noneExpr q(Int × ZPoly)
    | some (a, p) => someExpr q(Int × ZPoly) (pairExpr q(Int) q(ZPoly) (toExpr a) (Q.zpoly p))
  let stepTy := mkAppN (mkConst ``RemainderStep [0]) Q.zArgs
  mkAppN (mkConst ``SignedRemainderChain.mk [0]) (Q.zArgs ++
    #[arrayExpr q(ZPoly) (c.chain.toList.map Q.zpoly), toExpr c.degrees, Q.step c.initial,
      arrayExpr stepTy (c.steps.toList.map Q.step), terminal])

private def tarski (c : IntTarskiCertificate) : Expr :=
  mkAppN (mkConst ``TarskiCertificate.mk [0, 0, 0]) #[q(Int), q(Dyadic), q(Unit), Q.zArgs[1]!,
    Q.zArgs[2]!, q(()), Q.zpoly c.head, Q.zpoly c.queryPoly, endpoint c.lower,
    endpoint c.upper, Q.chain c.squarefree, Q.chain c.remainders, toExpr c.lowerSigns,
    toExpr c.upperSigns, toExpr c.lowerVariations, toExpr c.upperVariations, toExpr c.value]

/-- Quote a literal sample: the defining polynomial `m` of its generator `θ`, the dyadic
endpoints of an interval in which `θ` is the only root of `m`, its coordinates `(aᵢ, dᵢ)`
standing for `aᵢ(θ) / dᵢ`, and the Tarski query certificate of that root count. -/
def sample (s : LiteralSample) : Expr :=
  let coord (c : ZPoly × Nat) := pairExpr q(ZPoly) q(Nat) (Q.zpoly c.1) (toExpr c.2)
  mkAppN (mkConst ``LiteralSample.mk) #[Q.zpoly s.m, dyadic s.lo, dyadic s.hi,
    listExpr q(ZPoly × Nat) (s.coords.map coord), Q.tarski s.count]

/-- Quote a sign witness: the positive scale `c`, quotient `q` and remainder `r` of
`c · F = m · q + r` for the defining polynomial `m` of the sample, the claimed sign of `F` at the
sample, and the Tarski query certificate that settles the sign of a nonconstant `r` when
bisection does not. -/
def witness (w : SignWitness) : Expr :=
  mkAppN (mkConst ``SignWitness.mk) #[toExpr w.scale, Q.zpoly w.quotient,
    Q.zpoly w.remainder, toExpr w.sign, Q.tarski w.cert]

/-- Quote a model certificate: a sample and the sign witnesses of the formula's atoms at it. -/
def model (c : ModelCert) : Expr :=
  mkApp2 (mkConst ``ModelCert.mk) (Q.sample c.sample)
    (listExpr q(SignWitness) (c.signs.map Q.witness))

private def rstep (s : Step) : Expr :=
  mkAppN (mkConst ``Step.mk) #[toExpr s.scale, Q.bpoly s.quotient, Q.bpoly s.next,
    toExpr s.nextScale, Q.bpoly s.carry, Q.witness s.nextLead]

/-- Quote a remainder chain over `BPoly`: its scale, head, carry, the sign witness of the head's
leading coefficient and its steps. -/
def rchain (c : Chain) : Expr :=
  mkAppN (mkConst ``Chain.mk) #[toExpr c.scale, Q.bpoly c.head, Q.bpoly c.carry,
    Q.witness c.headLead, listExpr q(Step) (c.steps.map Q.rstep)]

/-- Quote a root-count fact: its remainder chain and, for a nonzero specialization, the dyadic
bracket `lo < b < hi` around the sample coordinate `b`, the sign witnesses of `b - lo` and
`hi - b` and of the chain polynomials at `lo` and at `hi`, and the witness that `b` is a root when
the bracket contains one. A zero specialization reads none of these, which may be filler. -/
def fact (f : Fact) : Expr :=
  mkAppN (mkConst ``Fact.mk) #[Q.rchain f.chain, dyadic f.lo, dyadic f.hi,
    Q.witness f.loSide, Q.witness f.hiSide, listExpr q(SignWitness) (f.loSigns.map Q.witness),
    listExpr q(SignWitness) (f.hiSigns.map Q.witness), Q.witness f.atPoint]

/-- Quote a certificate point: its sample and its root-count facts, each keyed by a level and a
kernel term list. -/
def point (p : Cert.Point) : Expr :=
  let entry (e : Nat × KPoly × Fact) :=
    pairExpr q(Nat) q(KPoly × Fact) (toExpr e.1)
      (pairExpr q(KPoly) q(Fact) (toExpr e.2.1) (Q.fact e.2.2))
  mkApp2 (mkConst ``Cert.Point.mk) (Q.sample p.sample)
    (listExpr q(Nat × KPoly × Fact) (p.facts.map entry))

/-- Quote a certificate cell: the section at an indexed root of a member, or the sector between
two optional bounds. -/
def cell : Cert.Cell → Expr
  | .root k a => mkApp2 (mkConst ``Cert.Cell.root) (toExpr k) (toExpr a)
  | .sector lo hi => mkApp2 (mkConst ``Cert.Cell.sector) (toExpr lo) (toExpr hi)

/-- Quote a product identity `c · q = d · ∏ fᵢ ^ eᵢ` by its scalars and factors. -/
def prod (p : Cert.Prod) : Expr :=
  mkApp3 (mkConst ``Cert.Prod.mk) (toExpr p.c) (toExpr p.d) (toExpr p.factors)

/-- Quote a known atom sign: its sign witness at the sample and the product identity
`c · q = d · ∏ fᵢ ^ eᵢ` that writes the atom in factors from the ancestor families. -/
def known (k : Cert.Known) : Expr :=
  mkApp2 (mkConst ``Cert.Known.mk) (Q.witness k.sign) (prod k.factors)

/-- Quote an optional known atom sign; `none` is an atom whose sign is not recorded. -/
def optKnown : Option Cert.Known → Expr
  | none => noneExpr q(Cert.Known)
  | some k => someExpr q(Cert.Known) (Q.known k)

/-- A `Cert` chain boundary, as quoted by the CAD tactic. -/
def boundary (b : Cert.Boundary) : Expr :=
  mkApp2 (mkConst ``Cert.Boundary.mk) (toExpr b.aliases) (Q.point b.point)

private def ccell : Covering.Cell → Expr
  | .section i => mkApp (mkConst ``Covering.Cell.section) (toExpr i)
  | .sector lo hi => mkApp2 (mkConst ``Covering.Cell.sector) (toExpr lo) (toExpr hi)

/-- Quote a boundary of a covering: a member index, the index from `0` of a distinct real root of
that member, and the point at which that root lies. -/
def bound (b : Covering.Bound) : Expr :=
  mkApp3 (mkConst ``Covering.Bound.mk) (toExpr b.member) (toExpr b.index) (Q.point b.point)

/-- The projection operator. -/
def op : Covering.Operator → Expr
  | .collins => mkConst ``Covering.Operator.collins
  | .mcCallum => mkConst ``Covering.Operator.mcCallum

/-- Quote the optional evaluation point of a chain certificate. -/
private def kronPoint : Option Chain.Kron.Point → Expr
  | none => noneExpr q(Chain.Kron.Point)
  | some p =>
    someExpr q(Chain.Kron.Point) (mkApp2 (mkConst ``Chain.Kron.Point.mk) (toExpr p.W) (toExpr p.vars))

/-- Quote an optional subresultant-chain certificate with its inputs. -/
private def chainWitness : Option Chain.Witness → Expr
  | none => noneExpr q(Chain.Witness)
  | some w =>
    let c := w.cert
    someExpr q(Chain.Witness)
      (mkApp4 (mkConst ``Chain.Witness.mk) (toExpr w.f) (toExpr w.g)
        (mkAppN (mkConst ``Chain.Cert.mk) #[toExpr c.h₂, toExpr c.g₃,
          listExpr q(Chain.Step) (c.steps.map fun s =>
            mkApp2 (mkConst ``Chain.Step.mk) (toExpr s.h) (toExpr s.next))])
        (kronPoint w.point))

/-- Quote the chain certificates of a projection. -/
def resCerts (rc : Hex.CAD.Cert.ResCerts) : Expr :=
  mkApp2 (mkConst ``Hex.CAD.Cert.ResCerts.mk)
    (listExpr q(Option Chain.Witness) (rc.args.map chainWitness))
    (listExpr q(List (List (Option Chain.Witness))) (rc.prim.map fun m =>
      listExpr q(List (Option Chain.Witness)) (m.map fun ps =>
        listExpr q(Option Chain.Witness) (ps.map chainWitness))))

mutual
/-- Quote a child of a covering: its cell, its subfamily indices and its point, with the optional
atom signs of a conflict or the covering of the next coordinate of a split. -/
partial def node : Covering.Node → Expr
  | .conflict c m p a =>
    mkAppN (mkConst ``Covering.Node.conflict) #[ccell c, toExpr m, Q.point p,
      listExpr q(Option Cert.Known) (a.map Q.optKnown)]
  | .split c m p s =>
    mkAppN (mkConst ``Covering.Node.split) #[ccell c, toExpr m, Q.point p, cover s]

/-- Quote a covering: its family, the product identities its projection requires, its boundary
chain, its children, the assignment of the chain's sections and sectors to children, and the
subresultant-chain certificates of McCallum's projection, which Collins' projection ignores. -/
partial def cover : Covering.Cover → Expr
  | .mk fam req chain children assign certs =>
    mkAppN (mkConst ``Covering.Cover.mk) #[toExpr fam, listExpr q(Cert.Prod) (req.map prod),
      listExpr q(Covering.Bound) (chain.map Q.bound),
      listExpr q(Covering.Node) (children.map node), toExpr assign,
      listExpr q(Hex.CAD.Cert.ResCerts) (certs.map resCerts)]
end

end Quote

/-! ## Running the procedure -/

initialize registerTraceClass `nra.laplace

/-- Trace the estimated kernel Laplace work `work ()` of a certificate under `cls`, and report
it as information prefixed by `tac` when it exceeds `LaplaceWork.laplaceInfo`. -/
def reportLaplace (tac : String) (cls : Name) (work : Unit → LaplaceWork.Work) : MetaM Unit := do
  -- On a worker thread when there is one, so that its allocations do not count against the
  -- goal's heartbeats.
  let w ← IO.wait (Task.spawn fun _ => work ())
  if ← isTracingEnabledFor cls then
    addTrace cls m!"cost {w.cost}, nodes {w.nodes}, products {w.products}, determinants {w.dets}, \
      heaviest {w.size} ({w.site}, {w.maxNodes} nodes), saturated {w.saturated}"
  if let some msg := LaplaceWork.report? w then logInfo m!"{tac}: {msg}"

/-- A kernel-checked proof of `check = true` for a closed Boolean `check`.

The kernel checks it in a task of its own, as `addDecl` does under `Elab.async`, so the kernel's
work is not charged against the attempt's heartbeats. The attempt waits for the verdict, so a
kernel failure, such as running out of heartbeats, is an error of this attempt rather than a
message logged when the enclosing declaration is closed, after the attempt was accepted. The
theorem is never taken from the auxiliary-lemma cache, whose entry for an earlier theorem of the
same statement need not have a verdict yet. The task starts from this state and nothing else runs
until it ends, so its messages and traces replace this state's, and so does its environment when
the kernel accepts the theorem. -/
def kernelCheck (check : Expr) : MetaM Expr := do
  let type ← mkEq check (mkConst ``Bool.true)
  let proof ← mkEqRefl (mkConst ``Bool.true)
  let add ← Core.wrapAsync (cancelTk? := (← readThe Core.Context).cancelTk?) fun () => do
    let result : Except Exception Expr ← tryCatchRuntimeEx
      (.ok <$> withOptions (Elab.async.set · false)
        (mkAuxTheorem type proof (zetaDelta := true) (cache := false)).run')
      fun ex => pure (.error ex)
    return (result, ← get)
  let (result, st) ← match ← IO.wait (← EIO.asTask (add ()) (prio := .dedicated)) with
    | .ok outcome => pure outcome
    | .error ex => throw ex
  modifyThe Core.State fun s => { s with messages := st.messages, traceState := st.traceState }
  match result with
  | .ok e => setEnv st.env; return e
  | .error ex => throw ex

/-- A quantifier-free reification over `n` parameters. -/
structure ReifiedQF (n : Nat) where
  /-- The syntax of the formula. -/
  qf : Expr
  /-- `∀ ρ, QF.toProp qf ρ ↔ source ρ`. -/
  proof : Expr
  /-- The valuation of the parameter locals. -/
  valuation : Expr
  /-- `QF.toProp qf valuation ↔ (hyps → target)` over the parameter locals. -/
  localProof : Expr
  /-- The executable formula that `qf` denotes. -/
  value : QF n

/-- Reify a quantifier-free proposition over `params` with antecedents `hyps`. -/
def reifyQF (target : Expr) (params hyps : Array Expr) : MetaM (ReifiedQF params.size) := do
  let r ← Reify.reify! target params hyps
  let some qf := r.qf? | throwError "nra: the goal body is not quantifier-free"
  let (some proof, some localProof) := (r.qfProof?, r.localQfProof?)
    | throwError "nra: the goal body is not quantifier-free"
  -- The executable formula `qf` denotes; the kernel check of a proof about `qf` ties the two.
  let value : Option (QF params.size) :=
    if hn : r.parameters.size = params.size then (hn ▸ r.scopedValue).toQF? else none
  let some value := value | throwError "nra: the goal body is not quantifier-free"
  -- The search allocates `degIn k p + 1` dense coefficients in one step, which no heartbeat
  -- check interrupts.
  let limit ← Hex.RealFormula.Reify.denseLimit
  if let some e := denseDecline? limit Hex.Reflect.denseRemedy value then throwError "nra: {e}"
  if let some left ← Hex.RealFormula.Reify.heartbeatsLeft then
    if (denseDecline? left "" value).isSome then
      Core.throwMaxHeartbeat `nra `maxHeartbeats (← readThe Core.Context).maxHeartbeats
  return { qf, proof, valuation := r.valuation, localProof, value }

/-! ## Reporting a counterexample -/

/-- The value of `p` at `q`. -/
def evalAt (p : ZPoly) (q : Rat) : Rat :=
  p.toArray.foldr (fun (c : Int) (v : Rat) => v * q + c) 0

/-- The sign of `q`. -/
private def ratSign (q : Rat) : Int := if q < 0 then -1 else if q = 0 then 0 else 1

/-- A rational approximation of the generator of `s`. If the defining polynomial `s.m` vanishes
at the lower end of the isolating interval or has the same sign at both ends, this is the
midpoint of the interval. Otherwise it bisects up to `fuel` times, comparing the sign of `s.m`
at each midpoint with its sign at the lower end: it keeps the upper half when they agree and the
lower half when they differ. It returns the first midpoint at which `s.m` vanishes, or else the
midpoint of the final interval. -/
private def approxGenerator (s : LiteralSample) (fuel : Nat := 128) : Rat :=
  let lo := s.lo.toRat
  let hi := s.hi.toRat
  let sl := ratSign (evalAt s.m lo)
  if sl = 0 || sl = ratSign (evalAt s.m hi) then (lo + hi) / 2 else
    go fuel sl lo hi
where
  go : Nat → Int → Rat → Rat → Rat
    | 0, _, lo, hi => (lo + hi) / 2
    | k + 1, sl, lo, hi =>
      let mid := (lo + hi) / 2
      let sm := ratSign (evalAt s.m mid)
      if sm = 0 then mid else if sm = sl then go k sl mid hi else go k sl lo mid

/-- `q` to six decimal places. -/
private def decimal (q : Rat) : String :=
  let k := (q * 1000000 + 1 / 2).floor
  let sign := if k < 0 then "-" else ""
  let n := k.natAbs
  let frac := toString (n % 1000000)
  s!"{sign}{n / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}"

/-- Rational coordinates whose numerator and denominator have bit lengths summing to at most
this are printed exactly. The decimal conversion is quadratic in the length: on the shared host
a 32768-bit integer takes about 29 ms, a 49152-bit one about 59 ms, and a 262144-bit one about
1.5 s. -/
def printBits : Nat := 32768

/-- The relation of a rational coordinate to its value `q`: `= q`, or, when the bit lengths
`⌊log₂ |num|⌋ + 1` and `⌊log₂ den⌋ + 1` of `q` sum to more than `printBits`, `≈ ±2^e` with
`e = ⌊log₂ |num|⌋ - ⌊log₂ den⌋`, which is within a factor of two of `|q|`, marked as approximate. -/
def rational (q : Rat) : String :=
  let a := q.num.natAbs.log2
  let b := q.den.log2
  if a + b + 2 ≤ printBits then s!"= {q}"
  else
    s!"≈ {if q < 0 then "-" else ""}2^{(a : Int) - b} \
      (approximately; the exact value is too large to print)"

/-- Each coordinate of the sample `s` as a relation to its value: `rational` for a rational
coordinate, and `≈ x` for an irrational one, evaluated at a bisection approximation of the
generator and printed to six decimal places, or `is irrational` when its coefficients or the
generator are large. The approximation is for reading only: nothing checks it, and a generator far from `0`
can make its last digits wrong. -/
private def sampleValues (s : LiteralSample) : List String :=
  s.coords.map fun (a, d) =>
    if a.natDegree = 0 then rational ((a.coeff 0 : Rat) / d)
    else
      -- Enough bisections that the error in `θ`, magnified by the coordinate's coefficients and
      -- by its degree times the size of `θ`, stays below the last printed digit. Nothing
      -- interrupts the exact arithmetic, so a coordinate that would need many is not
      -- approximated.
      let bits := a.toArray.foldl (fun b c => b + c.natAbs.log2 + 1) 0
      let size := (max s.lo.toRat.floor.natAbs s.hi.toRat.ceil.natAbs).log2 + 1
      let fuel := 64 + 2 * bits + 2 * a.natDegree * size
      if fuel > 512 then "is irrational"
      else s!"≈ {decimal (evalAt a (approxGenerator s fuel) / d)}"

/-- The verdict of a model `cert` of the negated goal over `params`, naming the coordinates. -/
def counterexample (params : Array Expr) (cert : ModelCert) : MetaM MessageData := do
  if params.isEmpty then return m!"the search found a counterexample"
  -- Binders introduced from the goal are inaccessible: name them as the goal does, unless that
  -- name is shared, in which case the variable is printed as the context shows it.
  let names ← params.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes
  let values := ((params.zip names).toList.zip (sampleValues cert.sample)).map fun ((x, n), v) =>
    if (names.filter (· == n)).size == 1 then m!"{n} {v}" else m!"{x} {v}"
  return m!"the search found a counterexample: {MessageData.joinSep values ", "}"

/-- The real variables of the local context, in context order. -/
def localReals : MetaM (Array Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do
    -- A hypothesis is never real, and unifying its type with `ℝ` can unfold it at length, as
    -- for `a ^ 2025 < 1`.
    unless d.isImplementationDetail || d.isLet || (← isProp d.type) do
      if ← isDefEq d.type q(ℝ) then xs := xs.push d.toExpr
  return xs

/-- Rewrite a goal `¬∃ x : ℝ, P x` to `∀ x, ¬P x` with `not_exists`, and introduce the new
binders, as long as the goal is such a negation. Returns the introduced locals and the goal. -/
private partial def introNotExists (goal : MVarId) (acc : Array FVarId := #[]) :
    MetaM (Array FVarId × MVarId) := goal.withContext do
  let some e := (← whnfR (← instantiateMVars (← goal.getType))).not? | return (acc, goal)
  let some (ty, p) := (← whnfR e).app2? ``Exists | return (acc, goal)
  unless ← isDefEq ty q(ℝ) do return (acc, goal)
  let name := match p with | .lam x _ _ _ => x | _ => `x
  let pushed ← withLocalDeclD name ty fun x ↦ do mkForallFVars #[x] (mkNot (p.beta #[x]))
  let next ← mkFreshExprSyntheticOpaqueMVar pushed (← goal.getTag)
  goal.assign (← mkAppM ``Iff.mpr #[← mkAppOptM ``not_exists #[ty, p], next])
  let (fvars, next) ← next.mvarId!.intros
  introNotExists next (acc ++ fvars)

/-- Prove a universal goal, after introducing its binders, by refuting the negated body. The
real variables of the local context are the parameters. A negated real existential is read as
the universal of the negated body (`not_exists`). The antecedents are the introduced
hypotheses and the hypotheses of the local context that reify on their own over the
parameters. The search runs within `budget`. A counterexample refutes the goal only when no
hypothesis of the local context was dropped; otherwise the goal is reported undecided, naming
each dropped hypothesis. -/
private def proveForall (goal : MVarId) (budget : Budget := {}) : MetaM Unit := do
  let (fvars, goal) ← goal.intros
  let (pushed, goal) ← introNotExists goal
  let fvars := fvars ++ pushed
  goal.withContext do
    for x in fvars do
      let ty ← inferType (.fvar x)
      -- `isProp` first: unifying a hypothesis such as `a ^ 2025 < 1` with `ℝ` unfolds it.
      if ← isProp ty then continue
      unless ← isDefEq ty q(ℝ) do
        if (← x.getDecl).isLet then
          throwError "nra: the local definition {Expr.fvar x} is neither real nor a hypothesis"
        throwError "nra: only quantifiers over ℝ are supported (found {ty} for {Expr.fvar x})"
    let params ← localReals
    let (used, dropped) ← Reify.contextHyps params (skip := fvars)
    let mut hyps := used
    for x in fvars do
      let d ← x.getDecl
      if !d.isLet && (← isProp d.type) then hyps := hyps.push d.toExpr
    let target ← instantiateMVars (← goal.getType)
    let { qf, valuation := ρ, localProof := h, value := φ, .. } ← reifyQF target params hyps
    let n := params.size
    match ← (solveEIO (← Reify.tickEIO "nra") (QF.not φ) budget : EIO Exception _) with
    | .unsat op cert =>
      reportLaplace "nra" `nra.laplace fun _ => LaplaceWork.refutation op n cert
      if op == .collins then
        trace[nra.laplace] "Collins: {LaplaceWork.collinsTrigger 0 cert}"
      let Q ← Quote.make
      let body ← mkAppM ``QF.kernelBody #[← mkAppM ``QF.not #[qf]]
      -- Shared before use: quoting duplicates the subcertificates the certificate shares.
      let check := mkApp4 (mkConst ``Covering.checkRefutationWith) (Quote.op op) (toExpr n) body
        (ShareCommon.shareCommon' (Q.cover cert))
      let checked ← kernelCheck check
      let all ← mkAppM ``HexCoveringsTheory.Covering.checkRefutationWith_sound_not #[checked]
      let proof := mkAppN (← mkAppM ``Iff.mp #[h, mkApp all ρ]) hyps
      unless ← isDefEq (← inferType proof) target do
        throwError "nra: internal error: the proof does not match the goal"
      goal.assign proof
    | .sat cert =>
      let found ← counterexample params cert
      if let some msg ← Reify.undecided? "nra" found dropped then throwError msg
      throwError "nra: the goal is false; {found}"
    | .unknown reason => throwError "nra: failed: {reason}"

/-- Rebuild the existential `t` over its last `n - i` real binders with witnesses
`ρ i, …, ρ (n - 1)` and a proof `src` of the body. -/
private partial def introWitnesses (n : Nat) (ρ src t : Expr) (i : Nat) : MetaM Expr := do
  if i = n then
    unless ← isDefEq (← inferType src) t do
      throwError "nra: internal error: the witness does not match the goal"
    return src
  let some (ty, p) := (← whnfR t).app2? ``Exists | throwError "nra: internal error"
  let w := mkApp ρ (← Reify.quoteFin n i)
  let inner ← introWitnesses n ρ src (p.beta #[w]) (i + 1)
  return mkApp4 (mkConst ``Exists.intro [1]) ty p w inner

/-- Prove the existential `goal`, whose real binders are `xs` and whose body is `body`, from a
model of the body found within `budget`. No hypothesis is used, so the absence of a model
refutes the goal only when the local context has no hypothesis. -/
private def proveModel (goal : MVarId) (body : Expr) (xs : Array Expr) (budget : Budget := {}) :
    MetaM Unit := do
  if xs.isEmpty then throwError "nra: the goal has no existential quantifier over ℝ"
  let { qf, proof := h, value := φ, .. } ← reifyQF body xs #[]
  let n := xs.size
  match ← (solveEIO (← Reify.tickEIO "nra") φ budget : EIO Exception _) with
  | .sat cert =>
    let certE := ShareCommon.shareCommon' ((← Quote.make).model cert)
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
  | .unsat _ _ =>
    let dropped ← Reify.dropAll m!"an existential goal is decided without hypotheses"
    if let some msg ← Reify.undecided? "nra" m!"the formula has no real solution" dropped then
      throwError msg
    throwError "nra: the goal is false; the formula has no real solution"
  | .unknown reason => throwError "nra: failed: {reason}"

/-- Open the real existential binders of `t` as local constants, then prove the goal from a
model of the body found within `budget`. -/
private partial def proveExists (goal : MVarId) (t : Expr) (xs : Array Expr := #[])
    (budget : Budget := {}) : MetaM Unit := do
  match (← whnfR t).app2? ``Exists with
  | some (ty, p) =>
    if ← isDefEq ty q(ℝ) then
      -- The predicate need not be a syntactic `fun`: `∃ x, 0 < x` may arrive as
      -- `Exists (LT.lt 0)`, whose body is the application to the new local.
      let name := match p with | .lam x _ _ _ => x | _ => `x
      withLocalDeclD name ty fun v ↦ proveExists goal (p.beta #[v]) (xs.push v) budget
    else throwError "nra: only quantifiers over ℝ are supported (found {ty})"
  | none => proveModel goal t xs budget

/-- Close `goal`, a quantifier-free polynomial goal over `ℝ` under universal or existential real
binders, by a kernel-checked coverings certificate found within `budget`. This is the entry point
of the `nra` tactic, for front ends that pass their own budget. The budget's `projectionSize` is
replaced by `Hex.RealFormula.Reify.denseLimit`, the dense coefficient limit derived from the
`maxHeartbeats` option, and its `projectionRemedy` by `Hex.Reflect.denseRemedy`. An existential
goal may not mention real variables of the local context. In a universal goal they are
parameters, and the local hypotheses that reify over them are antecedents. On failure the
metavariable context is restored, so `goal` is unassigned and a caller may retry it. -/
def nra (goal : MVarId) (budget : Budget := {}) : MetaM Unit :=
  commitIfNoEx <| goal.withContext do
    -- Projection can raise degrees far above the input's; the input's limit bounds every
    -- projection polynomial before it is factored.
    let budget := { budget with
      projectionSize := ← Hex.RealFormula.Reify.denseLimit
      projectionRemedy := Hex.Reflect.denseRemedy }
    let target ← whnfR (← instantiateMVars (← goal.getType))
    if target.isAppOfArity ``Exists 2 then
      -- `collectFVars` caches visited subterms; `containsFVar` would walk a
      -- shared target as a tree once per local.
      let mentioned := (collectFVars {} target).fvarSet
      if (← localReals).any fun x => mentioned.contains x.fvarId! then
        throwError "nra: an existential goal may not mention real variables of the local context"
      proveExists goal target (budget := budget)
    else proveForall goal budget

/-- Prove a quantifier-free polynomial goal over `ℝ` under universal or existential real binders
by a kernel-checked coverings certificate. An existential goal may not mention real variables of
the local context. In a universal goal they are parameters, and the local hypotheses that reify
over them are antecedents. -/
syntax (name := nraTac) "nra" : tactic

/-- The elaborator of `nra`: closes the main goal with `Hex.Coverings.Tactic.nra` under the
default budget. -/
@[tactic nraTac] def evalNra : Tactic := fun _ ↦ do
  nra (← getMainGoal)
  replaceMainGoal []

end Hex.Coverings.Tactic
