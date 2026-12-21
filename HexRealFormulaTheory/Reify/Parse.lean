/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexRealFormulaTheory.Reify.Arithmetic
public import Mathlib.Order.Interval.Set.Defs

public meta section

/-! Scope-aware proposition collection. All atom numerators share one ring batch. -/

namespace Hex.RealFormula.Reify

open Lean Meta Qq

/-- The binary connectives of the frontend tree. -/
inductive BooleanOp where
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  /-- Implication, from a non-dependent `→` between propositions. -/
  | imp
  /-- Biconditional. -/
  | iff
  deriving BEq

/-- Open frontend syntax. Binder expressions remain live until the collector's
continuation has finished reflection and closed every proof binder. -/
inductive Tree where
  /-- The comparison `source`, `a ⋈ b` for real expressions `a` and `b`, in the binder
  scope `scope` (the parameters, then the enclosing binders, outermost first): its
  comparison `cmp`, the denominator-cleared `view` of `a - b`, and the index `id` of
  the view's numerator among the ring batch inputs. -/
  | atom (source : Expr) (scope : Array Expr) (cmp : Cmp) (view : Cleared) (id : Nat)
  /-- `True` or `False` in the binder scope `scope`. -/
  | truth (value : Bool) (scope : Array Expr)
  /-- Negation. -/
  | not (p : Tree)
  /-- A binary connective. -/
  | binary (op : BooleanOp) (p q : Tree)
  /-- The real quantifier `q` over the local constant `binder`, the source binder with
  index `id`, with `body` in the scope extended by `binder`. -/
  | quant (q : Quantifier) (binder : Expr) (id : Nat) (body : Tree)

/-- The size checked by the formula-node guard. A biconditional of binder-free
operands is one node, as in the evaluated `QF` and the prenex matrix; one with a
quantified operand counts as its expansion, both copies of each side, which
`Tree.prefix` and `Scoped.toPrenex` build. -/
def Tree.nodeCount (t : Tree) : Nat := (go t).1
where
  /-- The node count of a tree paired with whether it has a binder, in one walk, so
  that a biconditional reads whether its operands have binders without walking them. -/
  go : Tree → Nat × Bool
  | .atom .. | .truth .. => (1, false)
  | .not p => let (n, b) := go p; (1 + n, b)
  | .quant _ _ _ p => (1 + (go p).1, true)
  | .binary op p q =>
    let (m, a) := go p
    let (n, b) := go q
    match op with
    | .iff => (if a || b then 5 + 2 * m + 2 * n else 1 + m + n, a || b)
    | .imp => (2 + m + n, a || b)
    | _ => (1 + m + n, a || b)

/-- The binder skeleton of a `Tree`: its quantifiers and the Boolean nodes
above them, with every binder-free subtree collapsed to `none`. -/
inductive Binders where
  /-- A subtree without binders. -/
  | none
  /-- A negation above a binder. -/
  | not (p : Binders)
  /-- The quantifier `q` of the source binder with index `id`. -/
  | quant (q : Quantifier) (id : Nat) (p : Binders)
  /-- An implication above a binder, whose antecedent has the opposite polarity. -/
  | imp (p q : Binders)
  /-- A biconditional above a binder, whose operands occur under both polarities. -/
  | iff (p q : Binders)
  /-- A conjunction above a binder, whose operands keep the polarity. -/
  | and (p q : Binders)
  /-- A disjunction above a binder, whose operands keep the polarity. -/
  | or (p q : Binders)

/-- The binder skeleton, in one walk of the tree. -/
def Tree.binders : Tree → Binders
  | .atom .. | .truth .. => .none
  | .not p => match p.binders with
    | .none => .none
    | b => .not b
  | .quant q _ id p => .quant q id p.binders
  | .binary op p q => match p.binders, q.binders, op with
    | .none, .none, _ => .none
    | a, b, .imp => .imp a b
    | a, b, .iff => .iff a b
    | a, b, .and => .and a b
    | a, b, .or => .or a b

/-- Source binder identifiers in normalized prefix order; repetitions are
distinct output binders created by biconditional expansion. A biconditional
visits each operand under both polarities, so the walk runs over the binder
skeleton, where every visited node other than a `none` leaf lies above an
emitted binder. -/
def Tree.prefix (neg : Bool) (t : Tree) : Array (Nat × Quantifier) :=
  go neg t.binders #[]
where
  /-- Push the prefix of `b` under polarity `neg` onto `acc`. -/
  go (neg : Bool) : Binders → Array (Nat × Quantifier) → Array (Nat × Quantifier)
  | .none, acc => acc
  | .not p, acc => go (!neg) p acc
  | .quant q id p, acc => go neg p (acc.push (id, if neg then q.dual else q))
  | .imp p q, acc => go neg q (go (!neg) p acc)
  | .iff p q, acc => go neg p (go (!neg) q (go neg q (go (!neg) p acc)))
  | .and p q, acc | .or p q, acc => go neg q (go neg p acc)

/-- Run `k` on fresh real local constants named `names`. A decline whose source mentions one
of them names it by its name instead, since it is reported outside the binders. -/
private def withReals (names : Array Name) (k : Array Expr → ReifyM α) : ReifyM α := do
  let state ← get
  let decls := names.map fun name => (name, fun _ => pure (mkConst ``Real))
  have : Inhabited (Except Error (α × State)) := ⟨.error (.internal "no real local constant")⟩
  let outcome ← liftM <| withLocalDeclsD decls fun xs => do
    match ← ((k xs).run state).run with
    | .error (.unsupported source reason) =>
        pure (Except.error (Error.unsupported (source.replaceFVars xs (names.map mkConst)) reason))
    | outcome => pure outcome
  match outcome with
  | .error e => abort e
  | .ok (a, state) => set state; return a

/-- The valuation of the empty scope. -/
def emptyValuation : Expr := q((Fin.elim0 : Fin 0 → ℝ))

/-- The valuation `append ρ x` of a scope of `width + 1` coordinates, from the valuation `ρ` of
its first `width`. The width is a literal, so no width is a nested `+ 1` term. -/
def appendAt (width : Nat) (ρ x : Expr) : Expr :=
  mkApp3 (mkConst ``append) (mkNatLit width) ρ x

/-- The valuation used while closing binders follows the public append convention. -/
def valuation (scope : Array Expr) : MetaM Expr := do
  let mut ρ := emptyValuation
  for h : i in [:scope.size] do ρ := appendAt i ρ scope[i]
  return ρ

/-- The valuation of `scope`, built once per scope by extending the valuation of its longest
prefix already built, so the valuations of a chain of scopes share their common prefix and each
scope adds one `append`. A scope opened by `collect` has a local definition for its valuation,
registered when the scope is opened, and that local is returned. Otherwise the result is
definitionally `valuation scope`, and syntactically so when no prefix has a local. Like every
cache keyed by `scopeKey`, this relies on scopes extending by pushing fresh binders, so that a
prefix's size and last coordinate determine it. The cache is taken out of the state while it is
extended, so that it is updated in place. -/
def scopeValuation (scope : Array Expr) : ReifyM Expr := do
  let key (k : Nat) : ScopeKey := (k, if k = 0 then none else scope[k - 1]?.map (·.fvarId!))
  if let some ρ := (← get).valuations[key scope.size]? then return ρ
  let mut valuations ← modifyGet fun s => (s.valuations, { s with valuations := {} })
  let mut k := scope.size
  let mut ρ := emptyValuation
  repeat
    if k = 0 then break
    k := k - 1
    if let some base := valuations[key k]? then ρ := base; break
  for h : i in [k:scope.size] do
    ρ := appendAt i ρ scope[i]
    valuations := valuations.insert (key (i + 1)) ρ
  modify fun s => { s with valuations }
  return ρ

/-- The type `Fin width → ℝ` of a valuation of `width` coordinates. -/
def valuationType (width : Nat) : Expr :=
  mkForall `i .default (mkApp (mkConst ``Fin) (mkNatLit width)) (mkConst ``Real)

/-- Run `k` with one local definition for the valuation of the scope that a run of binders
`xs` opens: `append` of `base`, the valuation of the `width` coordinates before the run, at each
binder in turn. It is registered as that scope's valuation, so the scope's proofs mention its
valuation as one local. `closeRun` binds the local of the scope below the last binder of the run
it closes, which may span several runs that `collect` opened. -/
def withValuation (width : Nat) (base : Expr) (xs : Array Expr) (k : ReifyM α) : ReifyM α := do
  if xs.isEmpty then return ← k
  let mut chain := base
  for h : i in [:xs.size] do chain := appendAt (width + i) chain xs[i]
  let id ← mkFreshFVarId
  let lctx := (← getLCtx).mkLetDecl id `ρ (valuationType (width + xs.size)) chain
  modify fun s => { s with
    valuations := s.valuations.insert (width + xs.size, xs.back?.map (·.fvarId!)) (.fvar id) }
  let state ← get
  have : Inhabited (Except Error (α × State)) := ⟨.error (.internal "no valuation local")⟩
  let outcome ← liftM <| withLCtx lctx (← getLocalInstances) do (k.run state).run
  match outcome with
  | .error e => abort e
  | .ok (a, state) => set state; return a

/-- The real quantifiers directly below the binder of a real quantifier, whose body is `body`:
the run continues through `∀ x : ℝ` and `∃ x : ℝ` with closed real domains, and ends at the
first other node. Returns the run's kinds and names, outermost first, and the body below it,
with one loose bound variable per binder of the whole run. -/
private def realRun (body : Expr) : MetaM (Array (Quantifier × Name) × Expr) := do
  let mut run := #[]
  let mut b := body
  repeat
    let e := b.consumeMData
    match e.getAppFnArgs with
    | (``Exists, #[ty, predicate]) =>
      if ty.hasLooseBVars then break
      unless ← isDefEq ty (mkConst ``Real) do break
      let .lam name _ inner _ := predicate.consumeMData | break
      run := run.push (.existsReal, name)
      b := inner
    | _ =>
      let .forallE name domain inner _ := e | break
      if domain.hasLooseBVars then break
      if ← isProp domain then break
      unless ← isDefEq domain (mkConst ``Real) do break
      run := run.push (.forallReal, name)
      b := inner
  return (run, b)

/-- The comparison `c`, carrier and operands `a`, `b` of `e` when its head is one of
`=`, `≠`, `<`, `≤`, `>`, `≥`, matched syntactically, so that `e` is `c.rel a b` up to
its carrier and order instance. -/
private def comparison? (e : Expr) : Option (Cmp × Expr × Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Eq, #[ty, a, b]) => some (.eq, ty, a, b)
  | (``Ne, #[ty, a, b]) => some (.ne, ty, a, b)
  | (``LT.lt, #[ty, _, a, b]) => some (.lt, ty, a, b)
  | (``LE.le, #[ty, _, a, b]) => some (.le, ty, a, b)
  | (``GT.gt, #[ty, _, a, b]) => some (.gt, ty, a, b)
  | (``GE.ge, #[ty, _, a, b]) => some (.ge, ty, a, b)
  | _ => none

/-- The comparisons that `mem`, a membership of `x` in an interval, unfolds to,
built directly with the interval's order instance. Unfolding membership by
`whnf` would also unfold a lone comparison past its `LT.lt` or `LE.le` head.
The interval constant and arity are matched before any type is inspected. The
result is used only when it is definitionally equal to `mem`, checked at a new
metavariable depth so that no existing metavariable is assigned; a nonstandard
membership instance is declined rather than rewritten. -/
def intervalBounds? (mem set x : Expr) : MetaM (Option Expr) := do
  let some name := set.getAppFn.constName? | return none
  let args := set.getAppArgs
  let arity : Option Nat := match name with
    | ``Set.Ioi | ``Set.Ici | ``Set.Iio | ``Set.Iic => some 3
    | ``Set.Ioo | ``Set.Icc | ``Set.Ico | ``Set.Ioc => some 4
    | _ => none
  unless arity == some args.size do return none
  let α := args[0]!
  let inst := args[1]!
  let u ← getDecLevel α
  let lt (a b : Expr) := mkApp4 (mkConst ``LT.lt [u]) α (mkApp2 (mkConst ``Preorder.toLT [u]) α inst) a b
  let le (a b : Expr) := mkApp4 (mkConst ``LE.le [u]) α (mkApp2 (mkConst ``Preorder.toLE [u]) α inst) a b
  let both (p q : Expr) := mkApp2 (mkConst ``And) p q
  let p := match name with
    | ``Set.Ioi => lt args[2]! x
    | ``Set.Ici => le args[2]! x
    | ``Set.Iio => lt x args[2]!
    | ``Set.Iic => le x args[2]!
    | ``Set.Ioo => both (lt args[2]! x) (lt x args[3]!)
    | ``Set.Icc => both (le args[2]! x) (le x args[3]!)
    | ``Set.Ico => both (le args[2]! x) (lt x args[3]!)
    | _ => both (lt args[2]! x) (le x args[3]!)
  unless ← withNewMCtxDepth (isDefEq mem p) do return none
  return some p

/-- Continuation-based collection keeps sibling binders distinct and in scope
through the single batch call. No local constant is reused across invocations. Each node is
counted (`visitNodes`) before its operands are read. -/
partial def collect (source : Expr) (scope : Array Expr) (k : Tree → ReifyM α) : ReifyM α := do
  checkpoint "real formula nodes"
  let accept (tree : Tree) : ReifyM α := k tree
  -- A run of real quantifiers is opened with one instantiation of the body below it, so the
  -- body is not rebuilt once per binder.
  let openRun (first : Quantifier × Name) (body : Expr) : ReifyM α := do
    let (rest, inner) ← liftM (realRun body)
    let run := #[first] ++ rest
    visitNodes run.size
    withReals (run.map (·.2)) fun xs => do
      let mut ids := #[]
      for h : i in [:xs.size] do
        checkpoint "real formula nodes"
        ids := ids.push (← get).binders.size
        modify fun s => { s with binders := s.binders.push xs[i] }
        place xs[i] (scope.size + i)
      withValuation scope.size (← scopeValuation scope) xs do
      collect (inner.instantiateRev xs) (scope ++ xs) fun p => do
        let mut t := p
        for ((kind, _), x, id) in (run.zip (xs.zip ids)).reverse do
          t := .quant kind x id t
        accept t
  let e := source.consumeMData
  if let some (cmp, ty, a, b) := comparison? e then
    visitNodes 1
    unless ← isDefEq ty (mkConst ``Real) do
      abort (.unsupported source "comparisons must have real operands")
    let view ← clearedCached scope (realSub a b)
    checkpoint "real formula atoms"
    let id ← match (← get).inputIds[view.numerator]? with
      | some id => pure id
      | none =>
        let id := (← get).inputs.size
        modify fun s => { s with
          inputs := s.inputs.push view.numerator
          inputIds := s.inputIds.insert view.numerator id }
        pure id
    return ← accept (.atom source scope cmp view id)
  match e.getAppFnArgs with
  | (``True, #[]) => visitNodes 1; accept (.truth true scope)
  | (``False, #[]) => visitNodes 1; accept (.truth false scope)
  | (``Not, #[p]) => visitNodes 1; collect p scope fun p => accept (.not p)
  | (``And, #[p, q]) =>
    visitNodes 1
    collect p scope fun p => collect q scope fun q => accept (.binary .and p q)
  | (``Or, #[p, q]) =>
    visitNodes 1
    collect p scope fun p => collect q scope fun q => accept (.binary .or p q)
  | (``Iff, #[p, q]) =>
    visitNodes 1
    collect p scope fun p => collect q scope fun q => accept (.binary .iff p q)
  | (``Membership.mem, #[_, _, _, set, x]) =>
    match ← intervalBounds? e set x with
    | some p => collect p scope k
    | none => abort (.unsupported source "only polynomial interval bounds are supported")
  | (``Exists, #[ty, predicate]) =>
    unless ← isDefEq ty (mkConst ``Real) do
      abort (.unsupported source "quantifier domain must be Real")
    let .lam name _ body _ := predicate.consumeMData
      | abort (.unsupported source "higher-order predicates are unsupported")
    openRun (.existsReal, name) body
  | _ =>
    match e with
    | .forallE name domain body _ =>
      if ← isProp domain then
        if body.hasLooseBVar 0 then
          abort (.unsupported source "dependent implication is unsupported")
        visitNodes 1
        collect domain scope fun p => collect (body.instantiate1 (mkConst ``True.intro)) scope
          fun q => accept (.binary .imp p q)
      else
        unless ← isDefEq domain (mkConst ``Real) do
          abort (.unsupported source "quantifier domain must be Real; dependent types are unsupported")
        openRun (.forallReal, name) body
    | .letE _ _ value body _ => collect (body.instantiate1 value) scope k
    | _ => abort (.unsupported source "unsupported real proposition")

end Hex.RealFormula.Reify
