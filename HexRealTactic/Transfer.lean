/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic.Rational
public import Mathlib.Basic.Real.Basic
public meta import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic

/-!
# Linear goals over `ℚ`, proved over `ℝ`

`transfer?` reads a goal over `ℚ` as a linear `Formula`, and replaces it by the same sentence
over `ℝ`. `Formula.transfer` proves that the two are equivalent, so the methods over `ℝ` decide
the goal. Rational constants are read exactly: a closed subterm built from numerals by `+`, `-`,
`*`, `/`, `⁻¹` and `^` is its rational value, with `q / 0 = 0` and `0⁻¹ = 0` as in `ℚ` and
`ℝ`. A comparison over `ℚ` is linear when each product has a factor whose form is constant, each
divisor and inverted term mentions no variable, and each power of a term with a variable has
exponent `0` or `1`.

Every rational variable of the local context is reverted into the goal, with the hypotheses that
mention it, so the sentence is closed and no hypothesis about a rational is dropped. Anything
else over `ℚ` declines:
a nonlinear term, a quantifier over another type in the reverted goal, or a comparison over
another type.
-/

public meta section

namespace Hex.RealTactic.Rational

open Lean Meta Elab Tactic

/-- The decline for a goal over `ℚ` outside the linear fragment, naming the term. -/
def decline (e : Expr) : MetaM α :=
  throwError m!"rcf: over ℚ only linear sentences are supported (found {e})"

/-- A bound variable, over `ℚ` and over `ℝ`. -/
structure Var where
  q : Expr
  r : Expr
  deriving Inhabited

/-- A linear form read from a term: the coefficient of each variable, by binder level, and the
constant. -/
structure Form where
  c : Array ℚ
  d : ℚ

namespace Form

def const (n : Nat) (d : ℚ) : Form := ⟨Array.replicate n 0, d⟩
def var (n i : Nat) : Form := ⟨(Array.replicate n 0).set! i 1, 0⟩
def add (f g : Form) : Form := ⟨f.c.zipWith (· + ·) g.c, f.d + g.d⟩
def smul (q : ℚ) (f : Form) : Form := ⟨f.c.map (q * ·), q * f.d⟩
def sub (f g : Form) : Form := f.add (g.smul (-1))
def isConst (f : Form) : Bool := f.c.all (· == 0)

end Form

/-- A natural number literal. -/
def natLit? (e : Expr) : Option Nat :=
  let raw (e : Expr) : Option Nat := match e.consumeMData with
    | .lit (.natVal n) => some n
    | _ => none
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then raw (e.getArg! 1) else raw e

/-- The rational `q` as a term of type `ℚ`. -/
def ratExpr (q : ℚ) : MetaM Expr := do
  let ty := mkConst ``Rat
  let n ← mkNumeral ty q.num.natAbs
  let v ← if q.den == 1 then pure n else mkAppM ``HDiv.hDiv #[n, ← mkNumeral ty q.den]
  if q.num < 0 then mkAppM ``Neg.neg #[v] else pure v

/-- Read a term of type `ℚ` as a linear form in `vars`, with the same term over `ℝ`. -/
partial def term (vars : Array Var) (e : Expr) : MetaM (Form × Expr) := do
  let e := e.consumeMData
  let n := vars.size
  let real := mkConst ``Real
  if let some i := vars.findIdx? (·.q == e) then return (.var n i, vars[i]!.r)
  let args := e.getAppArgs
  let hasVar (t : Expr) : Bool := t.hasAnyFVar fun x => vars.any (·.q.fvarId! == x)
  let argVar (i : Nat) : Bool := (args[i]?.map hasVar).getD false
  let binary (f : Form → Form → MetaM Form) (op : Name) : MetaM (Form × Expr) := do
    let (a, ra) ← term vars args[4]!
    let (b, rb) ← term vars args[5]!
    return (← f a b, ← mkAppM op #[ra, rb])
  match e.getAppFn.constName?, args.size with
  | some ``HAdd.hAdd, 6 => binary (fun a b => pure (a.add b)) ``HAdd.hAdd
  | some ``HSub.hSub, 6 => binary (fun a b => pure (a.sub b)) ``HSub.hSub
  | some ``HMul.hMul, 6 => binary (op := ``HMul.hMul) fun a b =>
      if a.isConst then pure (b.smul a.d) else if b.isConst then pure (a.smul b.d) else decline e
  | some ``HDiv.hDiv, 6 =>
    let div (a b : Form) : MetaM Form := pure (a.smul b.d⁻¹)
    if argVar 5 then decline e else binary div ``HDiv.hDiv
  | some ``Neg.neg, 3 =>
    let (a, ra) ← term vars args[2]!
    return (a.smul (-1), ← mkAppM ``Neg.neg #[ra])
  | some ``Inv.inv, 3 =>
    let (a, ra) ← term vars args[2]!
    if argVar 2 then decline e
    return (.const n a.d⁻¹, ← mkAppM ``Inv.inv #[ra])
  | some ``HPow.hPow, 6 =>
    let some k := natLit? args[5]! | decline e
    unless args[1]!.isConstOf ``Nat do decline e
    let (a, ra) ← term vars args[4]!
    let f ← if a.isConst then pure (.const n (a.d ^ k)) else
      match k with
      | 0 => pure (.const n 1)
      | 1 => pure a
      | _ => decline e
    return (f, ← mkAppM ``HPow.hPow #[ra, args[5]!])
  | some ``OfNat.ofNat, 3 =>
    let some k := natLit? args[1]! | decline e
    return (.const n k, ← mkNumeral real k)
  | some ``OfScientific.ofScientific, 5 =>
    let (some m, some x) := (natLit? args[2]!, natLit? args[4]!) | decline e
    let v : ℚ := if args[3]!.isConstOf ``Bool.true then (m : ℚ) / 10 ^ x else (m : ℚ) * 10 ^ x
    return (.const n v,
      ← mkAppOptM ``OfScientific.ofScientific #[real, none, args[2]!, args[3]!, args[4]!])
  | some ``Zero.zero, 2 => return (.const n 0, ← mkNumeral real 0)
  | some ``One.one, 2 => return (.const n 1, ← mkNumeral real 1)
  | _, _ => decline e

/-- The form as a `Lin` over de Bruijn indices, innermost variable first. -/
def linExpr (f : Form) : MetaM Expr := do
  let n := f.c.size
  let mut cs := (List.range n).map fun i => f.c[n - 1 - i]!
  while cs.getLast? == some 0 do cs := cs.dropLast
  let ty := mkConst ``Rat
  return mkApp2 (mkConst ``Lin.mk) (← mkListLit ty (← cs.mapM ratExpr)) (← ratExpr f.d)

/-- Prove `a - b = l.eval ρ` for an atom whose form was read from `a` and `b`. -/
def proveForm (ty : Expr) : TacticM Expr := do
  let m ← mkFreshExprMVar ty
  let tac ← `(tactic| (simp only [Hex.RealTactic.Rational.Lin.eval,
    Hex.RealTactic.Rational.evalC, List.headD_cons, List.tail_cons, List.headD_nil,
    List.tail_nil, Rat.cast_id] <;> (try push_cast) <;> ring))
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do throwError "rcf: could not read a linear form over ℚ: {ty}"
  instantiateMVars m

/-- The proposition read over both fields: the formula, the proposition over `ℝ`, and the
proofs that each proposition is the formula's meaning. -/
structure Read where
  φ : Expr
  real : Expr
  q : Expr
  r : Expr

/-- Prove the comparison `thm` on both sides, `a` and `b` over `ℚ`, `ra` and `rb` over
`ℝ`, with the form `f` of `a - b`. -/
def atom (ctor : Expr) (thm : Name) (rel : Name) (f : Form) (a b ra rb ρq ρr : Expr)
    (swap : Bool) : TacticM Read := do
  let l ← linExpr f
  let φ := ctor.beta #[mkApp2 (mkConst ``Formula.atom) (mkConst rel) l]
  let side (x y ρ : Expr) : TacticM Expr := do
    let (x, y) := if swap then (y, x) else (x, y)
    let ty ← mkEq (← mkAppM ``HSub.hSub #[x, y]) (← mkAppM ``Lin.eval #[l, ρ])
    mkAppM thm #[← proveForm ty]
  let real ← mkAppM (match thm with
    | ``Formula.lt_iff => ``LT.lt | ``Formula.le_iff => ``LE.le
    | ``Formula.gt_iff => ``GT.gt | ``Formula.ge_iff => ``GE.ge
    | ``Formula.eq_iff => ``Eq | _ => ``Ne) #[ra, rb]
  return ⟨φ, real, ← side a b ρq, ← side ra rb ρr⟩

/-- Read a proposition over `ℚ` in the environments `ρq` and `ρr` of `vars`. -/
partial def prop (vars : Array Var) (ρq ρr e : Expr) : TacticM Read := do
  let e := e.consumeMData
  let rat := mkConst ``Rat
  let real := mkConst ``Real
  let binder (n : Name) (body : Expr → Expr) (ctor thm : Name) (mk : Expr → Expr → MetaM Expr) :
      TacticM Read :=
    withLocalDeclD n real fun xr => withLocalDeclD n rat fun xq => do
      let r ← prop (vars.push ⟨xq, xr⟩) (← mkAppM ``List.cons #[xq, ρq])
        (← mkAppM ``List.cons #[xr, ρr]) (body xq)
      return ⟨mkApp (mkConst ctor) r.φ, ← mk xr r.real,
        ← mkAppM thm #[← mkLambdaFVars #[xq] r.q], ← mkAppM thm #[← mkLambdaFVars #[xr] r.r]⟩
  let two (p q : Expr) (ctor thm : Name) (mk : Expr → Expr → MetaM Expr) : TacticM Read := do
    let a ← prop vars ρq ρr p
    let b ← prop vars ρq ρr q
    return ⟨mkApp2 (mkConst ctor) a.φ b.φ, ← mk a.real b.real,
      ← mkAppM thm #[a.q, b.q], ← mkAppM thm #[a.r, b.r]⟩
  let cmp (thm rel : Name) (a b : Expr) (swap := false) (neg := false) : TacticM Read := do
    let (fa, ra) ← term vars a
    let (fb, rb) ← term vars b
    let f := if swap then fb.sub fa else fa.sub fb
    let ctor := if neg then mkConst ``Formula.not else .lam `p (mkConst ``Formula) (.bvar 0) .default
    atom ctor thm rel f a b ra rb ρq ρr swap
  match e with
  | .forallE n ty body _ =>
    if body.hasLooseBVars then
      unless ty.consumeMData.isConstOf ``Rat do decline e
      binder n (body.instantiate1 ·) ``Formula.all ``Formula.all_iff fun x b =>
        mkForallFVars #[x] b
    else
      unless ← isProp ty do decline e
      two ty body ``Formula.imp ``Formula.imp_iff fun p q => pure (mkForall `_ .default p q)
  | _ =>
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``Exists, 2 =>
    unless args[0]!.consumeMData.isConstOf ``Rat do decline e
    let pred := args[1]!
    let n := if let .lam n .. := pred then n else `x
    binder n (fun x => (mkApp pred x).headBeta) ``Formula.ex ``Formula.ex_iff fun x b => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] b]
  | some ``And, 2 => two args[0]! args[1]! ``Formula.and ``Formula.and_iff fun p q => pure (mkAnd p q)
  | some ``Or, 2 => two args[0]! args[1]! ``Formula.or ``Formula.or_iff fun p q => pure (mkOr p q)
  | some ``Iff, 2 => two args[0]! args[1]! ``Formula.iff ``Formula.iff_iff fun p q => pure (mkIff p q)
  | some ``Not, 1 =>
    let a ← prop vars ρq ρr args[0]!
    return ⟨mkApp (mkConst ``Formula.not) a.φ, mkNot a.real,
      ← mkAppM ``Formula.not_iff #[a.q], ← mkAppM ``Formula.not_iff #[a.r]⟩
  | some ``True, 0 =>
    return ⟨mkConst ``Formula.tt, mkConst ``True,
      ← mkAppOptM ``Formula.true_iff' #[rat, none, none, ρq],
      ← mkAppOptM ``Formula.true_iff' #[real, none, none, ρr]⟩
  | some ``False, 0 =>
    return ⟨mkConst ``Formula.ff, mkConst ``False,
      ← mkAppOptM ``Formula.false_iff' #[rat, none, none, ρq],
      ← mkAppOptM ``Formula.false_iff' #[real, none, none, ρr]⟩
  | some name, k =>
    unless k ≥ 3 && args[0]!.consumeMData.isConstOf ``Rat do decline e
    if name == ``Eq && k == 3 then cmp ``Formula.eq_iff ``Rel.eq args[1]! args[2]!
    else if name == ``Ne && k == 3 then
      cmp ``Formula.ne_iff ``Rel.eq args[1]! args[2]! (neg := true)
    else if name == ``LT.lt && k == 4 then cmp ``Formula.lt_iff ``Rel.lt args[2]! args[3]!
    else if name == ``LE.le && k == 4 then cmp ``Formula.le_iff ``Rel.le args[2]! args[3]!
    else if name == ``GT.gt && k == 4 then
      cmp ``Formula.gt_iff ``Rel.lt args[2]! args[3]! (swap := true)
    else if name == ``GE.ge && k == 4 then
      cmp ``Formula.ge_iff ``Rel.le args[2]! args[3]! (swap := true)
    else decline e
  | none, _ => decline e

/-- The goal is over `ℚ`: it quantifies over `ℚ` or compares rationals. -/
def overRat (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .forallE _ ty _ _ | .lam _ ty _ _ => ty.isConstOf ``Rat
    | .app .. =>
      let k := if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 then true
        else t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 ||
          t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``GE.ge 4
      k && (t.getArg! 0).isConstOf ``Rat
    | _ => false).isSome

/-- Replace a goal over `ℚ` by the same linear sentence over `ℝ`, after reverting every rational
variable of the local context and the hypotheses that mention them. Returns `false`, changing nothing, for a goal
that is not over `ℚ`; declines a goal over `ℚ` outside the linear fragment. -/
def transfer? : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless overRat target do return false
  let mut vars := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).isConstOf ``Rat then
      vars := vars.push d.fvarId
  let (_, g) ← g.revert vars (preserveOrder := true)
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let nilQ := mkApp (mkConst ``List.nil [0]) (mkConst ``Rat)
    let nilR := mkApp (mkConst ``List.nil [0]) (mkConst ``Real)
    let r ← prop #[] nilQ nilR target
    let goal ← mkFreshExprSyntheticOpaqueMVar r.real (← g.getTag)
    let transfer ← mkAppOptM ``Formula.transfer_nil #[mkConst ``Real, none, none, none, r.φ]
    let proof ← mkAppM ``Iff.mpr #[r.q, ← mkAppM ``Iff.mpr #[transfer,
      ← mkAppM ``Iff.mp #[r.r, goal]]]
    unless ← isDefEq (← inferType proof) target do
      throwError "rcf: the reading of the goal over ℚ does not match it"
    g.assign proof
    replaceMainGoal [goal.mvarId!]
  return true

end Hex.RealTactic.Rational
