/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexRealFormulaTheory.Reify.Parse
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Lean.Elab.Tactic.Meta

public meta section

/-! Compose ring-batch certificates, coordinate maps, and logical equivalences. -/

namespace Hex.RealFormula.Reify

open Lean Meta Qq

/-- The constructor of a comparison, as an `Expr`. -/
def quoteCmp : Cmp → Expr
  | .eq => mkConst ``Cmp.eq | .ne => mkConst ``Cmp.ne
  | .lt => mkConst ``Cmp.lt | .le => mkConst ``Cmp.le
  | .gt => mkConst ``Cmp.gt | .ge => mkConst ``Cmp.ge

/-- The lemma stating `c.rel a b` in the source's form of the comparison `c`. -/
def relLemma : Cmp → Name
  | .eq => ``Cmp.rel_eq | .ne => ``Cmp.rel_ne
  | .lt => ``Cmp.rel_lt | .le => ``Cmp.rel_le
  | .gt => ``Cmp.rel_gt | .ge => ``Cmp.rel_ge

/-- The constructor of a quantifier, as an `Expr`. -/
def quoteQuantifier : Quantifier → Expr
  | .existsReal => mkConst ``Quantifier.existsReal
  | .forallReal => mkConst ``Quantifier.forallReal

/-- The element `⟨i, h⟩ : Fin n` as an `Expr`, with `i < n` proved by `decide`. -/
def quoteFin (n i : Nat) : MetaM Expr := do
  let nQ : Q(ℕ) := toExpr n
  let iQ : Q(ℕ) := toExpr i
  mkAppM ``Fin.mk #[iQ, ← mkDecideProof q($iQ < $nQ)]

/-- The coordinate of each element of `scope`, the first one for a repeated element. -/
def indexMap (scope : Array Expr) : Std.HashMap Expr Nat := Id.run do
  let mut m : Std.HashMap Expr Nat := {}
  for h : i in [:scope.size] do m := m.insertIfNew scope[i] i
  return m

/-- The real zero as `Poly.project_correct` states it, `(0 : ℝ)`, so that an
atom outside the scope and the projection's zero coordinate are the same term. -/
def realZero : Expr := q((0 : ℝ))

/-- The projection of the atoms (free variables) into a scope of `width`
coordinates indexed by `index`, and the zero substitution of each atom outside
the scope, from one lookup per atom. The projection reads a balanced `RArray`
literal, so the kernel reaches each coordinate in logarithmically many steps. -/
private def projection (atoms : Array Expr) (width : Nat) (index : Std.HashMap Expr Nat) :
    MetaM (Expr × Std.HashMap FVarId Expr) := do
  let ty := mkApp (mkConst ``Fin) (mkNatLit width)
  let optionTy := mkApp (mkConst ``Option [.zero]) ty
  let zero := realZero
  let mut entries : Array Expr := Array.mkEmpty atoms.size
  let mut zeros : Std.HashMap FVarId Expr := {}
  for x in atoms do
    match index[x]? with
    | none =>
      entries := entries.push (mkApp (mkConst ``Option.none [.zero]) ty)
      zeros := zeros.insert x.fvarId! zero
    | some i =>
      entries := entries.push (mkApp2 (mkConst ``Option.some [.zero]) ty (← quoteFin width i))
  let domain := mkApp (mkConst ``Fin) (mkNatLit atoms.size)
  if h : 0 < entries.size then
    let arr ← RArray.toExpr optionTy id (RArray.ofFn (entries[·]) h)
    let read := mkApp3 (mkConst ``RArray.get [.zero]) optionTy arr
      (mkApp2 (mkConst ``Fin.val) (mkNatLit atoms.size) (.bvar 0))
    return (mkLambda `i .default domain read, zeros)
  else
    return (mkLambda `i .default domain (mkApp (mkConst ``Option.none [.zero]) ty), zeros)

/-- `e` with each free variable in `zeros` replaced by its value. `Expr.replace`
visits each shared node once by pointer and skips subterms without free
variables; each free variable it visits costs one hash-map lookup, so the
expected cost is linear in the size of `e` as a DAG. -/
def substitute (zeros : Std.HashMap FVarId Expr) (e : Expr) : Expr :=
  if zeros.isEmpty then e else
    e.replace fun s =>
      if !s.hasFVar then some s
      else if s.isFVar then some (zeros.getD s.fvarId! s)
      else none

/-- The projection of the sealed `atoms` into `scope`, and the zero
substitution of each atom outside `scope`, built once per scope. One
reification seals one batch, so `atoms` is the same for every scope. -/
def scopeProjection (atoms scope : Array Expr) : ReifyM (Expr × Std.HashMap FVarId Expr) := do
  let key := scopeKey scope
  if let some r := (← get).projections[key]? then return r
  let r ← projection atoms scope.size (indexMap scope)
  modify fun s => { s with projections := s.projections.insert key r }
  return r

/-- A proof of `target` by the tactic `tacticCode`, declined as an internal error when
the tactic leaves goals open. -/
def prove (target : Expr) (tacticCode : Syntax) : ReifyM Expr := do
  let goal ← mkFreshExprMVar target
  let goals ← liftM <| Lean.Elab.runTactic' goal.mvarId! tacticCode
  unless goals.isEmpty do abort (.internal "coordinate proof left open goals")
  let proof ← instantiateMVars goal
  return proof

/-- A proof of `F = V` for valuations `F V : Fin m → ℝ` that agree coordinatewise by
definitional unfolding: `List.ofFn_injective rfl`, which the kernel checks by unfolding both
lists, so no elaborator goal is opened per coordinate and neither side is type-checked by the
elaborator. -/
def valuationEqAt (m F V : Expr) : Expr :=
  let real := mkConst ``Real
  let list := mkApp (mkConst ``List [.zero]) real
  let ofFn (f : Expr) := mkApp3 (mkConst ``List.ofFn [.zero]) real m f
  let listEq := mkApp3 (mkConst ``Eq [.succ .zero]) list (ofFn F) (ofFn V)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) list (ofFn F)
  mkApp5 (mkConst ``List.ofFn_injective [.zero]) real m F V
    (mkExpectedTypeHintCore refl listEq .zero)

/-- The valuation equality `F = V` between the projected valuation `F` and the
ring batch's valuation `V`, both of type `Fin m → ℝ`, by `valuationEqAt`, proved
once per pair and then reused. -/
def valuationEq (F V : Expr) : ReifyM Expr := do
  if let some h := (← get).coordinates[(F, V)]? then return h
  let .forallE _ dom _ _ ← whnfR (← inferType F)
    | abort (.internal "projected valuation is not a function")
  let h := valuationEqAt dom.appArg! F V
  modify fun s => { s with coordinates := s.coordinates.insert (F, V) h }
  return h

/-- A proof of `rhs = lhs`, where `rhs` is `Poly.eval p F` and `lhs` is the ring
batch's `MvPoly.eval₂ Int.cast V p`, which `Poly.eval` unfolds to. The polynomial
is the same on both sides, so only the valuations need to agree. -/
def coordinate (rhs lhs : Expr) : ReifyM Expr := do
  if rhs.isAppOfArity ``Poly.eval 3 && lhs.getAppFn.isConstOf ``MvPoly.eval₂ &&
      rhs.appFn!.appArg! == lhs.appArg! then
    let h ← mkCongrArg rhs.appFn! (← valuationEq rhs.appArg! lhs.appFn!.appArg!)
    return ← mkExpectedTypeHint h (← mkEq rhs lhs)
  prove (← mkEq rhs lhs)
    (← `(tactic| (unfold Poly.eval; congr 1 <;> (first | (funext i; fin_cases i <;> simp only [Nat.cast_zero] <;> rfl) | rfl))))

/-- A subtree assembled in its binder scope: its `Scoped` syntax, a proof of
`lhs ↔ rhs`, where `lhs` is definitionally `Scoped.toProp expr ρ` at the scope's
valuation `ρ` and `rhs` is the source proposition, and its quantifier-free form when it
has no binder. -/
structure ScopedResult where
  /-- The `Scoped` syntax of the subtree. -/
  expr : Expr
  /-- A proof of `lhs ↔ rhs`. -/
  proof : Expr
  /-- The `QF` syntax of the subtree, when it has no binder. -/
  qf? : Option Expr
  /-- A proof of `Scoped.toQF? expr = some qf`, built alongside `qf?`. -/
  qfEq? : Option Expr
  /-- The executable formula that `expr` denotes, with its scope width, built
  alongside `expr` from the same atom conversions and connectives. -/
  value : (k : Nat) × Scoped k
  /-- The left side of `proof`'s equivalence, built alongside it, so that no proof's type is
  inferred to read it. It is definitionally `Scoped.toProp expr ρ` at the scope's valuation
  `ρ` in every case, and syntactically that term for a comparison atom, an implication and a
  biconditional. Otherwise it is that term unfolded one level: `True` or `False` for a truth
  value, `¬l` for a negation, `l ∧ l'` or `l ∨ l'` for a conjunction or disjunction, and
  `∃ x, …` or `∀ x, …` for a run of quantifiers, with the operands' sides `l`, `l'` and, below
  the innermost binder, the valuation of the run's scope bound by a `let`. -/
  lhs : Expr
  /-- The right side of `proof`'s equivalence. -/
  rhs : Expr

/-- A proof of `stated' ↔ source`, where `stated'` is `stated` over the source's
carrier, when the two comparisons have the same operands and differ only in
their carrier or order instance. It is congruence from the equality of the
instances: the kernel then compares the instances, not the comparisons, which
could unfold `Real.lt` and then the operands, and `stated'` differs from
`stated` only in a carrier that the kernel compares as an argument. `none`
when there is nothing to bridge. -/
private def instanceBridge (stated source : Expr) : ReifyM (Option Expr) := do
  let f := stated.getAppFn
  unless stated != source && f.isConst && source.getAppFn == f &&
      stated.getAppNumArgs == 4 && source.getAppNumArgs == 4 do
    return none
  let xs := stated.getAppArgs
  let ys := source.getAppArgs
  unless xs[2]! == ys[2]! && xs[3]! == ys[3]! do return none
  let (α, i₀, i) := (ys[0]!, xs[1]!, ys[1]!)
  unless ← isDefEq xs[0]! α do return none
  let instTy ← inferType i
  unless ← isDefEq (← inferType i₀) instTy do return none
  unless ← isDefEq i₀ i do return none
  let u ← getLevel instTy
  let hInst ← mkExpectedTypeHint (← mkEqRefl i₀) (mkApp3 (mkConst ``Eq [u]) instTy i₀ i)
  let motive ← withLocalDeclD `inst instTy fun x =>
    mkLambdaFVars #[x] (mkAppN f #[α, x, xs[2]!, xs[3]!])
  let h ← mkExpectedTypeHint (← mkCongrArg motive hInst)
    (← mkEq (mkAppN f #[α, i₀, xs[2]!, xs[3]!]) source)
  return some (← mkAppM ``Iff.of_eq #[h])

/-- The executable polynomial of the atom `entry` in `scope`: the entry's
converted terms over the sealed atoms, projected into the scope as
`Poly.project` projects the quoted polynomial. The quoted polynomial maps the
terms' coefficients by the provider's `ofInt`, which must therefore be
definitionally the identity on `Int`. -/
private def atomPoly (batch : Reflect.RingBatch) (entry : Reflect.RingEntry)
    (scope : Array Expr) : ReifyM (Poly scope.size) := do
  let c := entry.conversion
  let identity := mkApp (mkConst ``id [.succ .zero]) (mkConst ``Int)
  unless c.provider.ofInt == identity ||
      (← withNewMCtxDepth (isDefEq c.provider.ofInt identity)) do
    abort (.internal "the ring provider's coefficient map is not the identity on Int")
  let m := batch.sealed.n
  let ts : List (Mono m × Int) ← if h : c.sealed.n = m then pure (h ▸ c.terms) else
    abort (.internal "a ring entry was converted over a different sealed environment")
  let poly : Poly m := Reflect.ofIntTerms id ts
  let index := indexMap scope
  let targets : Array (Option (Fin scope.size)) := batch.sealed.atoms.map fun x =>
    index[x]?.bind fun i => if hi : i < scope.size then some ⟨i, hi⟩ else none
  return Poly.project (fun i => targets[i.val]?.join) poly

/-- The result for a comparison atom: `matrix (atom ⟨Poly.project σ p, cmp⟩)` for the
ring batch's polynomial `p` of the view's numerator, projected into `scope`. Its
equivalence with the source chains `Poly.project_correct`, the valuation equality,
the ring certificate, `Cmp.clear_correct` on the view's denominator, the
comparison's `relLemma`, and `instanceBridge` when needed. -/
private def atom (batch : Reflect.RingBatch) (source : Expr) (scope : Array Expr)
    (cmp : Cmp) (view : Cleared) (id : Nat) : ReifyM ScopedResult := do
  let some entry := batch.entries[id]?
    | abort (.internal "ring batch entry identifier out of range")
  let poly := entry.result.value
  unless ← isDefEq (← inferType poly) (mkApp (mkConst ``Poly) (mkNatLit batch.sealed.n)) do
    abort (.unsupported source "ring provider must return integer coefficients")
  let (σ, zeros) ← scopeProjection batch.sealed.atoms scope
  let ρ ← scopeValuation scope
  let m := mkNatLit batch.sealed.n
  let n := mkNatLit scope.size
  let p := mkAppN (mkConst ``Poly.project) #[m, n, σ, poly]
  let hp := mkAppN (mkConst ``Poly.project_correct) #[m, n, σ, poly, ρ]
  let ringProof := substitute zeros entry.result.proof
  let some (_, _, rhs) := (← inferType hp).eq?
    | abort (.internal "projection proof is not an equality")
  let some (_, lhs, _) := (← inferType ringProof).eq?
    | abort (.internal "ring proof is not an equality")
  let hρ ← coordinate rhs lhs
  let evalProof ← mkEqTrans hp (← mkEqTrans hρ ringProof)
  let clearProof ← mkEqTrans view.proof (← mkEqSymm evalProof)
  let dQ : Q(ℕ) := toExpr view.denominator
  let hd ← mkDecideProof q(0 < $dQ)
  let c := quoteCmp cmp
  let proof ← mkAppM ``Cmp.clear_correct #[c, hd, clearProof]
  let some (_, rel) := (← instantiateMVars (← inferType proof)).iff?
    | abort (.internal "the clearing proof is not an equivalence")
  let rel := rel.getAppArgs
  let proof ← mkAppM ``Iff.trans #[proof, mkApp2 (mkConst (relLemma cmp)) rel[1]! rel[2]!]
  let some (_, stated) := (← instantiateMVars (← inferType proof)).iff?
    | abort (.internal "the comparison proof is not an equivalence")
  let proof ← match ← instanceBridge stated (← instantiateMVars source) with
    | some bridge => mkAppM ``Iff.trans #[proof, bridge]
    | none => pure proof
  let proof ← mkAppM ``Iff.trans #[← mkAppM ``Scoped.toProp_atom #[p, c, ρ], proof]
  let a ← mkAppM ``Atom.mk #[p, c]
  let qf ← mkAppM ``QF.atom #[a]
  let expr ← mkAppM ``Scoped.matrix #[qf]
  let target := mkApp2 (mkConst ``Iff) (← mkAppM ``Scoped.toProp #[expr, ρ]) source
  unless ← isDefEq (← inferType proof) target do
    abort (.unsupported source "comparison or arithmetic instances differ from real arithmetic")
  return ⟨expr, ← mkExpectedTypeHint proof target, some qf,
    some (mkApp2 (mkConst ``Scoped.toQF?_matrix) n qf),
    ⟨scope.size, .matrix (.atom ⟨← atomPoly batch entry scope, cmp⟩)⟩,
    target.appFn!.appArg!, source⟩

/-- A pending step of `assemble`'s traversal. -/
private inductive Step where
  /-- Assemble a subtree in a binder scope. -/
  | visit (scope : Array Expr) (tree : Tree)
  /-- Negate the most recent result. -/
  | not
  /-- Combine the two most recent results. -/
  | binary (scope : Array Expr) (op : BooleanOp)
  /-- Close the most recent result, assembled in `scope` extended by the run's
  binders, under the run's quantifiers. -/
  | quant (scope : Array Expr) (run : Array (Quantifier × Expr))

/-- The result for a leaf of the tree: an atom by `atom`, and `True` or `False` as
`QF.tt` or `QF.ff` with `Iff.rfl`. -/
private def leaf (batch : Reflect.RingBatch) : Tree → ReifyM ScopedResult
  | .atom source scope cmp view id => atom batch source scope cmp view id
  | .truth value scope => do
    let qf := mkApp (mkConst (if value then ``QF.tt else ``QF.ff)) (mkNatLit scope.size)
    let expr ← mkAppM ``Scoped.matrix #[qf]
    let proposition := mkConst (if value then ``True else ``False)
    return ⟨expr, mkApp (mkConst ``Iff.rfl) proposition, some qf,
      some (mkApp2 (mkConst ``Scoped.toQF?_matrix) (mkNatLit scope.size) qf),
      ⟨scope.size, .matrix (if value then .tt else .ff)⟩, proposition, proposition⟩
  | _ => abort (.internal "a connective reached the leaf assembler")

/-- The negation of a result, by `not_congr`, with `Scoped.toQF?_not` for its
quantifier-free form. -/
private def negate (p : ScopedResult) : ReifyM ScopedResult := do
  let (l, r) := (p.lhs, p.rhs)
  let qf? ← p.qf?.mapM fun q => mkAppM ``QF.not #[q]
  let qfEq? ← p.qfEq?.mapM fun h => mkAppM ``Scoped.toQF?_not #[h]
  return ⟨← mkAppM ``Scoped.not #[p.expr], mkApp3 (mkConst ``not_congr) l r p.proof, qf?, qfEq?,
    ⟨p.value.1, .not p.value.2⟩, mkNot l, mkNot r⟩

/-- The connective `op` of two results in `scope`, by the matching congruence lemma. An
implication or biconditional is restated by `Scoped.imp_correct` or
`Scoped.iff_correct`, since `Scoped.imp` is encoded as `¬p ∨ q`. -/
private def combine (scope : Array Expr) (op : BooleanOp) (p q : ScopedResult) :
    ReifyM ScopedResult := do
  let (lp, rp) := (p.lhs, p.rhs)
  let (lq, rq) := (q.lhs, q.rhs)
  let (ctor, qctor, qfRule) := match op with
    | .and => (``Scoped.and, ``QF.and, ``Scoped.toQF?_and)
    | .or => (``Scoped.or, ``QF.or, ``Scoped.toQF?_or)
    | .imp => (``Scoped.imp, ``QF.imp, ``Scoped.toQF?_imp)
    | .iff => (``Scoped.iff, ``QF.iff, ``Scoped.toQF?_iff)
  let n := mkNatLit scope.size
  let expr := mkApp3 (mkConst ctor) n p.expr q.expr
  -- The congruence of the two equivalences, with its implicit arguments explicit.
  let (proof, l, r) := match op with
    | .and => (mkAppN (mkConst ``and_congr) #[lp, rp, lq, rq, p.proof, q.proof],
        mkApp2 (mkConst ``And) lp lq, mkApp2 (mkConst ``And) rp rq)
    | .or => (mkAppN (mkConst ``or_congr) #[lp, rp, lq, rq, p.proof, q.proof],
        mkApp2 (mkConst ``Or) lp lq, mkApp2 (mkConst ``Or) rp rq)
    | .imp => (mkAppN (mkConst ``imp_congr) #[lp, lq, rp, rq, p.proof, q.proof],
        .forallE `a lp lq .default, .forallE `a rp rq .default)
    | .iff => (mkAppN (mkConst ``iff_congr) #[lp, rp, lq, rq, p.proof, q.proof],
        mkApp2 (mkConst ``Iff) lp lq, mkApp2 (mkConst ``Iff) rp rq)
  let (proof, l) ← match op with
    | .imp | .iff => do
      let ρ ← scopeValuation scope
      let rule := mkApp4 (mkConst (if op == .imp then ``Scoped.imp_correct else ``Scoped.iff_correct))
        n p.expr q.expr ρ
      let a := mkApp3 (mkConst ``Scoped.toProp) n expr ρ
      pure (mkApp5 (mkConst ``Iff.trans) a l r rule proof, a)
    | _ => pure (proof, l)
  let qf? ← match p.qf?, q.qf? with
    | some a, some b => pure (some (← mkAppM qctor #[a, b]))
    | _, _ => pure none
  let qfEq? ← match p.qfEq?, q.qfEq? with
    | some hp, some hq => pure (some (← mkAppM qfRule #[hp, hq]))
    | _, _ => pure none
  let ⟨k, a⟩ := p.value
  let ⟨k', b⟩ := q.value
  let b : Scoped k ← if h : k' = k then pure (h ▸ b) else
    abort (.internal "the operands of a connective have different scopes")
  let value : Scoped k := match op with
    | .and => .and a b | .or => .or a b | .imp => .imp a b | .iff => .iff a b
  return ⟨expr, proof, qf?, qfEq?, ⟨k, value⟩, l, r⟩

/-- Close `body`, assembled in `scope` extended by the binders of `run`, under the run's
quantifiers. The valuation local of the scope below the run's last binder, which `collect`
opened (`withValuation`), is bound by a `let` below that binder, whose value is `append` of
`scope`'s valuation at each of the run's bound variables. The `let` occurs in the left side and
in the proof below the innermost binder, so atoms read their coordinates from it
definitionally. The body's sides and proof are abstracted over the run's binders and that local
in one pass each, and every level then wraps the previous one. The right side, the source,
mentions no valuation local; the innermost level drops its index. -/
private def closeRun (scope : Array Expr) (run : Array (Quantifier × Expr))
    (body : ScopedResult) : ReifyM ScopedResult := do
  let xs := run.map (·.2)
  let some ρ := (← get).valuations[((scope.size + xs.size, xs.back?.map (·.fvarId!)) : ScopeKey)]?
    | abort (.internal "a quantified scope has no valuation local")
  let base ← scopeValuation scope
  -- The run's valuation below its last binder, where the `i`-th binder is `#(run.size - 1 - i)`.
  let mut chain := base
  for i in [:xs.size] do chain := appendAt (scope.size + i) chain (.bvar (xs.size - 1 - i))
  let innermost := xs.size - 1
  let bindValuation (j : Nat) (e : Expr) : Expr :=
    if j = innermost then .letE `ρ (valuationType (scope.size + xs.size)) chain e false else e
  let nested := xs.push ρ
  let mut proof := body.proof.abstract nested
  let mut l := body.lhs.abstract nested
  let mut r := body.rhs.abstract nested
  let mut expr := body.expr
  let mut value := body.value
  for h : k in [0:run.size] do
    let j := run.size - 1 - k
    let (kind, x) := run[j]'(by have := h.upper; simp at this; omega)
    let decl ← x.fvarId!.getDecl
    let (name, ty) := (decl.userName, decl.type)
    let rB := if j = innermost then r.lowerLooseBVars 1 1 else r
    let lB := bindValuation j l
    let p := Expr.lam name ty lB .default
    let q := Expr.lam name ty rB .default
    let h := Expr.lam name ty (bindValuation j proof) .default
    let u ← getLevel ty
    if kind == .existsReal then
      proof := mkApp4 (mkConst ``exists_congr [u]) ty p q h
      l := mkApp2 (mkConst ``Exists [u]) ty p
      r := mkApp2 (mkConst ``Exists [u]) ty q
    else
      proof := mkApp4 (mkConst ``forall_congr' [u]) ty p q h
      l := .forallE name ty lB .default
      r := .forallE name ty rB .default
    expr := mkApp3 (mkConst ``Scoped.quant) (mkNatLit (scope.size + j)) (quoteQuantifier kind) expr
    value ← match value with
      | ⟨w + 1, s⟩ => pure ⟨w, .quant kind s⟩
      | ⟨0, _⟩ => abort (.internal "a quantified body has no binder in scope")
  return ⟨expr, proof, none, none, value, l, r⟩

/-- Assemble `tree`, whose binder scope is `scope`. The walk over the tree keeps
its own stack rather than recursing into subtrees, and a run of consecutive
quantifiers is closed in one step. -/
def assemble (batch : Reflect.RingBatch) (scope : Array Expr) (tree : Tree) :
    ReifyM ScopedResult := do
  let mut todo : Array Step := #[.visit scope tree]
  let mut done : Array ScopedResult := #[]
  while let some step := todo.back? do
    checkpoint "real formula assembly"
    todo := todo.pop
    match step with
    | .visit scope (.not p) => todo := todo.push .not |>.push (.visit scope p)
    | .visit scope (.binary op p q) =>
      todo := todo.push (.binary scope op) |>.push (.visit scope q) |>.push (.visit scope p)
    | .visit scope (.quant kind x _ p) =>
      let mut run := #[(kind, x)]
      let mut body := p
      repeat
        match body with
        | .quant k y _ b => run := run.push (k, y); body := b
        | _ => break
      todo := todo.push (.quant scope run) |>.push (.visit (scope ++ run.map (·.2)) body)
    | .visit _ t => done := done.push (← leaf batch t)
    | .not =>
      let some p := done.back? | abort (.internal "formula assembly lost an operand")
      done := done.pop.push (← negate p)
    | .binary scope op =>
      let some q := done.back? | abort (.internal "formula assembly lost an operand")
      let some p := done.pop.back? | abort (.internal "formula assembly lost an operand")
      done := done.pop.pop.push (← combine scope op p q)
    | .quant scope run =>
      let some p := done.back? | abort (.internal "formula assembly lost an operand")
      done := done.pop.push (← closeRun scope run p)
  let some r := done.back? | abort (.internal "formula assembly produced no result")
  return r

end Hex.RealFormula.Reify
