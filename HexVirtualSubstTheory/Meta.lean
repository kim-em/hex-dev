/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Soundness
public import HexVirtualSubstTheory.Refute
public meta import HexVirtualSubstTheory.Soundness
public meta import HexVirtualSubstTheory.Refute
public meta import HexRealFormulaTheory.Reify

public meta section

/-!
The meta-level quantifier-elimination API, for downstream tactics that need
the eliminated formula rather than goal closure.

`eliminate source params` reifies a real proposition over the given real
parameters, eliminates its quantifiers (nested route first, prenex route as
fallback), and returns the list-form output together with a kernel-checked
equivalence with the reified source. A prenex residual is returned with its
own equivalence.
-/

namespace Hex.VirtualSubst.Meta

open Lean Meta
open Hex.RealFormula

def quoteBudget (b : Budget) : Expr :=
  mkApp4 (mkConst ``Budget.mk) (mkNatLit b.maxSteps) (mkNatLit b.maxNodes) (mkNatLit b.maxTerms)
    (toExpr b.reorder)

def quoteCmp : Cmp → Expr
  | .eq => mkConst ``Cmp.eq | .ne => mkConst ``Cmp.ne | .lt => mkConst ``Cmp.lt
  | .le => mkConst ``Cmp.le | .gt => mkConst ``Cmp.gt | .ge => mkConst ``Cmp.ge

/-- Quote a list-form formula. -/
def quoteFormula : Formula → Expr
  | .atom p c => mkApp2 (mkConst ``Kernel.Body.atom) (toExpr p) (quoteCmp c)
  | .tt => mkConst ``Kernel.Body.tt
  | .ff => mkConst ``Kernel.Body.ff
  | .not p => mkApp (mkConst ``Kernel.Body.not) (quoteFormula p)
  | .and p q => mkApp2 (mkConst ``Kernel.Body.and) (quoteFormula p) (quoteFormula q)
  | .or p q => mkApp2 (mkConst ``Kernel.Body.or) (quoteFormula p) (quoteFormula q)

private def quoteNatList (l : List Nat) : Expr := toExpr l

/-- Quote a list of elements of the type `ty : Type`. -/
def quoteList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
    (mkApp (mkConst ``List.nil [0]) ty)

def quoteStep : Step → Expr
  | .fold path => mkApp (mkConst ``Step.fold) (quoteNatList path)
  | .scale path a b q =>
    mkApp4 (mkConst ``Step.scale) (quoteNatList path) (toExpr a) (toExpr b) (toExpr q)
  | .guarded path inner gs q =>
    mkApp4 (mkConst ``Step.guarded) (quoteNatList path) (quoteNatList inner) (toExpr gs)
      (toExpr q)

def quoteProposal (p : Proposal) : Expr :=
  mkApp2 (mkConst ``Proposal.mk) (quoteFormula p.output)
    (quoteList (mkConst ``Step) (p.trace.map quoteStep))

def quoteLeaf : Leaf → Expr
  | .absurd i => mkApp (mkConst ``Leaf.absurd) (mkNatLit i)
  | .constant i => mkApp (mkConst ``Leaf.constant) (mkNatLit i)
  | .clash i j => mkApp2 (mkConst ``Leaf.clash) (mkNatLit i) (mkNatLit j)
  | .combine ineqs eqs squares =>
    mkApp3 (mkConst ``Leaf.combine) (toExpr ineqs) (toExpr eqs) (toExpr squares)
  | .psatz terms eqs =>
    mkApp2 (mkConst ``Leaf.psatz)
      (quoteList (mkConst ``Product) (terms.map fun t =>
        mkApp3 (mkConst ``Product.mk) (toExpr t.factors) (toExpr t.squares) (mkNatLit t.weight)))
      (toExpr eqs)

def quoteRefutation : Refutation → Expr
  | .leaf r => mkApp (mkConst ``Refutation.leaf) (quoteLeaf r)
  | .branch i l r =>
    mkApp3 (mkConst ``Refutation.branch) (mkNatLit i) (quoteRefutation l) (quoteRefutation r)
  | .elim r => mkApp (mkConst ``Refutation.elim) (quoteRefutation r)

def quoteQuantifier : Quantifier → Expr
  | .existsReal => mkConst ``Quantifier.existsReal
  | .forallReal => mkConst ``Quantifier.forallReal

def quoteReason : Reason → Expr
  | .degreeExceeded i d b =>
    mkApp3 (mkConst ``Reason.degreeExceeded) (mkNatLit i) (mkNatLit d) (mkNatLit b)
  | .malformed => mkConst ``Reason.malformed
  | .stepBudget => mkConst ``Reason.stepBudget
  | .nodeBudget => mkConst ``Reason.nodeBudget
  | .termBudget => mkConst ``Reason.termBudget
  | .nonPolynomial => mkConst ``Reason.nonPolynomial
  | .unsupportedBinder => mkConst ``Reason.unsupportedBinder
  | .symbolicDenominator => mkConst ``Reason.symbolicDenominator
  | .symbolicResidue => mkConst ``Reason.symbolicResidue
  | .replayBudget => mkConst ``Reason.replayBudget
  | .certificateRejected => mkConst ``Reason.certificateRejected
  | .backendUnavailable => mkConst ``Reason.backendUnavailable

private unsafe def evalTreeUnsafe (e : Expr) : MetaM Kernel.Tree :=
  evalExpr Kernel.Tree (mkConst ``Kernel.Tree) e

/-- Compiled evaluation of an elimination tree. -/
@[implemented_by evalTreeUnsafe]
opaque evalTree (e : Expr) : MetaM Kernel.Tree

/-- The interruption point of the compiled eliminators, passed to their `EIO` entry points:
heartbeats and cancellation are checked between elimination steps. -/
def tickEIO : CoreM (EIO Exception Unit) := Reify.tickEIO "virtual_subst"

private unsafe def evalNatUnsafe (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e

/-- Compiled evaluation of a size. -/
@[implemented_by evalNatUnsafe]
opaque evalSize (e : Expr) : MetaM Nat

private unsafe def evalPartsUnsafe (e : Expr) : MetaM (List Quantifier × Formula) := do
  evalExpr (List Quantifier × Formula)
    (← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Quantifier], mkConst ``Kernel.Body]) e

/-- Compiled evaluation of a kernel prefix and matrix. -/
@[implemented_by evalPartsUnsafe]
opaque evalParts (e : Expr) : MetaM (List Quantifier × Formula)

/-- Add a closed proof as an auxiliary lemma, checked by the kernel exactly once. -/
def addClosedProof (target proof : Expr) : MetaM Expr := do
  if target.hasFVar || target.hasMVar || proof.hasFVar || proof.hasMVar then
    throwError "virtual_subst: open kernel obligation (implementation failure){indentExpr target}"
  let name ← withOptions (Lean.Elab.async.set · false) do
    mkAuxLemma [] target proof (cache := false)
  return mkConst name

/-- The result of eliminating quantifiers from a reified proposition. -/
structure Elimination where
  /-- The reification, including the parameter order and binder names. -/
  reified : Reify.Result
  /-- The list-form output over `reified.parameters.size` coordinates: the
  eliminated formula, or the matrix of a residual. -/
  formula : Formula
  /-- The quantifiers remaining over `formula`; empty on success. -/
  quantifiers : List Quantifier
  /-- Why elimination stopped, for a residual. -/
  stop : Option Reason
  /-- `"nested"` or `"prenex"`. -/
  route : String
  /-- A proof of `∀ ρ, Kernel.prenexToProp n quantifiers formula ρ ↔ reified.source ρ`
  (for an empty prefix, `prenexToProp n [] φ ρ` is `Kernel.Body.toProp φ ρ`). -/
  proof : Expr

/-- Compose a closed kernel equation `h` with a correctness theorem `thm h ρ`
and the reifier's equivalence. -/
private def compose (r : Reify.Result) (thm : Expr → Expr → MetaM Expr) (h : Expr) :
    MetaM Expr := do
  let n := r.parameters.size
  let ty ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit n)) (mkConst ``Real)
  withLocalDeclD `ρ ty fun ρ => do
    mkLambdaFVars #[ρ] (← mkAppM ``Iff.trans #[← thm h ρ, mkApp r.proof ρ])

/-- Eliminate the quantifiers of `source` over the real parameters `params`. -/
def eliminate (source : Expr) (params : Array Expr := #[]) (budget : Budget := {})
    (ref : Syntax := .missing) : MetaM Elimination := do
  let r ← Reify.reify! source params (config := { reference := ref })
  let n := mkNatLit params.size
  let B := quoteBudget budget
  -- Nested route.
  let tree ← mkAppM ``toTree #[r.scopedFormula]
  let lhs := mkApp3 (mkConst ``Kernel.nested) n tree B
  if let .success ψ ← nestedEIO (← tickEIO) params.size (← evalTree tree) budget then
    let rhs ← mkAppM ``ElimResult.success #[quoteFormula ψ]
    let h ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let proof ← compose r (fun h ρ => mkAppM ``nestedScoped_correct #[h, ρ]) h
    return { reified := r, formula := ψ, quantifiers := [], stop := none, route := "nested", proof }
  -- Prenex route.
  let parts ← mkAppM ``kernelParts #[r.formula]
  let lhs := mkApp4 (mkConst ``Kernel.qe) n (← mkAppM ``Prod.fst #[parts])
    (← mkAppM ``Prod.snd #[parts]) B
  let (qsV, φV) ← evalParts parts
  match ← qeEIO (← tickEIO) params.size qsV φV budget with
  | .success ψ =>
    let rhs := mkApp (mkConst ``Kernel.Outcome.success) (quoteFormula ψ)
    let h ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let proof ← compose r (fun h ρ => mkAppM ``qeParts_correct #[h, ρ]) h
    return { reified := r, formula := ψ, quantifiers := [], stop := none, route := "prenex", proof }
  | .residual qs ψ reason =>
    let qsE ← mkListLit (mkConst ``Quantifier) (qs.map quoteQuantifier)
    let rhs := mkApp3 (mkConst ``Kernel.Outcome.residual) qsE (quoteFormula ψ) (quoteReason reason)
    let h ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let proof ← compose r (fun h ρ => mkAppM ``qeParts_residual #[h, ρ]) h
    let stop := some reason
    return { reified := r, formula := ψ, quantifiers := qs, stop, route := "prenex", proof }

end Hex.VirtualSubst.Meta
