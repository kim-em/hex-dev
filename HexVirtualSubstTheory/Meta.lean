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

/-- `toExpr p` for the terms of an atom, folded in constant native stack. -/
def quoteTerms (p : MvPoly.Kernel.PolyList Int) : Expr :=
  let ty := toTypeExpr (List Nat × Int)
  let cons := mkApp (mkConst ``List.cons [0]) ty
  p.foldr (fun t acc => mkApp2 cons (toExpr t) acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- `quoteFormula` in constant native stack: a postorder walk whose pending connectives
(`.inr`) and subformulas (`.inl`) are kept on an explicit stack. -/
def quoteFormulaDeep (φ : Formula) : Expr := Id.run do
  let mut todo : Array (Formula ⊕ Formula) := #[.inl φ]
  let mut out : Array Expr := #[]
  while true do
    let some item := todo.back? | break
    todo := todo.pop
    match item with
    | .inl f =>
      match f with
      | .atom p c => out := out.push (mkApp2 (mkConst ``Kernel.Body.atom) (quoteTerms p) (quoteCmp c))
      | .tt => out := out.push (mkConst ``Kernel.Body.tt)
      | .ff => out := out.push (mkConst ``Kernel.Body.ff)
      | .not p => todo := (todo.push (.inr f)).push (.inl p)
      | .and p q | .or p q => todo := ((todo.push (.inr f)).push (.inl q)).push (.inl p)
    | .inr f =>
      match f with
      | .not _ => out := out.pop.push (mkApp (mkConst ``Kernel.Body.not) out.back!)
      | .and .. | .or .. =>
        let b := out.back!
        let out' := out.pop
        let k := if f matches .and .. then ``Kernel.Body.and else ``Kernel.Body.or
        out := out'.pop.push (mkApp2 (mkConst k) out'.back! b)
      | _ => pure ()
  return out.back!

/-- Quote a list-form formula: by recursion to depth 512, below which `quoteFormulaDeep`
takes over, so that deep formulas do not exhaust the native stack. -/
def quoteFormula (φ : Formula) : Expr := go 512 φ
where
  go : Nat → Formula → Expr
  | 0, φ => quoteFormulaDeep φ
  | _ + 1, .atom p c => mkApp2 (mkConst ``Kernel.Body.atom) (quoteTerms p) (quoteCmp c)
  | _ + 1, .tt => mkConst ``Kernel.Body.tt
  | _ + 1, .ff => mkConst ``Kernel.Body.ff
  | d + 1, .not p => mkApp (mkConst ``Kernel.Body.not) (go d p)
  | d + 1, .and p q => mkApp2 (mkConst ``Kernel.Body.and) (go d p) (go d q)
  | d + 1, .or p q => mkApp2 (mkConst ``Kernel.Body.or) (go d p) (go d q)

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

/-- `quoteRefutation` in constant native stack, walking as `quoteFormulaDeep` does. -/
def quoteRefutationDeep (r : Refutation) : Expr := Id.run do
  let mut todo : Array (Refutation ⊕ Refutation) := #[.inl r]
  let mut out : Array Expr := #[]
  while true do
    let some item := todo.back? | break
    todo := todo.pop
    match item with
    | .inl t =>
      match t with
      | .leaf l => out := out.push (mkApp (mkConst ``Refutation.leaf) (quoteLeaf l))
      | .branch _ l r => todo := ((todo.push (.inr t)).push (.inl r)).push (.inl l)
      | .elim r | .swap _ r => todo := (todo.push (.inr t)).push (.inl r)
    | .inr t =>
      match t with
      | .branch i .. =>
        let b := out.back!
        let out' := out.pop
        out := out'.pop.push (mkApp3 (mkConst ``Refutation.branch) (mkNatLit i) out'.back! b)
      | .elim _ => out := out.pop.push (mkApp (mkConst ``Refutation.elim) out.back!)
      | .swap j _ => out := out.pop.push (mkApp2 (mkConst ``Refutation.swap) (mkNatLit j) out.back!)
      | .leaf _ => pure ()
  return out.back!

/-- Quote a refutation: by recursion to depth 512, below which `quoteRefutationDeep` takes
over. -/
def quoteRefutation (r : Refutation) : Expr := go 512 r
where
  go : Nat → Refutation → Expr
  | 0, r => quoteRefutationDeep r
  | _ + 1, .leaf l => mkApp (mkConst ``Refutation.leaf) (quoteLeaf l)
  | d + 1, .branch i l r =>
    mkApp3 (mkConst ``Refutation.branch) (mkNatLit i) (go d l) (go d r)
  | d + 1, .elim r => mkApp (mkConst ``Refutation.elim) (go d r)
  | d + 1, .swap j r => mkApp2 (mkConst ``Refutation.swap) (mkNatLit j) (go d r)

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
  | .sizeEstimate => mkConst ``Reason.sizeEstimate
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

/-- The parts of a reified prenex formula `p` as literals, with a lemma
`kernelParts p = (qs, φ)`, so that a kernel replay computes them once. Returns
the lemma, the literal prefix and matrix, and their values. -/
def literalParts (p : Expr) :
    MetaM (Expr × Expr × Expr × List Quantifier × Formula) := do
  let parts ← mkAppM ``kernelParts #[p]
  let (qsV, φV) ← evalParts parts
  let qsE := quoteList (mkConst ``Quantifier) (qsV.map quoteQuantifier)
  let φE := quoteFormula φV
  let lit ← mkAppM ``Prod.mk #[qsE, φE]
  let hp ← addClosedProof (← mkEq parts lit) (← mkEqRefl lit)
  return (hp, qsE, φE, qsV, φV)

/-- Run `qeM` over the free arity `n`, returning its outcome and its steps in
order, each the start of its block, the coordinate eliminated and the output. -/
def qeTraced (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget) :
    MetaM (Kernel.Outcome × Array (Nat × Nat × Formula)) := do
  let notes ← IO.mkRef (#[] : Array (Nat × Nat × Formula))
  let note : Nat → Nat → Formula → EIO Exception Unit := fun s j ψ =>
    notes.modify (·.push (s, j, ψ))
  let outcome ← (qeEIO (← tickEIO) n qs φ budget [] note : EIO Exception _)
  return (outcome, ← notes.get)

/-- The plan, quoted, of the elimination order `steps` of `qeTraced` took over
the free arity `n`: per maximal block of `qs`, outermost first, the coordinates
its steps eliminated. Under it `Kernel.qe` takes the same successful steps
without ranking candidates. -/
def planOf (n : Nat) (qs : List Quantifier) (steps : Array (Nat × Nat × Formula)) :
    MetaM Expr := do
  -- each block's coordinates, consed in reverse and reversed once
  let byStart := steps.foldl (fun (m : Std.HashMap Nat (List Nat)) (s, j, _) =>
    m.insert s (j :: m.getD s [])) {}
  let plan := (Kernel.blocks qs).foldl (fun (acc : Nat × Array (List Nat)) (_, b) =>
    (acc.1 + b, acc.2.push (byStart.getD acc.1 []).reverse)) (n, #[]) |>.2.toList
  let natList := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  return quoteList natList (plan.map fun o => quoteList (mkConst ``Nat) (o.map mkNatLit))

/-- A step of a replayed trace: one elimination of `qeTraced`, at the block
starting at `s`, of coordinate `j`, leaving `χ`; or a batch at that block, the
exchanges `Formula.swapTo j t` of the pairs of `ps` in order, and then `Kernel.elimBatch` under `sel`,
leaving `χ`. -/
inductive TraceItem where
  | step (s j : Nat) (χ : Formula)
  | batch (s : Nat) (ps : List (Nat × Nat)) (sel : List Nat) (χ : Formula)

/-- The first of the equations `eqs` of `ψ`, numbered from `i`, that is a Gauss pivot for
coordinate `m` within the work budget: its index and pivot data. Each pivot's work is
`Gauss.formulaWork m budget.maxTerms b c ψ`: for the first linear pivot (while `first`
holds) computed directly, for later ones by `Gauss.workOf` from `ks`, which the caller
supplies evaluating to `Gauss.rowExps m ψ` (`Gauss.formulaWork_eq_workOf`), shared
across the pivots. -/
def firstPivot (budget : Budget) (m : Nat) (ψ : Formula) (ks : Thunk (List (Nat × Nat)))
    (first : Bool) (i : Nat) : List ListPoly → Option (Nat × Int × ListPoly)
  | [] => none
  | p :: ps =>
    match Gauss.linear? m p with
    | some (b, c) =>
      let w := if first then Gauss.formulaWork m budget.maxTerms b c ψ
        else Gauss.workOf budget.maxTerms b c ks.get
      if w ≤ budget.maxTerms then some (i, b, c)
      else firstPivot budget m ψ ks false (i + 1) ps
    | none => firstPivot budget m ψ ks first (i + 1) ps

/-- The pivots of a batch that eliminates coordinates `m - 1, m - 2, …` of `ψ`
in turn, at most `k` of them: at each, the first equation of the current formula
that is a pivot within the work budget, with every intermediate formula within
the node and term budgets. -/
def batchSel (budget : Budget) (k m : Nat) (ψ : Formula) : List Nat :=
  go k m ψ #[]
where
  /-- `batchSel` with the pivots found so far in `acc`, in constant stack. -/
  go : Nat → Nat → Formula → Array Nat → List Nat
  | 0, _, _, acc | _, 0, _, acc => acc.toList
  | k + 1, m + 1, ψ, acc =>
    match firstPivot budget m ψ (Thunk.mk fun _ => Gauss.rowExps m ψ) true 0
        (Gauss.equations false ψ) with
    | none => acc.toList
    | some (i, b, c) =>
      let ψ' := Gauss.substFormula m b c ψ
      if Formula.nodeCount ψ' ≤ budget.maxNodes && Formula.termCount ψ' ≤ budget.maxTerms then
        go k m ψ' (acc.push i)
      else acc.toList

/-- Exchange entries `j` and `k` of `a` as `swapList 0 j k` does on its list. -/
def swapAt (a : Array Nat) (j k : Nat) : Array Nat :=
  let x := a.getD k 0
  let y := a.getD j 0
  (a.setIfInBounds j x).setIfInBounds k y

/-- Exchanges placing the coordinates that the moves `ps` take to the last
`ps.length` positions there in fewer moves: each of them outside those
positions is exchanged with a position there holding none of them. -/
def placements (m : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  let k := ps.length
  let labels := ps.foldl (fun a (j, t) => swapAt a j t) (Array.range m)
  let cs := (labels.extract (m - k) m).toList
  let outside := cs.filter (· < m - k)
  let held := cs.foldl (fun (a : Array Bool) c => a.setIfInBounds c true) (Array.replicate m false)
  let free := ((List.range k).map (m - k + ·)).filter fun p => !held.getD p false
  outside.zip free

/-- Whether every exponent vector of `φ` has at least `l` entries, and whether `φ` has at
least one exponent vector. A `Formula.walk` over the nodes, so at constant native stack. -/
def coverage (l : Nat) (φ : Formula) : Bool × Bool :=
  Formula.walk (fun (a, b) ψ => match ψ with
    | .atom p _ => (a && p.all fun t => l ≤ t.1.length, b || !p.isEmpty)
    | _ => (a, b)) (true, false) [φ]

/-- Every exponent vector keeps its length; for each `i < labels.size` its entry at `i`
becomes its entry at `labels[i]` (zero past its end), and the entries from `labels.size` on
stay. Rebuilt by `Formula.rebuildGo`,
so at constant native stack. -/
def relabel (labels : Array Nat) (φ : Formula) : Formula :=
  Formula.rebuildGo (fun p c =>
    .atom (p.map fun t =>
      let e := t.1.toArray
      ((List.range e.size).map fun i => if i < labels.size then e.getD (labels.getD i i) 0
        else e.getD i 0, t.2)) c) .tt .ff .not .and .or .tt [.visit φ] []

/-- The exchanges `Formula.swapTo j t` of `ps` applied in order to `φ`. When every
exponent vector covers the coordinates moved, they are composed first and applied
in one pass; an exchange within the vectors moves exponents, so the composite is
the same relabelling. -/
def swapAll (ps : List (Nat × Nat)) (φ : Formula) : Formula :=
  let l := ps.foldl (fun l (j, t) => if j = t then l else max l (max j t + 1)) 0
  if l = 0 then φ else
  match coverage l φ with
  | (true, true) => relabel (ps.foldl (fun a (j, t) => swapAt a j t) (Array.range l)) φ
  | _ => ps.foldl (fun ψ (j, t) => Formula.swapTo j t ψ) φ

/-- A batch for the steps `run` of `qeTraced`, all of the innermost block of
the prefix `qs` over the free arity `n` and matrix `φ`: exchanges moving the
coordinates the leading Gauss steps among them eliminate to the end, and their
pivots, when there are at least two, with the output. The exchanges are the
steps' own moves, or `placements` for the same coordinates when those give as
many pivots. The pivots are searched afresh in the exchanged matrix, so the
batch may take fewer steps than the trace's run. -/
def batchOf (n : Nat) (qs : Array Quantifier) (φ : Formula) (budget : Budget)
    (run : List (Nat × Nat × Formula)) : Option (List (Nat × Nat) × List Nat × Formula) := do
  let q ← qs.back?
  let m := n + qs.size
  let moves := run.zipIdx.map fun ((_, j, _), i) => (j, m - 1 - i)
  let attempt (ps : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) × List Nat :=
    let σ := Formula.normalizeAtoms (swapAll ps φ)
    (ps, batchSel budget k m (if q == .forallReal then .not σ else σ))
  let (ps₂, sel₂) := attempt moves run.length
  let (ps₁, sel₁) := attempt (placements m (moves.take sel₂.length)) sel₂.length
  let (ps, sel) :=
    if sel₂.length > sel₁.length then ((ps₂.take sel₂.length).filter fun (j, t) => j != t, sel₂)
    else (ps₁, sel₁)
  guard (2 ≤ sel.length)
  let σ := swapAll ps φ
  let χ ← Kernel.elimBatch q m sel σ
  guard (Formula.nodeCount χ ≤ budget.maxNodes && Formula.termCount χ ≤ budget.maxTerms)
  return (ps, sel, χ)

/-- Whether a rerun outcome may replace `old`: only a success by a success. A
residual's reason names source binders by the slots of its own run, which a
rerun after a batch would number afresh. -/
def keeps : Kernel.Outcome → Kernel.Outcome → Bool
  | .success _, .success _ => true
  | _, _ => false

/-- The items replaying a run of `qeTraced` over the free arity `n` from the
prefix `qs` and matrix `φ`, with its outcome `outcome` and steps `steps`: each
run of steps in the innermost block is batched where `batchOf` applies and a
rerun of `qeTraced` from the batch's output `keeps` the outcome, the rest
replayed step by step. Returns the final outcome, and the items appended to
`acc`. -/
partial def traceItems (n : Nat) (budget : Budget) (qs : List Quantifier) (φ : Formula)
    (outcome : Kernel.Outcome) (steps : List (Nat × Nat × Formula))
    (acc : Array TraceItem := #[]) : MetaM (Kernel.Outcome × Array TraceItem) :=
  go qs.toArray φ outcome steps [] acc
where
  /-- `traceItems` with the prefix as an array, so that each step drops its last
  quantifier in `O(1)` (`Array.pop` on the uniquely owned array). `run` is the
  current block's run of `steps` when nonempty, so a step in the middle of a run
  takes the rest of it in `O(1)`. -/
  go (qs : Array Quantifier) (φ : Formula) (outcome : Kernel.Outcome)
      (steps run : List (Nat × Nat × Formula)) (acc : Array TraceItem) :
      MetaM (Kernel.Outcome × Array TraceItem) := do
    match steps with
    | [] => return (outcome, acc)
    | (s, j, χ) :: rest =>
      let run := if run.isEmpty then steps.takeWhile (·.1 == s) else run
      if let some (ps, sel, ψ) := batchOf n qs φ budget run then
        let qs' := qs.extract 0 (qs.size - sel.length)
        let (outcome', steps') ← qeTraced n qs'.toList ψ budget
        if keeps outcome outcome' then
          return ← go qs' ψ outcome' steps'.toList [] (acc.push (.batch s ps sel ψ))
      go qs.pop χ outcome rest run.tail (acc.push (.step s j χ))

/-- A proof of `∀ ρ, prenexToProp n qs' ψ ρ ↔ prenexToProp n qs φ ρ` replaying
the items `items` (`traceItems`) from the literal prefix `qs` and matrix `φ` over
the free arity `n`, returning it with the remaining prefix `qs'` and matrix
`ψ`. Each step is closed by two kernel equations on literals, the exchange
`Formula.swapTo j m φₖ = σₖ` and the elimination
`Kernel.elimQuant q m σₖ budget = .success φₖ₊₁`, composed by `traceStep`; each
batch by the validity of its input, its exchanges `Formula.swapTo j t` one
equation each (`traceSwap`), and the elimination
`Kernel.elimBatch q m sel σₖ = some φₖ₊₁` (`traceBatch`). -/
def traceProof (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (items : Array TraceItem) : MetaM (Expr × List Quantifier × Formula) := do
  let B := quoteBudget budget
  let qT := mkConst ``Quantifier
  let qsA := qs.toArray
  -- Every prefix reached is `qs.take l`; each is quoted once and shared by the edges using it.
  let prefixes ← IO.mkRef ({} : Std.HashMap Nat Expr)
  let quotePrefix (l : Nat) : MetaM Expr := do
    if let some e := (← prefixes.get)[l]? then return e
    let e := quoteList qT ((qsA.extract 0 l).toList.map quoteQuantifier)
    prefixes.modify (·.insert l e)
    return e
  let ty ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit n)) (mkConst ``Real)
  let prop (lE fE ρ : Expr) : Expr :=
    mkApp4 (mkConst ``Kernel.prenexToProp) (mkNatLit n) lE fE ρ
  let boolTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let le := fun (x y : Nat) => mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit x) (mkNatLit y)
    boolTrue
  let natT := mkConst ``Nat
  -- The per-step kernel equations, which do not depend on the valuation: each edge with the
  -- quoted prefix and matrix at both of its ends.
  let mut len := qsA.size
  let mut φk := φ
  let φ0E := quoteFormula φ
  let mut φE := φ0E
  let mut eqs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  for item in items do
    let some q := qsA[len - 1]?.filter fun _ => 0 < len
      | throwError "virtual_subst: trace step past the prefix (implementation failure)"
    let s := match item with | .step s .. | .batch s .. => s
    let a := s - n
    let b := len - a - 1
    let curE ← quotePrefix len
    let AE ← quotePrefix (min a len)
    match item with
    | .step _ j χ =>
      let m := n + len - 1
      let σ := Formula.swapTo j m φk
      let σE := quoteFormula σ
      let χE := quoteFormula χ
      let mE := mkNatLit m
      let hs ← addClosedProof
        (← mkEq (mkApp3 (mkConst ``Formula.swapTo) (mkNatLit j) mE φE) σE) (← mkEqRefl σE)
      let rhs := mkApp2 (mkConst ``ElimResult.success) (mkConst ``Formula) χE
      let he ← addClosedProof
        (← mkEq (mkApp4 (mkConst ``Kernel.elimQuant) (quoteQuantifier q) mE σE B) rhs)
        (← mkEqRefl rhs)
      let nextE ← quotePrefix (len - 1)
      let step := mkAppN (mkConst ``Kernel.traceStep)
        #[mkNatLit n, curE, nextE, AE, quoteQuantifier q, mkNatLit b, mkNatLit j,
          φE, σE, χE, B,
          ← mkEqRefl curE, ← mkEqRefl nextE, le (n + a) j, le j (n + a + b), hs, he]
      eqs := eqs.push (curE, φE, nextE, χE, step)
      len := len - 1
      φk := χ
      φE := χE
    | .batch _ ps sel χ =>
      let m := n + len
      let mut hv ← mkDecideProof (← mkAppM ``RealFormula.Kernel.Body.Valid #[mkNatLit m, φE])
      let hq ← mkEqRefl curE
      for (j, t) in ps do
        let σ := Formula.swapTo j t φk
        let σE := quoteFormula σ
        let hs ← addClosedProof
          (← mkEq (mkApp3 (mkConst ``Formula.swapTo) (mkNatLit j) (mkNatLit t) φE) σE)
          (← mkEqRefl σE)
        let h := mkAppN (mkConst ``Kernel.traceSwap)
          #[mkNatLit n, curE, AE, quoteQuantifier q, mkNatLit b, mkNatLit j, mkNatLit t, φE, σE,
            hq, hv, boolTrue, hs]
        eqs := eqs.push (curE, φE, curE, σE, ← mkAppM ``And.right #[h])
        hv ← mkAppM ``And.left #[h]
        φk := σ
        φE := σE
      let χE := quoteFormula χ
      let selE := quoteList natT (sel.map mkNatLit)
      let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Formula) χE
      let he ← addClosedProof
        (← mkEq (mkApp4 (mkConst ``Kernel.elimBatch) (quoteQuantifier q) (mkNatLit m) selE φE) rhs)
        (← mkEqRefl rhs)
      let k := sel.length
      let nextE ← quotePrefix (len - k)
      let batchStep := mkAppN (mkConst ``Kernel.traceBatch)
        #[mkNatLit n, curE, nextE, AE, quoteQuantifier q, mkNatLit b, selE, φE, χE,
          hq, ← mkEqRefl nextE, le k (b + 1), he]
      eqs := eqs.push (curE, φE, nextE, χE, batchStep)
      len := len - k
      φk := χ
      φE := χE
  let goalE ← quotePrefix qsA.size
  let proof ← withLocalDeclD `ρ ty fun ρ => do
    let goal := prop goalE φ0E ρ
    let mut acc := mkApp (mkConst ``Iff.refl) goal
    for (lE, fE, lE', χE, step) in eqs do
      acc := mkApp5 (mkConst ``Iff.trans) (prop lE' χE ρ) (prop lE fE ρ) goal (mkApp step ρ) acc
    mkLambdaFVars #[ρ] acc
  return (proof, (qsA.extract 0 len).toList, φk)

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
  reason : Option Reason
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

/-- Eliminate the quantifiers of `source` over the real parameters `params`. The
prenex route closes its kernel obligations step by step (`traceProof`) when
`trace` holds, and otherwise by one replay of `Kernel.qe` under the plan of the
compiled run. -/
def eliminate (source : Expr) (params : Array Expr := #[]) (budget : Budget := {})
    (ref : Syntax := .missing) (trace : Bool := true) : MetaM Elimination := do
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
    return { reified := r, formula := ψ, quantifiers := [], reason := none, route := "nested", proof }
  -- Prenex route.
  let (hp, qsE, φE, qsV, φV) ← literalParts r.formula
  let (outcome, steps) ← qeTraced params.size qsV φV budget
  if trace then
    let (outcome, items) ← traceItems params.size budget qsV φV outcome steps.toList
    let (h, qs, ψ) ← traceProof params.size qsV φV budget items
    let proof ← compose r (fun h ρ => mkAppM ``traceLit_correct #[hp, h, ρ]) h
    let reason := match outcome with | .residual _ _ reason => some reason | .success _ => none
    return { reified := r, formula := ψ, quantifiers := qs, reason, route := "prenex", proof }
  let lhs := mkApp5 (mkConst ``Kernel.qe) n qsE φE B (← planOf params.size qsV steps)
  match outcome with
  | .success ψ =>
    let rhs := mkApp (mkConst ``Kernel.Outcome.success) (quoteFormula ψ)
    let h ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let proof ← compose r (fun h ρ => mkAppM ``qeLit_correct #[hp, h, ρ]) h
    return { reified := r, formula := ψ, quantifiers := [], reason := none, route := "prenex", proof }
  | .residual qs ψ reason =>
    let qsE := quoteList (mkConst ``Quantifier) (qs.map quoteQuantifier)
    let rhs := mkApp3 (mkConst ``Kernel.Outcome.residual) qsE (quoteFormula ψ) (quoteReason reason)
    let h ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let proof ← compose r (fun h ρ => mkAppM ``qeLit_residual #[hp, h, ρ]) h
    return { reified := r, formula := ψ, quantifiers := qs, reason := some reason, route := "prenex", proof }

end Hex.VirtualSubst.Meta
