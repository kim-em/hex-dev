/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Elim

@[expose] public section

/-!
The certificate route. An untrusted producer proposes, for every eliminated
quantifier, an output formula. The checker regenerates the exact elimination
and accepts the proposal only if the two are propositionally equivalent by the
sign truth table: after normalizing atoms, each distinct polynomial receives
each of the three signs, the six comparisons are read off the sign, and both
formulas must agree under every assignment. Real trichotomy makes this sound;
dependence between distinct polynomials is never used, so the test can only
under-approximate equivalence. The table has `3^m` rows for `m` distinct
polynomials and is bounded by an explicit replay budget.

Before the table, a proposal's trace rewrites the exact output by checked
exact rules: polynomial normalization with constant folding, scaling a
comparison by a nonzero rational (reversing it if negative), and guard-local
rewrites `p - q = Σ hᵢ*gᵢ` inside a conjunction whose other side contains the
equalities `gᵢ = 0`. The rewritten output, unchanged if the trace is empty, is
accepted without the table when it is the proposal itself.

The reference producer `simplify` removes repeated conjuncts and disjuncts and
folds constants, with an empty trace. The checker does not trust it.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

/-! # The sign truth table -/

/-- Every sign vector of length `k`, with entries `-1`, `0` and `1`. -/
def signVectors : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => (signVectors k).flatMap fun v => [-1 :: v, 0 :: v, 1 :: v]

/-- The sign assigned to `p` by pairing the polynomials `ps` with `v`. -/
def signOf (ps : List ListPoly) (v : List Int) (p : ListPoly) : Int :=
  match (ps.zip v).find? (·.1 == p) with
  | some (_, s) => s
  | none => 0

/-- Truth of a formula when every atom polynomial has the sign `σ p`. -/
def signEval (σ : ListPoly → Int) : Formula → Bool
  | .atom p c => evalCmp c (σ p)
  | .tt => true
  | .ff => false
  | .not p => !signEval σ p
  | .and p q => signEval σ p && signEval σ q
  | .or p q => signEval σ p || signEval σ q

/-- Propositional equivalence of normalized formulas by the sign truth table,
declining when the table exceeds `maxRows`. -/
def signEquiv (φ ψ : Formula) (maxRows : Nat) : Bool :=
  let ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  decide (3 ^ ps.length ≤ maxRows) &&
    (signVectors ps.length).all fun v => signEval (signOf ps v) φ == signEval (signOf ps v) ψ

/-- Disjuncts of a formula. -/
noncomputable def disjuncts : Formula → List Formula
  | .or p q => disjuncts p ++ disjuncts q
  | p => [p]

/-- Conjuncts of a formula. -/
noncomputable def conjuncts : Formula → List Formula
  | .and p q => conjuncts p ++ conjuncts q
  | p => [p]

/-- `disjuncts φ` prepended to `acc`, visiting each node once. -/
def disjunctsOnto : Formula → List Formula → List Formula
  | .or p q, acc => disjunctsOnto p (disjunctsOnto q acc)
  | p, acc => p :: acc

/-- `conjuncts φ` prepended to `acc`, visiting each node once. -/
def conjunctsOnto : Formula → List Formula → List Formula
  | .and p q, acc => conjunctsOnto p (conjunctsOnto q acc)
  | p, acc => p :: acc

theorem disjunctsOnto_eq : ∀ (φ : Formula) (acc : List Formula),
    disjunctsOnto φ acc = disjuncts φ ++ acc
  | .or p q, acc => by
    simp only [disjunctsOnto, disjuncts, disjunctsOnto_eq p, disjunctsOnto_eq q,
      List.append_assoc]
  | .atom .., _ | .tt, _ | .ff, _ | .not _, _ | .and .., _ => rfl

theorem conjunctsOnto_eq : ∀ (φ : Formula) (acc : List Formula),
    conjunctsOnto φ acc = conjuncts φ ++ acc
  | .and p q, acc => by
    simp only [conjunctsOnto, conjuncts, conjunctsOnto_eq p, conjunctsOnto_eq q,
      List.append_assoc]
  | .atom .., _ | .tt, _ | .ff, _ | .not _, _ | .or .., _ => rfl

/-- `disjuncts` in time linear in the formula (`disjuncts_eq_disjunctsImpl`); the
append-based form is quadratic on a left-deep chain. -/
def disjunctsImpl (φ : Formula) : List Formula := disjunctsOnto φ []

/-- `conjuncts` in time linear in the formula (`conjuncts_eq_conjunctsImpl`). -/
def conjunctsImpl (φ : Formula) : List Formula := conjunctsOnto φ []

@[csimp] theorem disjuncts_eq_disjunctsImpl : @disjuncts = @disjunctsImpl := by
  funext φ; simp [disjunctsImpl, disjunctsOnto_eq]

@[csimp] theorem conjuncts_eq_conjunctsImpl : @conjuncts = @conjunctsImpl := by
  funext φ; simp [conjunctsImpl, conjunctsOnto_eq]

/-! # Rewrite traces -/

/-- One checked rewrite of an atom, addressed by a path of child indices
(`0` for the only or left child, `1` for the right child). -/
inductive Step where
  /-- Normalize the atom's polynomial and fold it if constant. -/
  | fold (path : List Nat)
  /-- Replace `p ⋈ 0` by `q ⋈' 0` where `a*p = b*q` with `a, b ≠ 0`; `⋈'` is
  `⋈` reversed when `a*b < 0`. -/
  | scale (path : List Nat) (a b : Int) (q : ListPoly)
  /-- At `path`, a conjunction `G ∧ B`; replace the atom `p ⋈ 0` at `inner`
  within `B` by `q ⋈ 0`, where `p - q = Σ hᵢ*gᵢ` and each `gᵢ = 0` is a
  conjunct of `G`. The pairs are `(gᵢ, hᵢ)`. -/
  | guarded (path inner : List Nat) (gs : List (ListPoly × ListPoly)) (q : ListPoly)
  deriving DecidableEq, Repr

/-- Apply `f` to the subformula at `path`. -/
def modifyAt (f : Formula → Option Formula) : List Nat → Formula → Option Formula
  | [], φ => f φ
  | 0 :: path, .not p => (modifyAt f path p).map .not
  | 0 :: path, .and p q => (modifyAt f path p).map (.and · q)
  | 1 :: path, .and p q => (modifyAt f path q).map (.and p ·)
  | 0 :: path, .or p q => (modifyAt f path p).map (.or · q)
  | 1 :: path, .or p q => (modifyAt f path q).map (.or p ·)
  | _, _ => none

/-- `Σ hᵢ*gᵢ`, summed by balanced merging, so `r` rows of `T` terms in all cost
`O(T log (r + 1))` term visits rather than one pass over the growing sum per row. -/
def combination (gs : List (ListPoly × ListPoly)) : ListPoly :=
  MvPoly.Kernel.mergeRows gs.length (gs.map fun g => ListPoly.mul g.2 g.1)

/-- Scale an atom: see `Step.scale`. -/
def scaleAtom (a b : Int) (q : ListPoly) : Formula → Option Formula
  | .atom p c =>
    if a ≠ 0 ∧ b ≠ 0 ∧ MvPoly.Kernel.normalize (ListPoly.smul a p) = MvPoly.Kernel.normalize (ListPoly.smul b q) then
      some (.atom q (if 0 < a * b then c else negCmp c))
    else none
  | _ => none

/-- Rewrite an atom under guards: see `Step.guarded`. -/
def guardAtom (gs : List (ListPoly × ListPoly)) (q : ListPoly) : Formula → Option Formula
  | .atom p c =>
    if MvPoly.Kernel.normalize (ListPoly.sub p q) = MvPoly.Kernel.normalize (combination gs) then some (.atom q c)
    else none
  | _ => none

/-- Every guard `gᵢ = 0` is a conjunct of `g`. Compiled code indexes the
equations of `g` once (`guardsIn_eq_guardsInImpl`). -/
noncomputable def guardsIn (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  gs.all fun h => (conjuncts g).any fun c => c == .atom h.1 .eq

/-- Add the polynomial of an equation to `s`. -/
def insertEq (s : Std.HashSet ListPoly) : Formula → Std.HashSet ListPoly
  | .atom p .eq => s.insert p
  | _ => s

theorem contains_foldl_insertEq (p : ListPoly) :
    ∀ (cs : List Formula) (s : Std.HashSet ListPoly),
      (cs.foldl insertEq s).contains p = (s.contains p || cs.any fun c => c == .atom p .eq)
  | [], s => by simp
  | c :: cs, s => by
    rw [List.foldl_cons, contains_foldl_insertEq p cs, List.any_cons]
    cases c with
    | atom q cmp =>
      apply Bool.eq_iff_iff.mpr
      by_cases hq : q = p <;> cases cmp <;> simp [insertEq, hq, Std.HashSet.contains_insert]
    | _ => apply Bool.eq_iff_iff.mpr; simp [insertEq]

/-- `guardsIn` for at most two guards: the specification body. -/
def guardsInShort (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  gs.all fun h => (conjuncts g).any fun c => c == .atom h.1 .eq

/-- `guardsIn` with one hash-set lookup per guard. -/
def guardsInImpl (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  if (gs.drop 2).isEmpty then guardsInShort gs g
  else
    let eqs := (conjuncts g).foldl insertEq ∅
    gs.all fun h => eqs.contains h.1

@[csimp] theorem guardsIn_eq_guardsInImpl : @guardsIn = @guardsInImpl := by
  funext gs g
  unfold guardsInImpl
  split
  · rfl
  · simp only [guardsIn, contains_foldl_insertEq, Std.HashSet.contains_empty, Bool.false_or]

/-- Apply one step. -/
def Step.apply : Step → Formula → Option Formula
  | .fold path => modifyAt (fun
      | .atom p c => some (mkAtom (MvPoly.Kernel.normalize p) c)
      | _ => none) path
  | .scale path a b q => modifyAt (scaleAtom a b q) path
  | .guarded path inner gs q => modifyAt (fun
      | .and g body =>
        if guardsIn gs g then
          (modifyAt (guardAtom gs q) inner body).map (.and g ·)
        else none
      | _ => none) path

/-- Terms in a step's witness polynomials. -/
def Step.size : Step → Nat
  | .fold _ => 0
  | .scale _ _ _ q => q.length
  | .guarded _ _ gs q => q.length + (gs.map fun g => g.1.length + g.2.length).sum

/-- Within the node and term budgets. -/
def fits (budget : Budget) (φ : Formula) : Bool :=
  decide (Formula.nodeCount φ ≤ budget.maxNodes) && decide (Formula.termCount φ ≤ budget.maxTerms)

/-- Apply a trace in order. Each step's witnesses and each intermediate formula
must fit the budget. -/
def applyTrace (budget : Budget) : List Step → Formula → Option Formula
  | [], φ => some φ
  | s :: ss, φ =>
    if s.size ≤ budget.maxTerms then
      match s.apply φ with
      | some ψ => if fits budget ψ then applyTrace budget ss ψ else none
      | none => none
    else none

/-- A proposed elimination output with the trace rewriting the exact output
towards it. -/
structure Proposal where
  output : Formula
  trace : List Step := []
  deriving DecidableEq, Repr

/-! # Checkers -/

namespace Kernel

/-- Accept the proposal `p` as the elimination of the last coordinate of `φ`
(arity `n + 1`) under `q`, when its output has arity `n`, is within the node
and term budgets, and is the exact output rewritten by its trace, or
sign-equivalent to it. -/
def checkElim (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal) (budget : Budget := {})
    (maxRows : Nat := 100000) : Bool :=
  match elimQuant q n φ budget with
  | .success χ =>
    match applyTrace budget p.trace χ with
    | some χ =>
      let ψ := p.output
      decide (ψ.Valid n) && fits budget ψ && decide (p.trace.length ≤ budget.maxSteps) &&
        (ψ == χ ||
          signEquiv (Formula.normalizeAtoms χ) (Formula.normalizeAtoms ψ) maxRows)
    | none => false
  | .declined _ => false

/-- Check a certificate for the prefix `qs` over the free arity `n`: one
proposed output per quantifier, in prefix order (the outermost quantifier's
output first). Returns the outermost output. -/
def checkPrefix (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Formula :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then some φ else none
  | q :: qs, p :: rest =>
    match checkPrefix (n + 1) qs φ rest budget maxRows with
    | some χ => if checkElim q n χ p budget maxRows then some p.output else none
    | none => none
  | _, _ => none

/-- Why `checkElim q n χ p` rejects the proposal `p`, assuming it does. -/
def rejection (q : Quantifier) (n : Nat) (χ : Formula) (p : Proposal) (budget : Budget)
    (maxRows : Nat) : Reason :=
  if !(decide (p.output.Valid n) && fits budget p.output &&
      decide (p.trace.length ≤ budget.maxSteps)) then .certificateRejected else
  match elimQuant q n χ budget with
  | .declined r => r
  | .success χ' =>
    match applyTrace budget p.trace χ' with
    | none => .certificateRejected
    | some χ' =>
      let ψ := p.output
      let ps := dedup (Formula.polys (Formula.normalizeAtoms χ') ++
        Formula.polys (Formula.normalizeAtoms ψ))
      if decide (maxRows < 3 ^ ps.length) then .replayBudget else .certificateRejected

/-- `checkPrefix`, innermost first, stopping at the first failing step with its
coordinate and reason. -/
def checkSteps (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) : Except (Nat × Reason) Formula :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then .ok φ else .error (n, .malformed)
  | q :: qs, p :: rest =>
    match checkSteps (n + 1) qs φ rest budget maxRows with
    | .error e => .error e
    | .ok χ =>
      if checkElim q n χ p budget maxRows then .ok p.output
      else .error (n, rejection q n χ p budget maxRows)
  | _, _ => .error (n, .certificateRejected)

/-- Why `checkPrefix` rejects a certificate: the first failing step, innermost
first, as its coordinate and reason. `replayBudget` means the sign table
exceeds `maxRows`; `certificateRejected` means the proposal disagrees with the
exact output on some sign assignment or its trace does not apply. The steps are
checked in one innermost-first pass; the failing step's elimination and trace are
then replayed once more for the reason. A diagnostic only; nothing is proved about
it. -/
def failure (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option (Nat × Reason) :=
  match checkSteps n qs φ cert budget maxRows with
  | .ok _ => none
  | .error e => some e

/-- Decide a sentence from a certificate. -/
def decideCert (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Bool :=
  (checkPrefix 0 qs φ cert budget maxRows).map evalClosed

end Kernel

/-- `signEquiv`, running `tick` before each row of the sign table. -/
def signEquivM {m : Type → Type} [Monad m] (tick : m Unit) (φ ψ : Formula) (maxRows : Nat) :
    m Bool :=
  let ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  if decide (3 ^ ps.length ≤ maxRows) then
    (signVectors ps.length).allM fun v => do
      tick
      pure (signEval (signOf ps v) φ == signEval (signOf ps v) ψ)
  else pure false

theorem signEquivM_id (φ ψ : Formula) (maxRows : Nat) :
    Id.run (signEquivM (pure ()) φ ψ maxRows) = signEquiv φ ψ maxRows := by
  unfold signEquivM signEquiv
  simp only [pure_bind, List.allM_pure]
  split
  · simp_all
  · simp_all only [Bool.false_and]
    rfl

/-- `Kernel.checkElim`, running `tick` before each test point of the
re-elimination and each row of the sign table. -/
def checkElimM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (n : Nat)
    (φ : Formula) (p : Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) : m Bool := do
  match ← elimQuantM tick q n φ budget with
  | .success χ =>
    match applyTrace budget p.trace χ with
    | some χ =>
      let ψ := p.output
      if decide (ψ.Valid n) && fits budget ψ && decide (p.trace.length ≤ budget.maxSteps) then
        if ψ == χ then pure true
        else signEquivM tick (Formula.normalizeAtoms χ) (Formula.normalizeAtoms ψ) maxRows
      else pure false
    | none => pure false
  | .declined _ => pure false

theorem checkElimM_id (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal) (budget : Budget)
    (maxRows : Nat) :
    Id.run (checkElimM (pure ()) q n φ p budget maxRows) =
      Kernel.checkElim q n φ p budget maxRows := by
  simp only [checkElimM, Kernel.checkElim, Id.run_bind, elimQuantM_id]
  split
  · split
    · split <;> rename_i h
      · simp only [h, Bool.true_and]
        split <;> rename_i h'
        · simp [h']
        · simp only [h', Bool.false_or]
          exact signEquivM_id _ _ _
      · simp only [Bool.not_eq_true] at h
        simp [h]
    · rfl
  · rfl

/-- `Kernel.checkPrefix`, running `tick` before each step's check. -/
def checkPrefixM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (cert : List Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option Formula) :=
  match qs, cert with
  | [], [] => pure (if decide (φ.Valid n) then some φ else none)
  | q :: qs, p :: rest => do
    match ← checkPrefixM tick (n + 1) qs φ rest budget maxRows with
    | some χ =>
      tick
      pure (if ← checkElimM tick q n χ p budget maxRows then some p.output else none)
    | none => pure none
  | [], _ :: _ | _ :: _, [] => pure none

theorem checkPrefixM_id (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) :
    Id.run (checkPrefixM (pure ()) n qs φ cert budget maxRows) =
      Kernel.checkPrefix n qs φ cert budget maxRows := by
  induction qs generalizing n cert with
  | nil => cases cert <;> rfl
  | cons q qs ih =>
    cases cert with
    | nil => rfl
    | cons p rest =>
      simp only [checkPrefixM, Kernel.checkPrefix, Id.run_bind, ih]
      split
      · simp only [pure_bind, Id.run_bind, checkElimM_id]
        rfl
      · rfl

/-- `Kernel.decideCert`, running `tick` before each step's check. -/
def decideCertM {m : Type → Type} [Monad m] (tick : m Unit) (qs : List Quantifier)
    (φ : Formula) (cert : List Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option Bool) := do
  return (← checkPrefixM tick 0 qs φ cert budget maxRows).map Kernel.evalClosed

theorem decideCertM_id (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) :
    Id.run (decideCertM (pure ()) qs φ cert budget maxRows) =
      Kernel.decideCert qs φ cert budget maxRows := by
  simp only [decideCertM, Kernel.decideCert, Id.run_bind, checkPrefixM_id]
  rfl

/-! # The reference producer -/

/-- Remove repeated conjuncts and disjuncts, folding constants. -/
partial def simplify (φ : Formula) : Formula :=
  match φ with
  | .or .. => mkOrList (Formula.dedup ((disjuncts φ).map simplify)).reverse
  | .and .. =>
    (Formula.dedup ((conjuncts φ).map simplify)).reverse.foldr mkAnd .tt
  | .not p => mkNot (simplify p)
  | p => p

/-- Produce a certificate for the prefix `qs` in prefix order, running `tick`
before each elimination and each replay check: eliminate innermost first,
simplifying each output, and keep the exact output when the simplification
would exceed the replay budget. Returns `none` when an elimination declines. -/
def produceM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option (List Proposal)) :=
  match qs with
  | [] => pure (some [])
  | q :: qs => do
    match ← produceM tick (n + 1) qs φ budget maxRows with
    | none => pure none
    | some cert =>
      let inner := (cert.head?.map (·.output)).getD φ
      tick
      match ← elimQuantM tick q n inner budget with
      | .success χ =>
        let ψ := simplify χ
        tick
        let ψ := if ← checkElimM tick q n inner { output := ψ } budget maxRows then ψ else χ
        pure (some ({ output := ψ } :: cert))
      | .declined _ => pure none

/-- Produce a certificate for the prefix `qs` in prefix order: eliminate
innermost first, simplifying each output, and keep the exact output when the
simplification would exceed the replay budget. Returns `none` when an
elimination declines. -/
def produce (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (maxRows : Nat := 100000) : Option (List Proposal) :=
  Id.run (produceM (pure ()) n qs φ budget maxRows)

end Hex.VirtualSubst
