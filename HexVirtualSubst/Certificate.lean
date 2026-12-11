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

The unchanged exact output is always accepted without the table. The
reference producer `simplify` removes repeated conjuncts and disjuncts and
folds constants. The checker does not trust it.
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

/-! # Checkers -/

namespace Kernel

/-- Accept `ψ` as the elimination of the last coordinate of `φ` (arity `n + 1`)
under `q`, when it has arity `n`, is within the node and term budgets, and is
the exact output or sign-equivalent to it. -/
def checkElim (q : Quantifier) (n : Nat) (φ ψ : Formula) (budget : Budget := {})
    (maxRows : Nat := 100000) : Bool :=
  match elimQuant q n φ budget with
  | .success χ =>
    decide (ψ.Valid n) && decide (Formula.nodeCount ψ ≤ budget.maxNodes) &&
      decide (Formula.termCount ψ ≤ budget.maxTerms) &&
      (decide (ψ = χ) ||
        signEquiv (Formula.normalizeAtoms χ) (Formula.normalizeAtoms ψ) maxRows)
  | .declined _ => false

/-- Check a certificate for the prefix `qs` over the free arity `n`: one
proposed output per quantifier, in prefix order (the outermost quantifier's
output first). Returns the outermost output. -/
def checkPrefix (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Formula)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Formula :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then some φ else none
  | q :: qs, ψ :: rest =>
    match checkPrefix (n + 1) qs φ rest budget maxRows with
    | some χ => if checkElim q n χ ψ budget maxRows then some ψ else none
    | none => none
  | _, _ => none

/-- Why `checkPrefix` rejects a certificate: the first failing step, innermost
first, as its coordinate and reason. `replayBudget` means the sign table
exceeds `maxRows`; `certificateRejected` means the proposal disagrees with the
exact output on some sign assignment. A diagnostic only; nothing is proved
about it. -/
def failure (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Formula)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option (Nat × Reason) :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then none else some (n, .malformed)
  | q :: qs, ψ :: rest =>
    match checkPrefix (n + 1) qs φ rest budget maxRows with
    | none => failure (n + 1) qs φ rest budget maxRows
    | some χ =>
      if checkElim q n χ ψ budget maxRows then none else
      match elimQuant q n χ budget with
      | .declined r => some (n, r)
      | .success χ' =>
        let ps := dedup (Formula.polys (Formula.normalizeAtoms χ') ++
          Formula.polys (Formula.normalizeAtoms ψ))
        if decide (ψ.Valid n) && decide (maxRows < 3 ^ ps.length) then some (n, .replayBudget)
        else some (n, .certificateRejected)
  | _, _ => some (n, .certificateRejected)

/-- Decide a sentence from a certificate. -/
def decideCert (qs : List Quantifier) (φ : Formula) (cert : List Formula)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Bool :=
  (checkPrefix 0 qs φ cert budget maxRows).map evalClosed

end Kernel

/-! # The reference producer -/

/-- Disjuncts of a formula. -/
def disjuncts : Formula → List Formula
  | .or p q => disjuncts p ++ disjuncts q
  | p => [p]

/-- Conjuncts of a formula. -/
def conjuncts : Formula → List Formula
  | .and p q => conjuncts p ++ conjuncts q
  | p => [p]

/-- Remove repeated conjuncts and disjuncts, folding constants. -/
partial def simplify (φ : Formula) : Formula :=
  match φ with
  | .or .. => mkOrList (dedup ((disjuncts φ).map simplify)).reverse
  | .and .. =>
    (dedup ((conjuncts φ).map simplify)).reverse.foldr mkAnd .tt
  | .not p => mkNot (simplify p)
  | p => p

/-- Produce a certificate for the prefix `qs` in prefix order: eliminate
innermost first, simplifying each output, and keep the exact output when the
simplification would exceed the replay budget. Returns `none` when an
elimination declines. -/
def produce (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (maxRows : Nat := 100000) : Option (List Formula) :=
  match qs with
  | [] => some []
  | q :: qs =>
    match produce (n + 1) qs φ budget maxRows with
    | none => none
    | some cert =>
      let inner := cert.head?.getD φ
      match Kernel.elimQuant q n inner budget with
      | .success χ =>
        let ψ := simplify χ
        let ψ := if Kernel.checkElim q n inner ψ budget maxRows then ψ else χ
        some (ψ :: cert)
      | .declined _ => none

end Hex.VirtualSubst
