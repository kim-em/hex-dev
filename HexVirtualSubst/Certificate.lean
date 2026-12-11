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

The reference producer `simplify` removes repeated conjuncts and disjuncts and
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
under `q`, when it has arity `n` and is sign-equivalent to the exact output. -/
def checkElim (q : Quantifier) (n : Nat) (φ ψ : Formula) (budget : Budget := {})
    (maxRows : Nat := 100000) : Bool :=
  match elimQuant q n φ budget with
  | .success χ =>
    decide (ψ.Valid n) &&
      signEquiv (Formula.normalizeAtoms χ) (Formula.normalizeAtoms ψ) maxRows
  | .declined _ => false

/-- Check a certificate for the prefix `qs` over the free arity `n`: one
proposed output per quantifier, innermost first. Returns the final output. -/
def checkPrefix (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Formula)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Formula :=
  match qs with
  | [] => if cert.isEmpty && decide (φ.Valid n) then some φ else none
  | q :: qs =>
    match cert.reverse with
    | [] => none
    | ψ :: rest =>
      match checkPrefix (n + 1) qs φ rest.reverse budget maxRows with
      | some χ => if checkElim q n χ ψ budget maxRows then some ψ else none
      | none => none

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

/-- Produce a certificate for the prefix `qs`: eliminate innermost first,
simplifying each output. Returns `none` when an elimination declines. -/
def produce (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget := {}) :
    Option (List Formula) :=
  match qs with
  | [] => some []
  | q :: qs =>
    match produce (n + 1) qs φ budget with
    | none => none
    | some cert =>
      let inner := cert.getLast?.getD φ
      match Kernel.elimQuant q n inner budget with
      | .success χ => some (cert ++ [simplify χ])
      | .declined _ => none

end Hex.VirtualSubst
