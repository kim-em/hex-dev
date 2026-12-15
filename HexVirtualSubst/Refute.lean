/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Certificate

@[expose] public section

/-!
Refutation certificates. `Kernel.checkRefute n φ r` accepts when `r` refutes
`φ` at every point of arity `n + 1`, so that no value of the last coordinate
satisfies `φ` at any parameter valuation.

The checker works on a list of conjuncts in negation normal form (negations
absorbed into comparisons). A refutation either

- eliminates the last coordinate exactly and refutes the output (`elim`),
- splits a disjunctive conjunct and refutes both cases (`branch`), or
- closes the branch with a leaf rule on a chosen subset of the conjuncts:
  a `false` conjunct, a failing constant comparison, two comparisons of the same normalized polynomial that
  no sign satisfies, or a linear combination
  `Σ λᵢ*pᵢ + Σ μⱼ*eⱼ + Σ sₖ²` that is a constant contradicting the premises
  `pᵢ ≥ 0` or `pᵢ > 0` (`λᵢ ≥ 0` constants, strictness needing a strict premise
  with a positive multiplier) and `eⱼ = 0` (`μⱼ` arbitrary polynomials).

Using only some conjuncts is the projection weakening; a `≠` premise is not
usable by the linear rule. Each branch must close: an unfinished branch
rejects the certificate.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

/-- Negation normal form; `pos = false` negates. -/
def nnf : Bool → Formula → Formula
  | true, .atom p c => .atom p c
  | false, .atom p c => .atom p c.complement
  | true, .tt | false, .ff => .tt
  | true, .ff | false, .tt => .ff
  | pos, .not p => nnf (!pos) p
  | true, .and p q => .and (nnf true p) (nnf true q)
  | false, .and p q => .or (nnf false p) (nnf false q)
  | true, .or p q => .or (nnf true p) (nnf true q)
  | false, .or p q => .and (nnf false p) (nnf false q)

/-- Flatten conjunctions in a list of conjuncts. -/
def expand (cs : List Formula) : List Formula := cs.flatMap conjuncts

/-- The conjunction of a list. -/
def conj : List Formula → Formula
  | [] => .tt
  | c :: cs => .and c (conj cs)

/-- A leaf rule. Indices address the current conjunct list. -/
inductive Leaf where
  /-- Conjunct `i` is `false`. -/
  | absurd (i : Nat)
  /-- Conjunct `i` compares a constant polynomial, and the comparison fails. -/
  | constant (i : Nat)
  /-- Conjuncts `i` and `j` compare the same normalized polynomial, and no
  sign satisfies both comparisons. -/
  | clash (i j : Nat)
  /-- `Σ λᵢ*pᵢ + Σ μⱼ*eⱼ + Σ sₖ²` is a contradictory constant. `ineqs` pairs
  inequality conjuncts with multipliers `λᵢ`, `eqs` pairs equality conjuncts
  with polynomial multipliers `μⱼ`, and `squares` lists the `sₖ`. -/
  | combine (ineqs : List (Nat × Nat)) (eqs : List (Nat × ListPoly)) (squares : List ListPoly)
  deriving DecidableEq, Repr

/-- A refutation of a conjunct list. -/
inductive Refutation where
  | leaf (rule : Leaf)
  /-- Conjunct `i` is a disjunction; refute each case. -/
  | branch (i : Nat) (left right : Refutation)
  /-- Eliminate the last coordinate from the conjunction and refute the output. -/
  | elim (rest : Refutation)
  deriving Repr

/-- An inequality premise `p ≥ 0` (`strict = false`) or `p > 0`. -/
def inequality : Formula → Option (ListPoly × Bool)
  | .atom p .ge => some (p, false)
  | .atom p .gt => some (p, true)
  | .atom p .le => some (ListPoly.neg p, false)
  | .atom p .lt => some (ListPoly.neg p, true)
  | _ => none

/-- An equality premise `p = 0`. -/
def equality : Formula → Option ListPoly
  | .atom p .eq => some p
  | _ => none

/-- The inequality part of a combination: its sum, and whether some strict
premise has a positive multiplier. -/
def inequalitySum (cs : List Formula) : List (Nat × Nat) → Option (ListPoly × Bool)
  | [] => some ([], false)
  | (i, k) :: rest =>
    match cs[i]?.bind inequality, inequalitySum cs rest with
    | some (p, strict), some (s, st) =>
      some (ListPoly.add (ListPoly.smul k p) s, st || (strict && decide (0 < k)))
    | _, _ => none

/-- The equality part of a combination. -/
def equalitySum (cs : List Formula) : List (Nat × ListPoly) → Option ListPoly
  | [] => some []
  | (j, μ) :: rest =>
    match cs[j]?.bind equality, equalitySum cs rest with
    | some e, some s => some (ListPoly.add (ListPoly.mul μ e) s)
    | _, _ => none

/-- `Σ sₖ²`. -/
def squareSum (ss : List ListPoly) : ListPoly :=
  ss.foldr (fun s acc => ListPoly.add (ListPoly.mul s s) acc) []

/-- Check a leaf rule against a conjunct list. -/
def Leaf.check (cs : List Formula) : Leaf → Bool
  | .absurd i =>
    match cs[i]? with
    | some .ff => true
    | _ => false
  | .constant i =>
    match cs[i]? with
    | some (.atom p c) =>
      match constVal? (MvPoly.Kernel.normalize p) with
      | some v => !evalCmp c v
      | none => false
    | _ => false
  | .clash i j =>
    match cs[i]?, cs[j]? with
    | some (.atom p c), some (.atom q d) =>
      decide (MvPoly.Kernel.normalize p = MvPoly.Kernel.normalize q) &&
        [-1, 0, 1].all fun s => !(evalCmp c s && evalCmp d s)
    | _, _ => false
  | .combine ineqs eqs squares =>
    match inequalitySum cs ineqs, equalitySum cs eqs with
    | some (s, strict), some e =>
      match constVal? (MvPoly.Kernel.normalize (ListPoly.add s (ListPoly.add e
        (squareSum squares)))) with
      | some v => decide (v < 0) || (strict && decide (v ≤ 0))
      | none => false
    | _, _ => false

namespace Kernel

/-- Check a refutation of the conjunct list `cs` of arity `n`. -/
def refute (budget : Budget) : (n : Nat) → List Formula → Refutation → Bool
  | _, cs, .leaf rule => rule.check cs
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) =>
      refute budget n (expand (cs.set i p)) left && refute budget n (expand (cs.set i q)) right
    | _ => false
  | 0, _, .elim _ => false
  | n + 1, cs, .elim rest =>
    match elim n (conj cs) budget with
    | .success χ => refute budget n (expand [nnf true χ]) rest
    | .declined _ => false

/-- Accept `r` as a refutation of `∃ x, φ` (arity `n + 1`, `x` the last
coordinate) at every valuation of the first `n` coordinates. -/
def checkRefute (n : Nat) (φ : Formula) (r : Refutation) (budget : Budget := {}) : Bool :=
  decide (φ.Valid (n + 1)) && refute budget (n + 1) (expand [nnf true φ]) r

/-- Accept `r` as a proof of the universal closure of the matrix `φ` of arity
`n`, by refuting its negation. -/
def proveForall (n : Nat) (φ : Formula) (r : Refutation) (budget : Budget := {}) : Bool :=
  decide (φ.Valid n) && refute budget n (expand [nnf false φ]) r

/-- Prove a universal sentence by refuting the negation of its matrix. -/
def refuteSentence (qs : List Quantifier) (φ : Formula) (r : Refutation) (budget : Budget := {}) :
    Bool :=
  qs.all (· == .forallReal) && proveForall qs.length φ r budget

end Kernel

/-- `Kernel.refute`, running `tick` before each elimination. -/
def refuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    (n : Nat) → List Formula → Refutation → m Bool
  | _, cs, .leaf rule => pure (rule.check cs)
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) => do
      tick
      if ← refuteM tick budget n (expand (cs.set i p)) left then
        refuteM tick budget n (expand (cs.set i q)) right
      else pure false
    | _ => pure false
  | 0, _, .elim _ => pure false
  | n + 1, cs, .elim rest => do
    tick
    match ← elimQuantM tick .existsReal n (conj cs) budget with
    | .success χ => refuteM tick budget n (expand [nnf true χ]) rest
    | .declined _ => pure false

theorem refuteM_id (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) :
    Id.run (refuteM (pure ()) budget n cs r) = Kernel.refute budget n cs r := by
  induction r generalizing n cs with
  | leaf rule => rfl
  | branch i left right ihl ihr =>
    simp only [refuteM, Kernel.refute]
    split
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · rfl
  | elim rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h := elimQuantM_id .existsReal n (conj cs) budget
      simp only [Kernel.elimQuant] at h
      simp only [refuteM, Kernel.refute, pure_bind, Id.run_bind, h]
      split <;> simp [ih]

/-- `Kernel.refuteSentence`, running `tick` before each elimination. -/
def refuteSentenceM {m : Type → Type} [Monad m] (tick : m Unit) (qs : List Quantifier)
    (φ : Formula) (r : Refutation) (budget : Budget := {}) : m Bool :=
  if qs.all (· == .forallReal) && decide (φ.Valid qs.length) then
    refuteM tick budget qs.length (expand [nnf false φ]) r
  else pure false

theorem refuteSentenceM_id (qs : List Quantifier) (φ : Formula) (r : Refutation)
    (budget : Budget) :
    Id.run (refuteSentenceM (pure ()) qs φ r budget) = Kernel.refuteSentence qs φ r budget := by
  unfold refuteSentenceM Kernel.refuteSentence Kernel.proveForall
  split <;> rename_i h
  · simp only [Bool.and_eq_true] at h
    simp [h.1, h.2, refuteM_id]
  · simp only [Bool.and_eq_true, not_and] at h
    cases hq : qs.all (· == .forallReal)
    · rfl
    · simp [hq] at h ⊢
      simp [h]

/-! # The reference producer -/

/-- The first conjunct that is `false` or a constant comparison that fails. -/
def closedLeaf (cs : List Formula) : Option Leaf :=
  let rec go : Nat → List Formula → Option Leaf
    | _, [] => none
    | i, c :: rest =>
      if c matches .ff then some (.absurd i)
      else if (Leaf.constant i).check cs then some (.constant i)
      else go (i + 1) rest
  go 0 cs

/-- The first disjunctive conjunct. -/
def firstOr (cs : List Formula) : Option Nat :=
  cs.findIdx? fun | .or .. => true | _ => false

/-- Produce a refutation by eliminating every coordinate, innermost first, and
then splitting disjunctions until each closed branch is contradictory, with the
remaining work. Every node costs one unit of `work`, shared between the two
cases of a split. Runs `tick` before each elimination. Returns `none` when an
elimination declines, a closed branch is satisfiable, or the work runs out. -/
partial def produceRefuteAuxM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget)
    (n : Nat) (cs : List Formula) (work : Nat) : m (Option (Refutation × Nat)) :=
  if work = 0 then pure none else do
  let work := work - 1
  match closedLeaf cs with
  | some r => pure (some (.leaf r, work))
  | none =>
    match n with
    | k + 1 =>
      tick
      match ← elimQuantM tick .existsReal k (conj cs) budget with
      | .success χ =>
        return (← produceRefuteAuxM tick budget k (expand [nnf true χ]) work).map
          fun (r, w) => (.elim r, w)
      | .declined _ => pure none
    | 0 =>
      match firstOr cs with
      | some i =>
        match cs[i]? with
        | some (.or p q) =>
          tick
          let some (l, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i p)) work
            | pure none
          let some (r, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i q)) work
            | pure none
          return some (.branch i l r, work)
        | _ => pure none
      | none => pure none

/-- `produceRefuteAuxM` without interruption points. -/
def produceRefuteAux (budget : Budget) (n : Nat) (cs : List Formula) (work : Nat) :
    Option (Refutation × Nat) :=
  Id.run (produceRefuteAuxM (pure ()) budget n cs work)

/-- `produceRefuteAuxM` without the remaining work. -/
def produceRefuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget := {}) (n : Nat)
    (cs : List Formula) (work : Nat := 100000) : m (Option Refutation) := do
  return (← produceRefuteAuxM tick budget n cs work).map (·.1)

/-- `produceRefuteAux` without the remaining work. -/
def produceRefute (budget : Budget := {}) (n : Nat) (cs : List Formula) (work : Nat := 100000) :
    Option Refutation :=
  (produceRefuteAux budget n cs work).map (·.1)

end Hex.VirtualSubst
