/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory
public meta import HexVirtualSubstTheory

public meta section

/-!
Coverage of quadratic virtual substitution over a corpus of closed sentences
(`scripts/bench/virtual_subst_coverage.py`).

The tactic `vs_coverage i s p` takes a closed proposition `p` over `ℝ`, reifies
it by the shared reifier, and runs analysis `s` of the compiled prenex
eliminator on its prefix and matrix under the default budget:

* `base`: the outcome in the reified variable order, and for a success the
  truth value of the ground answer;
* `any_order`: whether some order of a prefix of one block of equal
  quantifiers succeeds (every permutation of up to `maxPerm` coordinates);
* `greedy`: whether the greedy order succeeds, which eliminates at each step a
  coordinate of least degree among those the block lets it move innermost, and
  for a refusal the refused coordinate's degree, whether only even powers of
  it occur, and whether the existential form of the step has a top-level
  equational conjunct of degree one or two in it;
* `smallest`: the order that eliminates at each step the coordinate of the
  innermost block whose elimination is smallest.

It logs one JSON line per analysis and closes the goal `True`. No proof is
built; the eliminator is the executable one the kernel replays.
-/

open Lean Elab Meta Hex Hex.RealFormula Hex.VirtualSubst

namespace Hex.VirtualSubst.Coverage

/-- Coordinate `j` of the result is coordinate `σ[j]` of the input. -/
def permute (σ : List Nat) : Formula → Formula
  | .atom p c => .atom (p.map fun (e, k) => (σ.map (e.getD · 0), k)) c
  | .tt => .tt | .ff => .ff
  | .not p => .not (permute σ p)
  | .and p q => .and (permute σ p) (permute σ q)
  | .or p q => .or (permute σ p) (permute σ q)
  | .iff p q => .iff (permute σ p) (permute σ q)

/-- Negation pushed to the atoms. -/
def flip : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le

def nnf : Bool → Formula → Formula
  | false, φ@(.atom ..) => φ
  | true, .atom p c => .atom p (flip c)
  | false, .tt => .tt | true, .tt => .ff
  | false, .ff => .ff | true, .ff => .tt
  | b, .not p => nnf (!b) p
  | false, .and p q => .and (nnf false p) (nnf false q)
  | true, .and p q => .or (nnf true p) (nnf true q)
  | false, .or p q => .or (nnf false p) (nnf false q)
  | true, .or p q => .and (nnf true p) (nnf true q)
  | false, .iff p q => .and (.or (nnf true p) (nnf false q)) (.or (nnf true q) (nnf false p))
  | true, .iff p q => .or (.and (nnf false p) (nnf true q)) (.and (nnf false q) (nnf true p))

def conjuncts : Formula → List Formula
  | .and p q => conjuncts p ++ conjuncts q
  | φ => [φ]

/-- Every exponent of coordinate `k` is even. -/
def evenIn (k : Nat) : Formula → Bool
  | .atom p _ => p.all fun (e, _) => e.getD k 0 % 2 == 0
  | .tt | .ff => true
  | .not p => evenIn k p
  | .and p q | .or p q | .iff p q => evenIn k p && evenIn k q

/-- Eliminate the innermost coordinate of arity `m + 1`. -/
def step (q : Quantifier) (m : Nat) (φ : Formula) : ElimResult Formula :=
  Kernel.elimQuant q m φ {}

/-- The permutation exchanging coordinates `k` and `m` of `n`. -/
def swap (n k m : Nat) : List Nat :=
  (List.range n).map fun j => if j == m then k else if j == k then m else j

/-- A strategy eliminates the innermost coordinate `m`, after moving one of the
candidate coordinates `cands` (the innermost block) there. It returns the
result and the permuted input. -/
abbrev Pick := Quantifier → Nat → List Nat → Formula → ElimResult Formula × Formula

/-- Run a strategy to the end: the closed answer, or the refused step with the
quantifiers left. -/
partial def runPick (pick : Pick) (qs : List Quantifier) (φ : Formula) :
    Except (List Quantifier × Formula × Reason) Formula :=
  match qs.reverse with
  | [] => .ok φ
  | q :: _ =>
    let m := qs.length - 1
    let blockLen := (qs.reverse.takeWhile (· == q)).length
    let cands := (List.range blockLen).map (qs.length - blockLen + ·)
    match pick q m cands φ with
    | (.success ψ, _) => runPick pick qs.dropLast ψ
    | (.declined r, φ') => .error (qs, φ', r)

/-- Least degree in the eliminated coordinate. -/
def greedyPick : Pick := fun q m cands φ =>
  let best := cands.foldl (fun b k =>
    if Formula.lastDegree k φ < Formula.lastDegree b φ then k else b) m
  let φ' := permute (swap (m + 1) best m) φ
  (step q m φ', φ')

/-- The successful candidate of least output size, else the greedy refusal. -/
def smallestPick : Pick := fun q m cands φ =>
  let tries := cands.filterMap fun k =>
    let φ' := permute (swap (m + 1) k m) φ
    match step q m φ' with
    | .success ψ => some (ψ, φ')
    | .declined _ => none
  match tries with
  | [] => greedyPick q m cands φ
  | t :: ts =>
    let (ψ, φ') := ts.foldl (fun b t =>
      if Formula.nodeCount t.1 < Formula.nodeCount b.1 then t else b) t
    (.success ψ, φ')

/-- The greedy order. -/
def greedy (qs : List Quantifier) (φ : Formula) : Option (List Quantifier × Formula × Reason) :=
  match runPick greedyPick qs φ with
  | .ok _ => none
  | .error e => some e

/-- Permutations of a list. -/
partial def perms : List Nat → List (List Nat)
  | [] => [[]]
  | l => l.flatMap fun x => (perms (l.erase x)).map (x :: ·)

def maxPerm : Nat := 6

/-- Some order of each quantifier block succeeds. Only a prefix of one block is
searched; `none` when the prefix alternates or is too long. -/
def anyOrder (qs : List Quantifier) (φ : Formula) : Option Bool :=
  match qs with
  | [] => some true
  | q :: _ =>
    if !qs.all (· == q) || qs.length > maxPerm then none
    else some <| (perms (List.range qs.length)).any fun σ =>
      Kernel.qe 0 qs (permute σ φ) {} matches .success _

def reasonJson : Reason → Json
  | .degreeExceeded k d b => Json.mkObj [("reason", "degreeExceeded"), ("coordinate", toJson k),
      ("degree", toJson d), ("bound", toJson b)]
  | r => Json.mkObj [("reason", toString (repr r))]

/-- The refused step's shape. -/
def blockJson (qs : List Quantifier) (φ : Formula) (r : Reason) : Json :=
  let m := qs.length - 1
  let q := qs.getLast?.getD .existsReal
  let ex := nnf (q == .forallReal) φ
  let eqDeg := (conjuncts ex).filterMap fun
    | .atom p .eq => some (ListPoly.lastDegree m p)
    | _ => none
  Json.mkObj [("left", toJson qs.length), ("step", reasonJson r),
    ("even", toJson (evenIn m φ)),
    ("eq_linear", toJson (eqDeg.any (· == 1))),
    ("eq_quadratic", toJson (eqDeg.any (· == 2))),
    ("degree", toJson (Formula.lastDegree m φ))]

/-- The largest exponent in a list-form formula, walked at constant native stack. -/
def maxExponent (φ : Formula) : Nat :=
  Formula.walk (fun m ψ => match ψ with
    | .atom p _ => p.foldl (fun m t => max m (t.1.foldl max 0)) m
    | _ => m) 0 [φ]

#guard maxExponent (.atom [([3], 1), ([0], -2)] .eq) == 3
#guard maxExponent .tt == 0
-- The largest exponent of any coordinate, under negation and the binary connectives.
#guard maxExponent (.or (.not (.atom [([2, 5], 1)] .lt)) (.and .ff (.atom [([4, 1], 1)] .gt))) == 5
#guard maxExponent (.iff (.atom [([1], 1)] .eq) (.atom [([0, 6], 1)] .lt)) == 6

def outcomeJson : Kernel.Outcome → Json
  | .success ψ => Json.mkObj [("outcome", "success"), ("closed", toJson (Kernel.evalClosed ψ))]
  | .residual pre ψ r => Json.mkObj [("outcome", "residual"), ("left", toJson pre.length),
      ("step", reasonJson r), ("exponent", toJson (maxExponent ψ))]

/-- A strategy's outcome: the closed answer, or the refused step. -/
def strategyJson : Except (List Quantifier × Formula × Reason) Formula → Json
  | .ok ψ => Json.mkObj [("outcome", "success"), ("closed", toJson (Kernel.evalClosed ψ))]
  | .error (qs, ψ, r) => Json.mkObj [("outcome", "residual"), ("left", toJson qs.length),
      ("step", reasonJson r), ("exponent", toJson (maxExponent ψ))]

/-- The analysis `strategy` of case `i`. -/
def analyze (i : Nat) (strategy : Name) (stx : Syntax) : TermElabM Json := do
  let e ← Term.elabTermEnsuringType stx (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let r ← Reify.reify! e
  let (qs, φ) := kernelParts r.formulaValue
  let fields ← match strategy with
    | `base => pure [("vars", toJson qs.length),
        ("quantifiers", toJson (qs.map fun | .existsReal => "∃" | .forallReal => "∀")),
        ("degree", toJson ((List.range qs.length).foldl
          (fun d k => max d (Formula.lastDegree k φ)) 0)),
        ("base", outcomeJson (Kernel.qe 0 qs φ {}))]
    | `any_order => pure [("any_order", toJson (anyOrder qs φ))]
    | `greedy =>
      let g := greedy qs φ
      pure [("greedy", toJson g.isNone),
        ("block", match g with | some (qs', φ', r) => blockJson qs' φ' r | none => Json.null)]
    | `smallest => pure [("smallest", strategyJson (runPick smallestPick qs φ))]
    | _ => throwError "unknown strategy {strategy}"
  return Json.mkObj (("case", toJson i) :: fields)

/-- `vs_coverage i s p` logs the analysis `s` of the closed proposition `p`, case
`i` of its instance, as one JSON line, then closes the goal `True`. Each
analysis is its own declaration, so its line is printed when it completes. -/
syntax (name := coverage) "vs_coverage " num ident term : tactic

@[tactic coverage] def evalCoverage : Tactic.Tactic := fun stx => do
  logInfo (← analyze stx[1].toNat stx[2].getId stx[3]).compress
  Tactic.evalTactic (← `(tactic| trivial))

end Hex.VirtualSubst.Coverage
