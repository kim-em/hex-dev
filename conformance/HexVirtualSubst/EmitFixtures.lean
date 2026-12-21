/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexVirtualSubst
public import HexVirtualSubst
import Lean.Data.Json

/-!
Elimination and decision fixtures for quadratic virtual substitution.

An `elim` record carries a list-form input of arity `n + 1`, the eliminated
coordinate's quantifier, and Lean's output of arity `n` (or its decline
reason). A `decide` record carries a closed prefix, its matrix, and Lean's
verdict. A `certificate` record carries a proposed elimination output with its
rewrite trace and Lean's `Kernel.checkElim` verdict, and a `refutation` record a
refutation certificate and Lean's `Kernel.checkRefute` (or `Kernel.proveForall`)
verdict; each records the intended verdict, a named mutation for the negative
certificates, and the truth of the claim it certifies. A refutation record also
lists the tree's weakening steps (`steps`): each elimination's conjunction and
output, and each leaf's context and the conjuncts its rule reads. Every record
carries the replay budget. `scripts/oracle/virtual_subst_z3.py` and
`virtual_subst_redlog.py` check outputs for equivalence, verdicts by deciding
the sentence, each certificate's claimed semantics independently of the
checker, and each weakening step of an accepted refutation;
`virtual_subst_isabelle.py` compares open outputs with the exported Isabelle
elimination at rational samples, which is evidence, not an equivalence proof.
Z3, the oracle CI runs, settles every record of the `ci` fixture. With argument
`local` the emitter writes the `local` fixture instead: the seeded `elim` records
(`localSeeds`) Z3 does not decide within its resource limit but Redlog does, which
Redlog must decide. The seeds no pinned oracle decides (`hardSeeds`) are emitted in
no fixture (#12201).

The corpus is the named SPEC and edge cases followed by seeded random
formulas: one or two atoms of degree at most two in the eliminated
coordinate, with small integer coefficients that are affine in the free
coordinates, under random connectives.
-/

namespace Hex.VirtualSubst.Emit

open Lean Hex.RealFormula

private def obj := Json.mkObj
private def arr (xs : List Json) : Json := .arr xs.toArray
private def cmpName : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
private def terms (ts : MvPoly.Kernel.PolyList Int) : Json :=
  arr (ts.map fun t => arr [toJson t.1, toJson t.2])

private def body : Formula → Json
  | .atom p c => obj [("op", toJson "atom"), ("terms", terms p), ("cmp", toJson (cmpName c))]
  | .tt => obj [("op", toJson "true")]
  | .ff => obj [("op", toJson "false")]
  | .not p => obj [("op", toJson "not"), ("arg", body p)]
  | .and p q => obj [("op", toJson "and"), ("left", body p), ("right", body q)]
  | .or p q => obj [("op", toJson "or"), ("left", body p), ("right", body q)]
  | .iff p q => obj [("op", toJson "iff"), ("left", body p), ("right", body q)]

private def quant : Quantifier → String
  | .existsReal => "exists" | .forallReal => "forall"

private def header (kind name : String) (profile := "ci") : List (String × Json) :=
  [("schema", toJson "hex-virtual-subst"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexVirtualSubst"), ("profile", toJson profile),
    ("seed", toJson (20261211 : Nat)), ("case", toJson name), ("kind", toJson kind),
    ("budget", let b : Budget := {}
      obj [("maxSteps", toJson b.maxSteps), ("maxNodes", toJson b.maxNodes),
        ("maxTerms", toJson b.maxTerms), ("reorder", toJson b.reorder)])]

private def elimRecord (name : String) (q : Quantifier) (n : Nat) (φ : Formula)
    (profile := "ci") : Json :=
  let (output, reason) := match Kernel.elimQuant q n φ with
    | .success ψ => (body ψ, Json.null)
    | .declined r => (Json.null, toJson (toString (repr r)))
  obj (header "elim" name profile ++ [("arity", toJson (n + 1)),
    ("quantifier", toJson (quant q)), ("input", body φ), ("output", output), ("reason", reason)])

private def decideRecord (name : String) (qs : List Quantifier) (φ : Formula) : Json :=
  obj (header "decide" name ++ [("prefix", toJson (qs.map quant)), ("matrix", body φ),
    ("verdict", toJson (Kernel.decide? qs φ))])

/-! # Named cases -/

private def ex := Quantifier.existsReal
private def all := Quantifier.forallReal

private def named : List Json := [
  -- SPEC example 2: `∃ x, a*x² + b*x + c = 0`.
  elimRecord "quadratic-root" ex 3 (.atom [([1, 0, 0, 2], 1), ([0, 1, 0, 1], 1), ([0, 0, 1, 0], 1)] .eq),
  -- SPEC example 3, inner existential.
  elimRecord "half-bound" ex 1
    (.and (.atom [([0, 1], 1)] .gt) (.atom [([0, 1], 2), ([1, 0], -1)] .lt)),
  elimRecord "reciprocal" ex 1 (.atom [([1, 1], 1), ([0, 0], -1)] .eq),
  elimRecord "positive-quadratic" all 1 (.atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt),
  elimRecord "symbolic-leading" ex 1 (.atom [([1, 1], 1), ([0, 0], -1)] .gt),
  elimRecord "right-of-double-root" ex 1
    (.and (.atom [([0, 2], 1), ([1, 0], -1)] .gt) (.atom [([0, 1], 1)] .gt)),
  elimRecord "interval" ex 2
    (.and (.atom [([1, 0, 0], 1), ([0, 0, 1], -1)] .lt) (.atom [([0, 0, 1], 1), ([0, 1, 0], -1)] .lt)),
  elimRecord "cubic-declined" ex 1 (.atom [([0, 3], 1), ([1, 0], -1)] .eq),
  -- Gauss pivots, exact at every degree.
  elimRecord "gauss-cubic" ex 1
    (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq) (.atom [([0, 3], 1), ([0, 0], -2)] .gt)),
  elimRecord "gauss-degree-seven" ex 0
    (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt)),
  elimRecord "gauss-scaled" ex 1
    (.and (.atom [([0, 1], -2), ([1, 0], 1)] .eq) (.atom [([1, 2], 1), ([0, 0], -5)] .lt)),
  elimRecord "gauss-multi-term" ex 2
    (.and (.atom [([0, 0, 1], -2), ([1, 0, 0], 1), ([0, 1, 0], 1)] .eq)
      (.atom [([0, 0, 3], 1), ([0, 0, 0], -1)] .gt)),
  elimRecord "gauss-forall" all 1
    (.not (.and (.atom [([0, 1], 1), ([0, 0], -3)] .eq) (.atom [([1, 1], 1), ([0, 0], -1)] .lt))),
  decideRecord "am-gm" [all, all] (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .ge),
  decideRecord "am-gm-strict" [all, all] (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .gt),
  decideRecord "half-bound-sentence" [all, ex]
    (.or (.not (.atom [([1, 0], 1)] .gt))
      (.and (.atom [([0, 1], 1)] .gt) (.atom [([0, 1], 2), ([1, 0], -1)] .lt))),
  decideRecord "unbounded" [all, ex] (.atom [([0, 1], 1), ([1, 0], -1)] .gt),
  decideRecord "no-maximum" [ex, all] (.atom [([1, 0], 1), ([0, 1], -1)] .gt),
  decideRecord "unit-root" [all, ex] (.atom [([0, 2], 1), ([1, 1], 1), ([0, 0], -1)] .eq),
  decideRecord "sqrt-two" [ex] (.and (.atom [([2], 1), ([0], -2)] .eq) (.atom [([1], 1)] .gt)),
  decideRecord "gauss-cube" [all, ex] (.atom [([0, 1], 1), ([3, 0], -1)] .eq),
  decideRecord "block-pivot" [ex, ex]
    (.and (.atom [([1, 0], 1)] .eq) (.atom [([1, 3], 1), ([0, 2], 1), ([0, 0], -1)] .eq)),
  decideRecord "block-pivot-forall" [all, all]
    (.or (.atom [([1, 0], 1)] .ne) (.atom [([1, 3], 1), ([0, 2], 1), ([0, 0], 1)] .gt))]

/-! # Seeded random cases -/

/-- A linear congruential generator. -/
private def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

private def pick (s : Nat) (k : Nat) : Nat × Nat := let s := next s; ((s / 65536) % k, s)

/-- A coefficient in `[-3, 3]`. -/
private def coeff (s : Nat) : Int × Nat := let (v, s) := pick s 7; ((v : Int) - 3, s)

/-- `x^k * (c₀ + Σ cᵢ yᵢ)` over `n` free coordinates and the last one, `x`. -/
private def affineTerm (n k : Nat) (s : Nat) : MvPoly.Kernel.PolyList Int × Nat := Id.run do
  let mut s := s
  let mut ts : MvPoly.Kernel.PolyList Int := []
  for i in [:n + 1] do
    let (c, s') := coeff s
    s := s'
    let e := (List.range n).map (fun j => if j = i then 1 else 0) ++ [k]
    if c ≠ 0 then ts := (e, c) :: ts
  return (ts, s)

private def randomAtom (n : Nat) (s : Nat) : Formula × Nat := Id.run do
  let mut s := s
  let mut p : MvPoly.Kernel.PolyList Int := []
  for k in [:3] do
    let (ts, s') := affineTerm n k s
    s := s'
    p := p ++ ts
  let (c, s') := pick s 6
  let cmp : Cmp := match c with
    | 0 => .eq | 1 => .ne | 2 => .lt | 3 => .le | 4 => .gt | _ => .ge
  return (.atom (MvPoly.Kernel.normalize p) cmp, s')

private def randomFormula (n : Nat) : Nat → Nat → Formula × Nat
  | 0, s => randomAtom n s
  | d + 1, s =>
    let (k, s) := pick s 4
    match k with
    | 0 => randomAtom n s
    | 1 => let (p, s) := randomFormula n d s; (.not p, s)
    | 2 => let (p, s) := randomFormula n d s; let (q, s) := randomFormula n d s; (.and p q, s)
    | _ => let (p, s) := randomFormula n d s; let (q, s) := randomFormula n d s; (.or p q, s)

/-- Seeds whose eliminations pinned Z3 does not decide within its resource limit but
Redlog does (#12201): they form the `local` fixture, which Redlog checks. -/
private def localSeeds : List Nat := [6, 7, 11, 12, 14, 25, 26, 28, 32]

/-- Seeds whose eliminations no pinned oracle decides (#12201): emitted in no fixture. -/
private def hardSeeds : List Nat := [10, 23, 29, 31]

/-- The seeded random `elim` records for the seed indices below `count` that satisfy `keep`.
The generator state advances over every index, so a record does not depend on which are
kept. -/
private def random (count : Nat) (keep : Nat → Bool) (profile := "ci") : List Json := Id.run do
  let mut s := 20261211
  let mut out := []
  for i in [:count] do
    let (n, s1) := pick s 2
    let (q, s2) := pick s1 2
    let (φ, s3) := randomFormula (n + 1) 1 s2
    s := s3
    if keep i then
      out := elimRecord s!"random-{i}" (if q = 0 then ex else all) (n + 1) φ profile :: out
  return out.reverse

/-! # Certificates and refutations -/

private def path (p : List Nat) : Json := toJson p

private def step : Step → Json
  | .fold p => obj [("op", toJson "fold"), ("path", path p)]
  | .scale p a b q =>
    obj [("op", toJson "scale"), ("path", path p), ("a", toJson a), ("b", toJson b),
      ("q", terms q)]
  | .guarded p inner gs q =>
    obj [("op", toJson "guarded"), ("path", path p), ("inner", path inner),
      ("gs", arr (gs.map fun g => arr [terms g.1, terms g.2])), ("q", terms q)]

private def proposal (p : Proposal) : Json :=
  obj [("output", body p.output), ("trace", arr (p.trace.map step))]

private def leaf : Leaf → Json
  | .absurd i => obj [("rule", toJson "absurd"), ("i", toJson i)]
  | .constant i => obj [("rule", toJson "constant"), ("i", toJson i)]
  | .clash i j => obj [("rule", toJson "clash"), ("i", toJson i), ("j", toJson j)]
  | .combine ineqs eqs squares =>
    obj [("rule", toJson "combine"), ("ineqs", arr (ineqs.map fun (i, k) => arr [toJson i, toJson k])),
      ("eqs", arr (eqs.map fun (j, μ) => arr [toJson j, terms μ])),
      ("squares", arr (squares.map terms))]
  | .psatz ts eqs =>
    obj [("rule", toJson "psatz"),
      ("terms", arr (ts.map fun t => obj [("factors", toJson t.factors),
        ("squares", arr (t.squares.map terms)), ("weight", toJson t.weight)])),
      ("eqs", arr (eqs.map fun (j, μ) => arr [toJson j, terms μ]))]

private def refutation : Refutation → Json
  | .leaf r => obj [("node", toJson "leaf"), ("leaf", leaf r)]
  | .branch i l r => obj [("node", toJson "branch"), ("i", toJson i), ("left", refutation l),
      ("right", refutation r)]
  | .elim r => obj [("node", toJson "elim"), ("rest", refutation r)]
  | .swap j r => obj [("node", toJson "swap"), ("j", toJson j), ("rest", refutation r)]

/-- The conjunct indices a leaf rule reads. -/
private def leafPremises : Leaf → List Nat
  | .absurd i | .constant i => [i]
  | .clash i j => [i, j]
  | .combine ineqs eqs _ => ineqs.map (·.1) ++ eqs.map (·.1)
  | .psatz ts eqs => ts.flatMap (·.factors) ++ eqs.map (·.1)

/-- The weakening steps of a refutation tree, replayed as `Kernel.refute` does at the
default budget. An `elim` step records the conjunction `D` of arity `n + 1` and its
elimination `W`, so that `∀ params, (∃ x, D) → W`; a `leaf` step records the conjunction
`D` and the conjuncts `W` its rule reads, so that `∀ vars, D → W` and `W` is refuted.
Branches and exchanges are exact case splits and renamings. -/
private def steps : Nat → List Formula → Refutation → List Json
  | n, cs, .leaf rule =>
    let ws := (((leafPremises rule).foldr (fun i r => if i ∈ r then r else i :: r) []).filterMap
      (cs[·]?))
    [obj [("step", toJson "leaf"), ("arity", toJson n), ("context", body (conj cs)),
      ("premises", body (conj ws)), ("accepted", toJson (rule.check cs))]]
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) => steps n (expand (cs.set i p)) left ++ steps n (expand (cs.set i q)) right
    | some (.atom p .ne) =>
      steps n (cs.set i (.atom p .lt)) left ++ steps n (cs.set i (.atom p .gt)) right
    | some (.atom p .ge) =>
      steps n (cs.set i (.atom p .gt)) left ++ steps n (cs.set i (.atom p .eq)) right
    | some (.atom p .le) =>
      steps n (cs.set i (.atom p .lt)) left ++ steps n (cs.set i (.atom p .eq)) right
    | _ => []
  | 0, _, .elim _ => []
  | n + 1, cs, .elim rest =>
    match Kernel.elim n (conj cs) {} with
    | .success χ =>
      obj [("step", toJson "elim"), ("arity", toJson (n + 1)), ("context", body (conj cs)),
        ("output", body χ)] :: steps n (expand [nnf true χ]) rest
    | .declined _ => []
  | 0, _, .swap _ _ => []
  | n + 1, cs, .swap j rest =>
    if j < n + 1 then steps (n + 1) (cs.map (Formula.swapTo j n)) rest else []

/-- A certificate record: Lean's verdict on `p` as the elimination of the last
coordinate of `φ` under `q`. `expected` is the intended verdict; `semantics`
says whether `p.output` is in fact equivalent to the quantified input
(`equivalent`, `inequivalent`), which the oracle checks independently. -/
private def certRecord (name : String) (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal)
    (expected : Bool) (semantics : String) (mutation : Option String := none) : Json :=
  obj (header "certificate" name ++ [("arity", toJson (n + 1)), ("quantifier", toJson (quant q)),
    ("input", body φ), ("proposal", proposal p), ("mutation", toJson mutation),
    ("expected", toJson (if expected then "accept" else "reject")),
    ("semantics", toJson semantics), ("verdict", toJson (Kernel.checkElim q n φ p))])

/-- A refutation record. `mode = "exists"` checks `Kernel.checkRefute n φ r`,
refuting `∃ x, φ` at every valuation of the first `n` coordinates, so `φ` has
no real solution; `mode = "forall"` checks `Kernel.proveForall (n + 1) φ r`, so
`¬ φ` has none. `semantics` (`unsat`, `sat`) is that claim's truth. -/
private def refuteRecord (name mode : String) (n : Nat) (φ : Formula) (r : Refutation)
    (expected : Bool) (semantics : String) (mutation : Option String := none) : Json :=
  let verdict := if mode == "exists" then Kernel.checkRefute n φ r else Kernel.proveForall (n + 1) φ r
  let root := if mode == "exists" then expand [nnf true φ] else expand [nnf false φ]
  obj (header "refutation" name ++ [("arity", toJson (n + 1)), ("mode", toJson mode),
    ("input", body φ), ("refutation", refutation r), ("steps", arr (steps (n + 1) root r)),
    ("mutation", toJson mutation),
    ("expected", toJson (if expected then "accept" else "reject")),
    ("semantics", toJson semantics), ("verdict", toJson verdict)])

private def out (ψ : Formula) (trace : List Step := []) : Proposal := { output := ψ, trace }

/-- The reference producer's proposal for one quantifier. -/
private def produced (q : Quantifier) (n : Nat) (φ : Formula) : Proposal :=
  ((produce n [q] φ).bind List.head?).getD (out .ff)

-- SPEC example 2 and its exact output
-- `(a = 0 ∧ b = 0 ∧ c = 0) ∨ (a ≠ 0 ∧ 4ac - b² ≤ 0) ∨ (a = 0 ∧ b ≠ 0)`.
private def quad : Formula := .atom [([1, 0, 0, 2], 1), ([0, 1, 0, 1], 1), ([0, 0, 1, 0], 1)] .eq
private def aP : ListPoly := [([1, 0, 0], 1)]
private def bP : ListPoly := [([0, 1, 0], 1)]
private def cP : ListPoly := [([0, 0, 1], 1)]
private def negD : ListPoly := [([1, 0, 1], 4), ([0, 2, 0], -1)]
private def allZero : Formula := .and (.atom aP .eq) (.and (.atom bP .eq) (.atom cP .eq))
private def quadBranch : Formula := .and (.atom aP .ne) (.atom negD .le)
private def linBranch : Formula := .and (.atom aP .eq) (.atom bP .ne)
private def quadOut : Formula := .or allZero (.or quadBranch linBranch)

private def unitRecip : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .eq
private def twoRecip : Formula := .atom [([1, 1], 2), ([0, 0], -2)] .eq
private def guardIn : Formula := .and (.atom [([1, 0, 0], 1)] .eq)
  (.atom [([1, 0, 0], 1), ([0, 1, 0], 1)] .gt)
private def guardOut : Formula := .and (.atom [([1, 0], 1)] .eq) (.atom [([0, 1], 1)] .gt)
private def guardStep (h : ListPoly) : Step := .guarded [] [] [([([1, 0], 1)], h)] [([0, 1], 1)]

private def certificates : List Json := [
  certRecord "cert-quadratic-produced" ex 3 quad (produced ex 3 quad) true "equivalent",
  certRecord "cert-quadratic-exact" ex 3 quad (out quadOut) true "equivalent",
  certRecord "cert-omitted-linear-branch" ex 3 quad (out (.or allZero quadBranch)) false
    "inequivalent" "omitted linear branch",
  certRecord "cert-missing-guard" ex 3 quad (out (.or allZero (.or (.atom negD .le) linBranch)))
    false "inequivalent" "missing guard",
  certRecord "cert-reversed-inequality" ex 3 quad
    (out (.or allZero (.or (.and (.atom aP .ne) (.atom negD .ge)) linBranch))) false
    "inequivalent" "reversed inequality",
  certRecord "cert-strengthened-disjunct" ex 3 quad
    (out (.or allZero (.or quadBranch (.and linBranch (.atom cP .ne))))) false
    "inequivalent" "strengthened disjunct",
  certRecord "cert-stale-input" ex 3
    (.atom [([1, 0, 0, 2], 1), ([0, 1, 0, 1], 1), ([0, 0, 1, 0], 1), ([0, 0, 0, 0], 1)] .eq)
    (out quadOut) false "inequivalent" "changed input data",
  certRecord "cert-reciprocal" ex 1 unitRecip (out (.atom [([1], 1)] .ne)) true "equivalent",
  certRecord "cert-reciprocal-weakened" ex 1 unitRecip (out (.atom [([1], 1)] .gt)) false
    "inequivalent" "strengthened disjunct",
  certRecord "cert-positive-quadratic" all 1 (.atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt)
    (produced all 1 (.atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt)) true "equivalent",
  certRecord "cert-scale" ex 1 twoRecip (out (.atom [([1], 2)] .ne) [.scale [] 2 1 [([1], 2)]])
    true "equivalent",
  certRecord "cert-scale-reversed" ex 1 twoRecip
    (out (.atom [([1], -1)] .ne) [.scale [] (-1) 1 [([1], -1)]]) true "equivalent",
  certRecord "cert-scale-forged" ex 1 twoRecip (out (.atom [([1], 1)] .ne) [.scale [] 1 3 [([1], 1)]])
    false "equivalent" "wrong scaling identity",
  certRecord "cert-guarded" ex 2 guardIn (out guardOut [guardStep [([0, 0], 1)]]) true "equivalent",
  certRecord "cert-guarded-forged" ex 2 guardIn (out guardOut [guardStep [([0, 0], 2)]]) false
    "equivalent" "wrong guard multiplier",
  certRecord "cert-guard-not-conjunct" ex 2 guardIn
    (out guardOut [.guarded [] [] [([([0, 1], 1)], [([0, 0], 1)])] [([0, 1], 1)]]) false
    "equivalent" "unproved guard"]

private def sq : ListPoly := [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)]
private def xMinusY : ListPoly := [([1, 0], 1), ([0, 1], -1)]
private def belowNeg : Formula := .and (.atom [([0, 2], 1), ([1, 0], -1)] .lt) (.atom [([1, 0], 1)] .lt)
private def eqNeg : Formula := .and (.atom [([1, 0], 1), ([0, 1], -1)] .eq) (.atom [([1, 1], 1)] .lt)
private def posProduct : Formula :=
  .and (.atom [([1, 0], 1)] .gt) (.and (.atom [([0, 1], 1)] .gt) (.atom [([1, 1], 1)] .lt))
private def amGmNeg : Formula := .atom [([2, 0], -1), ([1, 1], 2), ([0, 2], -1)] .gt
private def bothSigns : Formula :=
  .and (.or (.atom [([1], 1)] .lt) (.atom [([1], 1)] .gt)) (.atom [([1], 1)] .eq)

/-- The reference refutation producer's certificate for `∃ x, φ`. -/
private def producedRefute (n : Nat) (φ : Formula) : Refutation :=
  (produceRefute {} (n + 1) (expand [nnf true φ]) 1000).getD (.leaf (.absurd 0))

/-- `∀ x y, x = 0 → x*y³ + y² ≥ 0`: the producer exchanges `x` into the last slot. -/
private def cubicImp : Formula :=
  .or (.not (.atom [([1, 0], 1)] .eq)) (.atom [([1, 3], 1), ([0, 2], 1)] .ge)

private def cubicRef : Refutation :=
  (produceRefute {} 2 (expand [nnf false cubicImp]) 1000).getD (.leaf (.absurd 0))

/-- `cubicRef` with its exchange index moved out of range. -/
private def cubicForged : Refutation := match cubicRef with
  | .swap _ rest => .swap 2 rest
  | r => r

private def refutations : List Json := [
  refuteRecord "refute-am-gm" "forall" 1 (.atom sq .ge) (.leaf (.combine [(0, 1)] [] [xMinusY]))
    true "unsat",
  refuteRecord "refute-am-gm-strict" "forall" 1 (.atom sq .gt)
    (.leaf (.combine [(0, 1)] [] [xMinusY])) false "sat" "no strict premise",
  refuteRecord "refute-below-negative" "exists" 1 belowNeg
    (.leaf (.combine [(0, 1), (1, 1)] [] [[([0, 1], 1)]])) true "unsat",
  refuteRecord "refute-below-negative-zero" "exists" 1 belowNeg
    (.leaf (.combine [(0, 0), (1, 0)] [] [[([0, 1], 1)]])) false "unsat" "zero strict multiplier",
  refuteRecord "refute-below-negative-square" "exists" 1 belowNeg
    (.leaf (.combine [(0, 1), (1, 1)] [] [[([1, 0], 1)]])) false "unsat" "wrong square",
  refuteRecord "refute-below-negative-produced" "exists" 1 belowNeg (producedRefute 1 belowNeg)
    true "unsat",
  refuteRecord "refute-equality-multiplier" "exists" 1 eqNeg
    (.leaf (.combine [(1, 1)] [(0, [([0, 1], 1)])] [[([0, 1], 1)]])) true "unsat",
  refuteRecord "refute-clash" "exists" 0 (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .lt))
    (.leaf (.clash 0 1)) true "unsat",
  refuteRecord "refute-clash-compatible" "exists" 0 (.and (.atom [([1], 1)] .ge) (.atom [([1], 1)] .le))
    (.leaf (.clash 0 1)) false "sat" "sign-compatible clash",
  refuteRecord "refute-ne-premise" "exists" 0 (.atom [([1], 1), ([0], 1)] .ne)
    (.leaf (.combine [(0, 1)] [] [])) false "sat" "unsupported premise",
  refuteRecord "refute-branch" "exists" 0 bothSigns
    (.branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))) true "unsat",
  refuteRecord "refute-branch-unfinished" "exists" 0 bothSigns
    (.branch 0 (.leaf (.clash 0 1)) (.leaf (.absurd 0))) false "unsat" "unfinished branch",
  refuteRecord "refute-psatz-product" "exists" 1 posProduct
    (.leaf (.psatz [⟨[0, 1], [], 1⟩, ⟨[2], [], 1⟩] [])) true "unsat",
  refuteRecord "refute-psatz-one-factor" "exists" 1 posProduct
    (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[2], [], 1⟩] [])) false "unsat" "missing factor",
  refuteRecord "refute-psatz-square" "exists" 1 amGmNeg
    (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[], [xMinusY], 1⟩] [])) true "unsat",
  refuteRecord "refute-elim-produced" "forall" 1 (.atom sq .ge)
    ((produceRefute {} 2 (expand [nnf false (.atom sq .ge)]) 1000).getD (.leaf (.absurd 0)))
    true "unsat",
  -- Leaves that read only some conjuncts: `x² - 2 > 0` is a premise no leaf uses.
  refuteRecord "refute-clash-extra" "exists" 0
    (.and (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .lt)) (.atom [([2], 1), ([0], -2)] .gt))
    (.leaf (.clash 0 1)) true "unsat",
  refuteRecord "refute-branch-extra" "exists" 0
    (.and (.and (.or (.atom [([1], 1)] .gt) (.atom [([1], 1)] .lt)) (.atom [([1], 1)] .eq))
      (.atom [([2], 1), ([0], -2)] .gt))
    (.branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))) true "unsat",
  refuteRecord "refute-swap-produced" "forall" 1 cubicImp cubicRef true "unsat",
  refuteRecord "refute-swap-out-of-range" "forall" 1 cubicImp cubicForged false "unsat"
    "exchange index out of range"]

/-- The `ci` fixture, or with argument `local` the `local` one. -/
private def run : List String → IO UInt32
  | [] => do
    let ci := fun i => !localSeeds.contains i && !hardSeeds.contains i
    (named ++ random 40 ci ++ certificates ++ refutations).forM fun j => IO.println j.compress
    return 0
  | ["local"] => do
    (random 40 localSeeds.contains "local").forM fun j => IO.println j.compress
    return 0
  | _ => do
    IO.eprintln "usage: hexvirtualsubst_emit_fixtures [local]"
    return 2

end Hex.VirtualSubst.Emit

public def main (args : List String) : IO UInt32 := Hex.VirtualSubst.Emit.run args
