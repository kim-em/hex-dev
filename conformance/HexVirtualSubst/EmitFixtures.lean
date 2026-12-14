/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexVirtualSubst
import Lean.Data.Json

/-!
Elimination and decision fixtures for quadratic virtual substitution.

An `elim` record carries a list-form input of arity `n + 1`, the eliminated
coordinate's quantifier, and Lean's output of arity `n` (or its decline
reason). A `decide` record carries a closed prefix, its matrix, and Lean's
verdict. `scripts/oracle/virtual_subst_z3.py` checks every output for
equivalence with pinned Z3, and every verdict by deciding the sentence.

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

private def quant : Quantifier → String
  | .existsReal => "exists" | .forallReal => "forall"

private def header (kind name : String) : List (String × Json) :=
  [("schema", toJson "hex-virtual-subst"), ("version", toJson (1 : Nat)),
    ("library", toJson "HexVirtualSubst"), ("profile", toJson "ci"),
    ("seed", toJson (20261211 : Nat)), ("case", toJson name), ("kind", toJson kind)]

private def elimRecord (name : String) (q : Quantifier) (n : Nat) (φ : Formula) : Json :=
  let (output, reason) := match Kernel.elimQuant q n φ with
    | .success ψ => (body ψ, Json.null)
    | .declined r => (Json.null, toJson (toString (repr r)))
  obj (header "elim" name ++ [("arity", toJson (n + 1)), ("quantifier", toJson (quant q)),
    ("input", body φ), ("output", output), ("reason", reason)])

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

private def random (count : Nat) : List Json := Id.run do
  let mut s := 20261211
  let mut out := []
  for i in [:count] do
    let (n, s1) := pick s 2
    let (q, s2) := pick s1 2
    let (φ, s3) := randomFormula (n + 1) 1 s2
    s := s3
    out := elimRecord s!"random-{i}" (if q = 0 then ex else all) (n + 1) φ :: out
  return out.reverse

def run : IO Unit := (named ++ random 40).forM fun j => IO.println j.compress

end Hex.VirtualSubst.Emit

def main : IO Unit := Hex.VirtualSubst.Emit.run
