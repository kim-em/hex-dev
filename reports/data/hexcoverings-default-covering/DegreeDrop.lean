/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.RealFormula Hex.Coverings

/-- Coordinate `i` of `ℝⁿ` (zero outside the arity). -/
def var (n i : Nat) : RealFormula.Poly n := if h : i < n then MvPoly.X ⟨i, h⟩ else 0

/-- An integer constant. -/
def K (n : Nat) (c : Int) : RealFormula.Poly n := MvPoly.C c

def atom (p : RealFormula.Poly n) (c : Cmp) : QF n := .atom ⟨p, c⟩

def conj : List (QF n) → QF n
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conj ps)

/-- `p ^ e` by repeated multiplication (input construction only). -/
def pw (p : RealFormula.Poly n) : Nat → RealFormula.Poly n
  | 0 => K n 1
  | e + 1 => pw p e * p

/-- A formula with its arity. -/
abbrev Formula := (n : Nat) × QF n
def degreeDrop (k : Nat) : Formula :=
  let k := max k 2
  let x := var 2 0
  let y := var 2 1
  ⟨2, conj ([atom x .eq, atom (y - K 2 1) .ge, atom (y - K 2 ((k : Int) + 1)) .le] ++
    (List.range k).map fun (i : Nat) =>
      atom (x * pw y 3 + (y - K 2 ((i : Int) + 1)) * (y - K 2 ((i : Int) + 2))) .gt)⟩

def main : IO Unit := do
  for k in [4, 8, 16, 32] do
    for ch in [Characterization.full, .covering] do
      match degreeDrop k with
      | ⟨_, φ⟩ =>
        let t0 ← IO.monoNanosNow
        let r := searchWithStats φ { characterization := ch }
        let t1 ← IO.monoNanosNow
        IO.println s!"k={k} {repr ch} members={r.2.members} pairs={r.2.pairs} cells={r.2.cells} ms={(t1 - t0).toFloat / 1e6}"

#eval main
