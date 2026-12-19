/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexVirtualSubst

/-!
Compiled driver for the deep-formula equality check (#11913). `Deep MODE K` builds two
separately constructed copies of a depth-`K` formula and runs one compiled path that compares
them:

* `simp`: `Formula.simplify (Iₖ ∧ Iₖ)`, `Iₖ` the left-associated chain of `K` biconditionals
  with the atoms `x > i` (`i < K`), seeded with `x > 0` (hash-equal simplifier keys);
* `comb2`: `Simplify.combine true [Aₖ, Aₖ]`, `Aₖ` the left-associated alternating `∨`/`∧` chain
  (the short-chain branch of `combine`);
* `comb35`: the same with 33 further atoms (the long-chain branch).

It prints the node count of the result. The second copy's base constant is computed from the
argument count so that the compiler cannot share the two copies.
-/

open Hex.VirtualSubst Hex.RealFormula

def chain (k : Nat) (b : Int) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) => .iff φ (.atom [([1], 1), ([0], -(Int.ofNat i))] .gt))
    (.atom [([1], 1), ([0], b)] .gt)

def alt (k : Nat) (b : Int) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) =>
    let a : Formula := .atom [([1], 1), ([0], -(Int.ofNat i))] .gt
    if i % 2 = 0 then .or φ a else .and φ a) (.atom [([1], 1), ([0], b)] .gt)

def main (args : List String) : IO Unit := do
  let mode := args[0]!
  let k := args[1]!.toNat!
  let b : Int := Int.ofNat (args.length - 2)
  let n := match mode with
    | "comb2" => Formula.nodeCount (Simplify.combine true [alt k 0, alt k b])
    | "comb35" =>
      let atoms : List Formula :=
        (List.range 33).map fun i => .atom [([1], 1), ([0], -(Int.ofNat i) - 1000000000)] .gt
      Formula.nodeCount (Simplify.combine true (atoms ++ [alt k 0, alt k b]))
    | _ => Formula.nodeCount (Formula.simplify (.and (chain k 0) (chain k b)))
  IO.println s!"k={k} {mode}={n}"
