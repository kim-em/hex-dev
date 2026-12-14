/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexArith.ExtGcd
public meta import HexArith.ExtGcd

public section

/-!
Regression coverage for `HexArith.Int.extGcd`, whose compiled implementation routes
nonnegative inputs through core's `Nat.extendedGcd`. The checks compare it with the
pure signed reference `Hex.pureIntExtGcd`, including zero and equal inputs,
scalar/bignum boundaries, every sign combination, and inputs that remain live after
the call.
-/

private def values : List Nat :=
  [0, 1, 2, 3, 6, 15, 46, 97, 240, 65535, 65536, 65537,
    2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 31 + 3,
    2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 32 + 3,
    2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
    2 ^ 128 - 1, 2 ^ 128, 2 ^ 128 + 1, 2 ^ 256 - 1, 2 ^ 256 + 1]

-- The pure reference has no compiler rewrite, so comparing it with the public API
-- exercises the runtime route through core's `Nat.extendedGcd`.
#guard (List.range 129).all fun i => (List.range 129).all fun j =>
  let a := (i : Int) - 64
  let b := (j : Int) - 64
  HexArith.Int.extGcd a b == Hex.pureIntExtGcd a b

#guard values.all fun a => values.all fun b =>
  [((a : Int), (b : Int)), (-(a : Int), (b : Int)),
   ((a : Int), -(b : Int)), (-(a : Int), -(b : Int))].all fun (x, y) =>
    HexArith.Int.extGcd x y == Hex.pureIntExtGcd x y

/-- info: (0, 1, 0) -/
#guard_msgs in #eval HexArith.Int.extGcd 0 0
/-- info: (19, 0, 1) -/
#guard_msgs in #eval HexArith.Int.extGcd 19 19
/-- info: (2, 1, 2) -/
#guard_msgs in #eval HexArith.Int.extGcd (-6) 4
/-- info: (1, 3, 4) -/
#guard_msgs in #eval HexArith.Int.extGcd 7 (-5)

example : HexArith.Int.extGcd 0 0 = (0, 1, 0) := by decide +kernel
example : HexArith.Int.extGcd (-6) 4 = (2, 1, 2) := by decide +kernel
example : HexArith.Int.extGcd 7 (-5) = (1, 3, 4) := by decide +kernel

/-- The compiled caller keeps its inputs live and checks a separate reference. -/
def main (args : List String) : IO Unit := do
  let inputs := values.map (· + args.length)
  for g in [1, 2 ^ 64] do
    for x in inputs do
      for y in inputs do
        let a := x * g
        let b := y * g
        for (m, n) in [((a : Int), (b : Int)), (-(a : Int), (b : Int)),
                       ((a : Int), -(b : Int)), (-(a : Int), -(b : Int))] do
          unless HexArith.Int.extGcd m n == Hex.pureIntExtGcd m n do
            throw <| IO.userError s!"signed extendedGcd disagrees on ({m}, {n})"
