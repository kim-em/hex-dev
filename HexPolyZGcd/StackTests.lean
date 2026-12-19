/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import Lean.Elab.Command
public meta import HexPolyZGcd

/-!
The ticked integer gcd at degree `3 * 10 ^ 6`, through a caller that is generic in its monad,
as the downstream ticked callers are, run at `StateT Nat IO`, a monad `HexPolyZGcd` does not
specialize for. The ticked loops are stack-safe only once the compiler has specialized them
at a concrete monad; this test checks that a downstream specialization reaches them. The
input is the square-free image `2 x ^ N + 1` and its derivative from `MvFactor`, whose
cofactor products run over `N` rows.
-/

open Lean Hex

namespace HexPolyZGcd.StackTests

/-- A caller generic in its monad. -/
meta def gcdIn {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : ZPoly) :
    m ZPoly :=
  ZPoly.checkedGcdM tick f g

/-- `2 x ^ n + 1`. -/
meta def image (n : Nat) : ZPoly :=
  DensePoly.ofCoeffs (((Array.replicate n (0 : Int)).set! 0 1).push 2)

/-- The gcd of `image n` and its derivative, and the number of ticks it ran. -/
meta def run (n : Nat) : IO (ZPoly × Nat) :=
  (gcdIn (m := StateT Nat IO) (modify (· + 1)) (image n) (DensePoly.derivative (image n))).run 0

/-- info: gcd 1, ticked -/
#guard_msgs in
run_meta do
  let (g, ticks) ← run 3000000
  logInfo m!"gcd {g.coeff 0}{if g.natDegree = 0 && 0 < ticks then ", ticked" else ""}"

end HexPolyZGcd.StackTests
