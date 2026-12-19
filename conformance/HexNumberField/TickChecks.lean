/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexNumberField

/-!
Each ticked step of `HexNumberField.TickedField` computes after its tick. With a tick that throws on
its first call, a ticked step behind about 600 ms of work must stop within 200 ms, a margin of
three. If the compiler moved the work before the tick, it would run in full first.
-/
namespace Hex.TickChecks

open Hex AlgebraicPoly.Common

/-- The ticked monad of these checks. -/
abbrev M := ExceptT String IO

/-- A tick that stops the computation. -/
def stop : M Unit := throw "stop"

/-- Seconds of arithmetic that no compiler can skip. -/
def slow (n : Nat) : Nat := Nat.fold n (fun i _ acc => (acc + i * i) % 1000003) 0

/-- The amount of `slow` work in each check, about 600 ms. -/
def work : Nat := 3000000

/-- The real root of `x^16 - 2`, which generates a field of degree 16. -/
def big : AlgebraicNumber :=
  ZPoly.rootNear (DensePoly.ofList ((-2) :: (List.replicate 15 0) ++ [1])) (1 + 7/160)

/-- A coordinate of full degree in `big`'s field. Converting it takes about 600 ms. -/
def coordinate : QAdjoin big :=
  PolyQuot.reduce big.p big.x
    (DensePoly.ofCoeffs ((List.range 16).toArray.map fun (i : Nat) => ((i : Rat) + 1)))

/-- Build and run `act stop`; fail unless it stops within 200 ms. The action is built from its
tick after the clock starts, so work moved into its construction is timed too. -/
def fast {α : Type} (name : String) (act : M Unit → M α) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r ← (act stop).run
  let dt := (← IO.monoMsNow) - t0
  match r with
  | .error "stop" =>
    unless dt < 200 do throw (IO.userError s!"tick check {name}: {dt} ms before the first tick")
  | _ => throw (IO.userError s!"tick check {name}: did not stop at the first tick")

/-- Run every check. -/
def run : IO Unit := do
  unless big.p.natDegree == 16 && coordinate.coeffs.size == 16 do
    throw (IO.userError "tick check setup: degree-16 field")
  fast "stepTicked" fun tick => (stepTicked tick slow work)
  fast "foldlTicked" fun tick => (foldlTicked tick (fun b a => some (b + slow a))
    (fun b a => pure ⟨some (b + slow a), rfl⟩) [work] 0)
  fast "rangeFoldTicked" fun tick => (rangeFoldTicked tick (fun b k => some (b + slow (k + work)))
    (fun b k => pure ⟨some (b + slow (k + work)), rfl⟩) 0 1 0)
  fast "allTicked" fun tick => (allTicked tick (fun n => slow n == 0) [work])
  fast "arrayMapPureTicked" fun tick => (arrayMapPureTicked tick slow #[work])
  fast "listMapTicked" fun tick => (listMapTicked tick (fun n => some (slow n))
    (fun n => pure ⟨some (slow n), rfl⟩) [work])
  fast "toAlgebraicNumber? in degree 16" fun tick => (stepTicked tick (fun c =>
    @PolyQuot.toAlgebraicNumber? big.p big.x big.checked c big.rep big.rep_mk) coordinate)
  fast "checkPairTicked in degree 16" fun tick =>
    (QAdjoin.checkPairTicked tick big big big (coordinate, coordinate))
  IO.eprintln "tick checks passed"

end Hex.TickChecks

#eval Hex.TickChecks.run
