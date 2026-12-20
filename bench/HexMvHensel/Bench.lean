/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel
public import HexMvHensel.Families
public import LeanBench

public section

/-!
Native benchmark registrations for `hex-mv-hensel`.

The six families of the SPEC's "Benchmarking" section, each built from known
true factors (see `HexMvHensel.Families`). Every timed body runs the public
`lift` (or `liftWith` for the coefficient-size family) on a prebuilt checked
`Input` and hashes the lifted factors, so the result hash is a correctness
check against the factors the input was built from.

Two families have an independently derived timing model and are parametric:
main-variable degree and coefficient size. The other four change several
costs at once as their parameter moves (the factor count changes the main and
side degrees with it; the variable count changes both the box and the term
count of every product), so they are fixed rungs recording representative
observations at several sizes, not scaling claims.

Registrations tagged `scheduled-hardware` are the scientific rungs. The
merge-gated `verify` runs only the untagged smoke rungs; `verify NAME…` with
explicit names, `run` and `compare` see every registration.
-/

namespace Hex.MvHenselBench

open Hex
open Hex.MvPoly
open Hex.MvHensel

def runLift {n : Nat} (inp : Input n Mono.lex Mono.lex) : UInt64 :=
  liftHash (lift inp)

def runMainDegree (inp : Input 2 Mono.lex Mono.lex) : UInt64 := runLift inp

/-! # Main-variable degree (parametric)

The non-main box is fixed (`d_y = d_z = 2` in the target, nine univariate
solves per lift) and `r = 2`, so per the SPEC's complexity table the lift
performs a fixed number of univariate solves, each `r` multiplications and
remainders of degree `d₁`: `O(d₁²)` coefficient operations. Each stage step
also forms the product of the two current factors, each with `O(d₁)` terms
per box cell, again `O(d₁²)` term products. The coefficients stay
word-sized, so arithmetic has bounded cost and `d₁²` bounds wall time. Each
stage step also shifts, slices, truncates and reduces every factor term by
term, `O(d₁)` work per box cell, so on these rungs the ratio to `d₁²` falls. The result hash walks `O(d₁)` terms,
below the bound. -/
setup_benchmark runMainDegree n => n * n
  with prep := mainDegreeInput
  where {
    paramSchedule := .custom #[5, 10, 20, 40, 80]
    maxSecondsPerCall := 10.0
    signalFloorMultiplier := 1.0
    outerTrials := 3
    tags := #[scheduledHardwareTag]
  }

def runLiftWith {n : Nat} (inp : Input n Mono.lex Mono.lex) : UInt64 :=
  liftHash (liftWith { doublings := 8 } inp)

def runCoefficientSize (inp : Input 2 Mono.lex Mono.lex) : UInt64 :=
  runLiftWith inp

/-! # Coefficient size (parametric, cited upper bound)

The shape is fixed (`d₁ = 6`, `r = 2`, non-main box `3 × 3`), so the number
of coefficient operations is constant and only their operand size moves.
Rung `k` multiplies the non-main coefficients by `101^k`; `liftWith` starts
at `l = 1` and doubles, failing reconstruction until `101^l > 2·101^k`, so
the final exponent is the least power of two `L ≥ k + 1` and the earlier
attempts cost a geometric fraction of it. With the rungs `k = 2^j - 1`, the
final `L = k + 1`. Every coefficient operation is a multiplication or
remainder of `O(L)`-word integers, which is `O(L²)` below GMP's Karatsuba
threshold. The SPEC states "times should grow with `l²` and not faster";
this is that upper bound. Growth slower than `L²` (word overhead dominating
the small rungs) satisfies it. -/
setup_benchmark runCoefficientSize n => (n + 1) * (n + 1)
  with prep := coefficientInput
  where {
    paramSchedule := .custom #[7, 15, 31, 63, 127, 255]
    maxSecondsPerCall := 10.0
    signalFloorMultiplier := 1.0
    outerTrials := 3
    tags := #[scheduledHardwareTag]
  }

/-! # Fixed rungs

Representative observations; they make no scaling claim. The adjacent
comments say which costs move between rungs. -/

/- Factor count: `r` factors with main degree 2 and side degree 2 each, so
`d₁ = d_y = 2r`. The lift takes `2r` stage steps, each a product of `r`
factors and a univariate solve over `r` images; `r` is not isolated from the
degrees. -/
initialize factorCount2 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (factorCountInput 2)
initialize factorCount4 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (factorCountInput 4)
initialize factorCount6 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (factorCountInput 6)
initialize factorCount8 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (factorCountInput 8)

def runFactorCount2 (_ : Unit) : IO UInt64 := return runLift (← factorCount2.get)
def runFactorCount4 (_ : Unit) : IO UInt64 := return runLift (← factorCount4.get)
def runFactorCount6 (_ : Unit) : IO UInt64 := return runLift (← factorCount6.get)
def runFactorCount8 (_ : Unit) : IO UInt64 := return runLift (← factorCount8.get)

initialize grouped2 : IO.Ref (Input 1 Mono.lex Mono.lex) ← IO.mkRef (groupedInput [4, 4])
initialize grouped4 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (groupedInput [2, 2, 2, 2])
initialize grouped6 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (groupedInput [2, 2, 1, 1, 1, 1])
initialize grouped8 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (groupedInput (List.replicate 8 1))

def runGrouped2 (_ : Unit) : IO UInt64 := return runLift (← grouped2.get)
def runGrouped4 (_ : Unit) : IO UInt64 := return runLift (← grouped4.get)
def runGrouped6 (_ : Unit) : IO UInt64 := return runLift (← grouped6.get)
def runGrouped8 (_ : Unit) : IO UInt64 := return runLift (← grouped8.get)

/- Variable count: two factors dense multilinear in `v - 1` side variables.
The box grows as `3^(v-1)`, and every factor has `2^(v-1)` terms. -/
initialize variableCount2 : IO.Ref (Input 1 Mono.lex Mono.lex) ←
  IO.mkRef (variableCountInput 1)
initialize variableCount3 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (variableCountInput 2)
initialize variableCount4 : IO.Ref (Input 3 Mono.lex Mono.lex) ←
  IO.mkRef (variableCountInput 3)
initialize variableCount5 : IO.Ref (Input 4 Mono.lex Mono.lex) ←
  IO.mkRef (variableCountInput 4)
initialize variableCount6 : IO.Ref (Input 5 Mono.lex Mono.lex) ←
  IO.mkRef (variableCountInput 5)

def runVariableCount2 (_ : Unit) : IO UInt64 := return runLift (← variableCount2.get)
def runVariableCount3 (_ : Unit) : IO UInt64 := return runLift (← variableCount3.get)
def runVariableCount4 (_ : Unit) : IO UInt64 := return runLift (← variableCount4.get)
def runVariableCount5 (_ : Unit) : IO UInt64 := return runLift (← variableCount5.get)
def runVariableCount6 (_ : Unit) : IO UInt64 := return runLift (← variableCount6.get)

/- Nonconstant leading coefficients: `lcIn 0 f` is a product of two dense
`(·)^e` boxes, stressing `seed` and leading-coefficient installation. -/
initialize leading2 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (leadingInput 2)
initialize leading6 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (leadingInput 6)

def runLeading2 (_ : Unit) : IO UInt64 := return runLift (← leading2.get)
def runLeading6 (_ : Unit) : IO UInt64 := return runLift (← leading6.get)

/- Sparse target: nine-term target whose shifted intermediates fill a
`k × k` box. Records the dense-recursion cost on sparse input. -/
initialize sparse4 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (sparseInput 4)
initialize sparse8 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (sparseInput 8)

def runSparse4 (_ : Unit) : IO UInt64 := return runLift (← sparse4.get)
def runSparse8 (_ : Unit) : IO UInt64 := return runLift (← sparse8.get)

/- Smoke rungs for the parametric families, so `verify` exercises their
input construction and lift path at the smallest scientific size. -/
initialize mainDegree5 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (mainDegreeInput 5)
initialize coefficient7 : IO.Ref (Input 2 Mono.lex Mono.lex) ←
  IO.mkRef (coefficientInput 7)

def runMainDegree5 (_ : Unit) : IO UInt64 := return runLift (← mainDegree5.get)
def runCoefficient7 (_ : Unit) : IO UInt64 :=
  return runLiftWith (← coefficient7.get)

/-- Every fixed rung is milliseconds, so `verify` runs them all. -/
def fixedConfig (hash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 30.0, minTotalSeconds := 0.2,
    expectedHash := some hash }

setup_fixed_benchmark runMainDegree5 where fixedConfig 0x7efa8723b562bdfe
setup_fixed_benchmark runCoefficient7 where fixedConfig 0x51b557fa5b7e8dc6
setup_fixed_benchmark runFactorCount2 where fixedConfig 0x20f57ab3d84676d9
setup_fixed_benchmark runFactorCount4 where fixedConfig 0xd62d93eb57e0945a
setup_fixed_benchmark runFactorCount6 where fixedConfig 0x75c8ed59bbcb0fb2
setup_fixed_benchmark runFactorCount8 where fixedConfig 0x76502bc9119123fa
setup_fixed_benchmark runGrouped2 where fixedConfig 0x6835abb2327727ba
setup_fixed_benchmark runGrouped4 where fixedConfig 0x38e6a93ca8cef7f3
setup_fixed_benchmark runGrouped6 where fixedConfig 0x7a7fa43a194487c2
setup_fixed_benchmark runGrouped8 where fixedConfig 0x76502bc9119123fa
setup_fixed_benchmark runVariableCount2 where fixedConfig 0xe0d01782db275d69
setup_fixed_benchmark runVariableCount3 where fixedConfig 0xb005f31bda7bad04
setup_fixed_benchmark runVariableCount4 where fixedConfig 0x23d4b04e624cea27
setup_fixed_benchmark runVariableCount5 where fixedConfig 0x01b962cad59ec3cd
setup_fixed_benchmark runVariableCount6 where fixedConfig 0xdd6234d1b950ee06
setup_fixed_benchmark runLeading2 where fixedConfig 0x5db11a2f7b0799df
setup_fixed_benchmark runLeading6 where fixedConfig 0x80956fdd25dbac7c
setup_fixed_benchmark runSparse4 where fixedConfig 0xdbe25f126c3969fb
setup_fixed_benchmark runSparse8 where fixedConfig 0x4ecfb26b7bae1cf5

/-- Verify the untagged smoke rungs; explicit names and the other
subcommands use the standard CLI path. -/
def verifySmokeTargetsOnly : IO UInt32 := do
  let parametric ← LeanBench.allRuntimeEntries
  let fixed ← LeanBench.allFixedRuntimeEntries
  let names :=
    (parametric.filter (fun e => !e.spec.config.tags.contains scheduledHardwareTag)
      |>.map (·.spec.name) |>.toList) ++
    (fixed.filter (fun e => !e.spec.config.tags.contains scheduledHardwareTag)
      |>.map (·.spec.name) |>.toList)
  let reports ← LeanBench.verify names
  IO.println (LeanBench.Format.fmtCombinedVerify reports)
  return if reports.passed then 0 else 1

end Hex.MvHenselBench

def main (args : List String) : IO UInt32 :=
  match args with
  | ["verify"] => Hex.MvHenselBench.verifySmokeTargetsOnly
  | _ => LeanBench.Cli.dispatch args
