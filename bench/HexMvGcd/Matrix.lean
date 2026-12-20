/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd.Families
public import LeanBench

public section

/-!
Fixed-budget registrations for the route-dependent `hex-mv-gcd` families.

The SPEC gives probe counts but no machine-operation model for these routes.
Each registration therefore uses one canonical hard input and an enforced
body-scoped ceiling.  Comparator and protocol anchors live separately and do
not count as performance evidence.
-/

namespace Hex.MvGcdBench.Matrix

open Hex
open Hex.MvPoly
open Hex.MvGcdBench.Families

def runIntPair {n : Nat} (input : P n Int × P n Int) : UInt64 :=
  checksum (gcd input.1 input.2)

def runRatPair {n : Nat} (input : P n Rat × P n Rat) : UInt64 :=
  checksum (gcd input.1 input.2)

def runBrownPair {n : Nat} (input : P n Int × P n Int) : UInt64 :=
  match intBrownModularCert? GcdConfig.default input.1 input.2 with
  | none => 0
  | some cert => checksum cert.gcd

/-- Run the complete Brown producer and hash its certified gcd. -/
def runSquarefree {n : Nat} (input : P n Int) : UInt64 :=
  let decomp := sqfDecomp input
  decomp.factors.foldl
    (fun acc factor =>
      mixHash (mixHash acc (checksum factor.factor))
        (hash factor.multiplicity))
    (hash decomp.content)

def getCached (slot : IO.Ref (Option α)) (build : Unit → α) : IO α := do
  match ← slot.get with
  | some value => return value
  | none =>
      let value := build ()
      slot.set (some value)
      return value

def mode3Config (expectedHash : UInt64) (maxSeconds : Float) :
    LeanBench.FixedBenchmarkConfig :=
  { repeats := 3, maxSecondsPerCall := maxSeconds,
    warmupFirstIter := true, expectedHash := some expectedHash,
    tags := #[scheduledHardwareTag] }

/-- Run one operation under its body-scoped fixed-budget ceiling.  The process cap
in `mode3Config` is only a safety bound; a body overrun is reported directly. -/
def budgeted (ceilingNanos : Nat) (work : IO UInt64) : IO UInt64 := do
  let start ← IO.monoNanosNow
  let value ← work
  let stop ← IO.monoNanosNow
  if stop - start ≤ ceilingNanos then return value
  else throw <| IO.userError s!"body budget exceeded: {stop - start} ns > {ceilingNanos} ns"

/-- Require the structurally reduced pair to bypass the one-step-remainder
prepass and produce a checked, restorable route-1 certificate. -/
def requireCoprimeRoute {n : Nat} (input : P n Int × P n Int) : P n Int × P n Int :=
  match structuralCert? input.1 input.2 with
  | some _ => panic! "coprime benchmark input is discharged by route 0"
  | none =>
      match structuralReduction? input.1 input.2 with
      | none => panic! "coprime benchmark input has no structural reduction"
      | some reduced =>
          let proposal := intFastProposal GcdConfig.default reduced.left reduced.right
          match remainderCert? reduced.left reduced.right, proposal.cert? with
          | none, some cert =>
              if checkGcd reduced.left reduced.right cert &&
                  (restoreStructural? input.1 input.2 reduced cert).isSome then input
              else panic! "coprime route-1 certificate does not replay and restore"
          | _, _ => panic! "coprime benchmark input does not isolate route 1"

initialize denseCoprime8 : IO.Ref (Option (P 8 Int × P 8 Int)) ← IO.mkRef none
initialize routeSparse8 : IO.Ref (Option (P 8 Int × P 8 Int)) ← IO.mkRef none

/- Comparator-only inputs.  These retain matched low/high endpoints for the
external ratio tables; they are semantic/hash anchors, not performance-mode
coverage. -/
initialize denseCoprime2 : IO.Ref (P 2 Int × P 2 Int) ←
  IO.mkRef (denseCoprime 2 1)
initialize sparseCoprime8 : IO.Ref (P 8 Int × P 8 Int) ←
  IO.mkRef (sparseCoprime 8 128)
initialize denseGcd3d5 : IO.Ref (P 3 Int × P 3 Int) ←
  IO.mkRef (denseGcd 3 5)
initialize denseGcd4d5 : IO.Ref (Option (P 4 Int × P 4 Int)) ← IO.mkRef none
initialize rationalGcd3d5 : IO.Ref (P 3 Rat × P 3 Rat) ←
  IO.mkRef (rationalGcd 3 5)
initialize rationalGcd4d5 : IO.Ref (Option (P 4 Rat × P 4 Rat)) ← IO.mkRef none
initialize squarefree2m1 : IO.Ref (P 2 Int) ←
  IO.mkRef (squarefreeShape 2 [1])
initialize squarefree4m7 : IO.Ref (P 4 Int) ←
  IO.mkRef (squarefreeShape 4 [7])

initialize denseGcd5d5 : IO.Ref (Option (P 5 Int × P 5 Int)) ← IO.mkRef none
initialize sparseStress5d16 : IO.Ref (Option (P 5 Int × P 5 Int)) ← IO.mkRef none
initialize sparseStress8d16 : IO.Ref (Option (P 8 Int × P 8 Int)) ← IO.mkRef none
initialize sparseStress12d16 : IO.Ref (Option (P 12 Int × P 12 Int)) ← IO.mkRef none
initialize rationalGcd5d5 : IO.Ref (Option (P 5 Rat × P 5 Rat)) ← IO.mkRef none
initialize squarefree3m1to5 : IO.Ref (P 3 Int) ←
  IO.mkRef (squarefreeShape 3 [1, 2, 3, 4, 5])

def runDenseCoprime8 (_ : Unit) : IO UInt64 := do
  let input ← getCached denseCoprime8 fun _ =>
    requireCoprimeRoute (denseRouteCoprime 8)
  budgeted 100_000_000 do return runIntPair input

def runSparseCoprime8 (_ : Unit) : IO UInt64 := do
  let input ← getCached routeSparse8 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 8 128)
  budgeted 100_000_000 do return runIntPair input

def runDenseGcd5d5 (_ : Unit) : IO UInt64 := do
  let input ← getCached denseGcd5d5 fun _ => denseGcd 5 5
  budgeted 50_000_000_000 do return runBrownPair input

def runSparseStress5d16 (_ : Unit) : IO UInt64 := do
  let input ← getCached sparseStress5d16 fun _ => sparseGapGcd 5 16
  budgeted 4_000_000_000 do return runIntPair input

def runSparseStress8d16 (_ : Unit) : IO UInt64 := do
  let input ← getCached sparseStress8d16 fun _ => sparseGapGcd 8 16
  budgeted 1_000_000_000 do return runIntPair input

def runSparseStress12d16 (_ : Unit) : IO UInt64 := do
  let input ← getCached sparseStress12d16 fun _ => sparseGapGcd 12 16
  budgeted 2_000_000_000 do return runIntPair input

def runRationalGcd5d5 (_ : Unit) : IO UInt64 := do
  let input ← getCached rationalGcd5d5 fun _ => rationalGcd 5 5
  budgeted 10_000_000_000 do return runRatPair input

def runSquarefree3m1to5 (_ : Unit) : IO UInt64 := budgeted 8_000_000_000 do
  return runSquarefree (← squarefree3m1to5.get)

/- Arity, degree, and support each change both image construction and the
univariate image-gcd operands, so the SPEC's `≤ n` probe count does not derive a
tight wall model.  The old `2..8` arity grid was also invalid: `(f, f + 1)`
fired the one-step-remainder prepass before route 1.  The source operation
bound is the probe route 1 runs, timed by the `…Ref` arms below; the proposal
and the check each cost about one of it. The fixed registrations pin genuine
route-1 dense and sparse arity-8 inputs. Their 100 ms ceilings are 6.4× and 11× the paired
medians of the per-variable probe certificate, 15.6 ms and 9.0 ms. -/
setup_fixed_benchmark runDenseCoprime8 where
  mode3Config 0x9389fe94a31dd629 4.0
setup_fixed_benchmark runSparseCoprime8 where
  mode3Config 0x9389fe94a31dd629 4.0

/-- The evaluation half of route 1's operation bound: one univariate image of
each input per variable, at the first word prime, the work of evaluating both
inputs `n` times. `imageGcds` below adds the image gcds and is the bound the
report compares against. The hash mixes every image coefficient so no image is
skipped. -/
def evalImages {n : Nat} (input : P (n + 1) Int × P (n + 1) Int) : UInt64 :=
  match wordPrimes with
  | [] => 0
  | prime :: _ =>
      letI : ZMod64.Bounds prime.m := prime.bounds
      let points : Fin n → ZMod64 prime.m := fun j => ZMod64.ofNat prime.m (j.val + 2)
      (List.finRange (n + 1)).foldl (fun acc main =>
        let fold := fun (acc : UInt64) (q : P (n + 1) Int) =>
          (imageAt prime (intCoeffHom prime) points main Mono.lex q).toArray.foldl
            (fun acc c => mixHash acc (hash c.toNat)) acc
        fold (fold acc input.1) input.2) 7

def runDenseCoprime8Eval (_ : Unit) : IO UInt64 := do
  let input ← getCached denseCoprime8 fun _ =>
    requireCoprimeRoute (denseRouteCoprime 8)
  return evalImages input

def runSparseCoprime8Eval (_ : Unit) : IO UInt64 := do
  let input ← getCached routeSparse8 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 8 128)
  return evalImages input

/-- The route-1 operation bound, through the probe route 1 itself runs
(`probeVars` at the first word prime, seed `0`): for each variable, one
univariate image of each input and the gcd of the two images: the input
evaluations and image gcds of the SPEC's reference cost. The proposal and
the check each perform this work once, so a route-1 call is bounded by about
twice this arm plus the structural reduction, the declined prepass and the
scalar Bézout weights. The arm runs one attempt at the first prime; route 1
retries at later points, and at later word primes, only after an unlucky
probe, which the bound does not cover. The hash mixes every probe point. -/
def imageGcds {n : Nat} (input : P (n + 1) Int × P (n + 1) Int) : UInt64 :=
  match wordPrimes with
  | [] => 0
  | prime :: _ =>
      letI : ZMod64.Bounds prime.m := prime.bounds
      match (probeVars prime (intCoeffHom prime) input.1 input.2
          (List.finRange (n + 1)) (Rand.ofSeed 0)).1 with
      | .error _ => 1
      | .ok probes =>
          probes.foldl (fun acc probe =>
            match probe with
            | none => mixHash acc 3
            | some point => (List.finRange n).foldl
                (fun acc j => mixHash acc (hash (point j).toNat)) acc) 7

initialize routeDense2 : IO.Ref (Option (P 2 Int × P 2 Int)) ← IO.mkRef none
initialize routeDense4 : IO.Ref (Option (P 4 Int × P 4 Int)) ← IO.mkRef none
initialize routeDense6 : IO.Ref (Option (P 6 Int × P 6 Int)) ← IO.mkRef none
initialize routeSparse2 : IO.Ref (Option (P 2 Int × P 2 Int)) ← IO.mkRef none
initialize routeSparse4 : IO.Ref (Option (P 4 Int × P 4 Int)) ← IO.mkRef none
initialize routeSparse6 : IO.Ref (Option (P 6 Int × P 6 Int)) ← IO.mkRef none
initialize routeSparse8d32 : IO.Ref (Option (P 8 Int × P 8 Int)) ← IO.mkRef none

def runRouteDense2 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeDense2 fun _ => requireCoprimeRoute (denseRouteCoprime 2))
def runRouteDense4 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeDense4 fun _ => requireCoprimeRoute (denseRouteCoprime 4))
def runRouteDense6 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeDense6 fun _ => requireCoprimeRoute (denseRouteCoprime 6))
def runRouteSparse2 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeSparse2 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 2 128))
def runRouteSparse4 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeSparse4 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 4 128))
def runRouteSparse6 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeSparse6 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 6 128))
def runRouteSparse8d32 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached routeSparse8d32 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 8 32))

def runRouteDense2Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeDense2 fun _ => requireCoprimeRoute (denseRouteCoprime 2))
def runRouteDense4Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeDense4 fun _ => requireCoprimeRoute (denseRouteCoprime 4))
def runRouteDense6Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeDense6 fun _ => requireCoprimeRoute (denseRouteCoprime 6))
def runDenseCoprime8Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached denseCoprime8 fun _ =>
    requireCoprimeRoute (denseRouteCoprime 8))
def runRouteSparse2Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeSparse2 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 2 128))
def runRouteSparse4Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeSparse4 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 4 128))
def runRouteSparse6Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeSparse6 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 6 128))
def runSparseCoprime8Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeSparse8 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 8 128))
def runRouteSparse8d32Ref (_ : Unit) : IO UInt64 := do
  return imageGcds (← getCached routeSparse8d32 fun _ =>
    requireCoprimeRoute (sparseRouteCoprime 8 32))

def routeConfig : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }

/- Route 1 beyond arity 8: dense pairs at arities 2, 4 and 6, sparse degree-128
pairs at arities 2, 4 and 6, and a sparse arity-8 pair at degree 32. Each has an
`imageGcds` arm, the operation bound: route 1 should stay within a small
constant of it at every arity and degree. -/
setup_fixed_benchmark runRouteDense2 where
  { routeConfig with expectedHash := some 0xc27ccbde88f7ee1a }
setup_fixed_benchmark runRouteDense4 where
  { routeConfig with expectedHash := some 0xcb20c1eb884c258c }
setup_fixed_benchmark runRouteDense6 where
  { routeConfig with expectedHash := some 0xe471bb0a9f420adf }
setup_fixed_benchmark runRouteSparse2 where
  { routeConfig with expectedHash := some 0xc27ccbde88f7ee1a }
setup_fixed_benchmark runRouteSparse4 where
  { routeConfig with expectedHash := some 0xcb20c1eb884c258c }
setup_fixed_benchmark runRouteSparse6 where
  { routeConfig with expectedHash := some 0xe471bb0a9f420adf }
setup_fixed_benchmark runRouteSparse8d32 where
  { routeConfig with expectedHash := some 0x9389fe94a31dd629 }
setup_fixed_benchmark runRouteDense2Ref where
  { routeConfig with expectedHash := some 0xa9107530eefd728d }
setup_fixed_benchmark runRouteDense4Ref where
  { routeConfig with expectedHash := some 0xd490dc1c1719be71 }
setup_fixed_benchmark runRouteDense6Ref where
  { routeConfig with expectedHash := some 0x697680df07ce1dbd }
setup_fixed_benchmark runDenseCoprime8Ref where
  { routeConfig with expectedHash := some 0x19ecdbc893ec617b }
setup_fixed_benchmark runRouteSparse2Ref where
  { routeConfig with expectedHash := some 0xa9107530eefd728d }
setup_fixed_benchmark runRouteSparse4Ref where
  { routeConfig with expectedHash := some 0xd490dc1c1719be71 }
setup_fixed_benchmark runRouteSparse6Ref where
  { routeConfig with expectedHash := some 0x697680df07ce1dbd }
setup_fixed_benchmark runSparseCoprime8Ref where
  { routeConfig with expectedHash := some 0x19ecdbc893ec617b }
setup_fixed_benchmark runRouteSparse8d32Ref where
  { routeConfig with expectedHash := some 0x19ecdbc893ec617b }
/-- The route-1 certificate of a reduced coprime pair, cached for the replay arm. -/
def coprimeCert {n : Nat} (input : P n Int × P n Int) :
    Option (P n Int × P n Int × GcdCert n Int Mono.lex) := do
  let reduced ← structuralReduction? input.1 input.2
  let cert ← (intFastProposal GcdConfig.default reduced.left reduced.right).cert?
  return (reduced.left, reduced.right, cert)

initialize denseCoprime8Cert :
    IO.Ref (Option (Option (P 8 Int × P 8 Int × GcdCert 8 Int Mono.lex))) ← IO.mkRef none
initialize sparseCoprime8Cert :
    IO.Ref (Option (Option (P 8 Int × P 8 Int × GcdCert 8 Int Mono.lex))) ← IO.mkRef none

/-- One `checkGcd` replay of the cached route-1 certificate. -/
def runDenseCoprime8Check (_ : Unit) : IO UInt64 := do
  match ← getCached denseCoprime8Cert fun _ =>
      coprimeCert (requireCoprimeRoute (denseRouteCoprime 8)) with
  | none => throw <| IO.userError "no route-1 certificate"
  | some (f, h, cert) => return hash (checkGcd f h cert)

/-- One `checkGcd` replay of the cached route-1 certificate. -/
def runSparseCoprime8Check (_ : Unit) : IO UInt64 := do
  match ← getCached sparseCoprime8Cert fun _ =>
      coprimeCert (requireCoprimeRoute (sparseRouteCoprime 8 128)) with
  | none => throw <| IO.userError "no route-1 certificate"
  | some (f, h, cert) => return hash (checkGcd f h cert)

/-- Phase arms of the route-1 pipeline, each including the structural
reduction: the one-step-remainder prepass that declines, and the unchecked
route-1 proposal, whose certificate the dispatcher replays. -/
def phase {n : Nat} (input : P n Int × P n Int) (which : Bool) : UInt64 :=
  match structuralReduction? input.1 input.2 with
  | none => 0
  | some reduced =>
      if which then
        hash (remainderCert? reduced.left reduced.right).isSome
      else
        match (intFastProposal GcdConfig.default reduced.left reduced.right).cert? with
        | none => 0
        | some cert => checksum cert.gcd

def runDenseCoprime8Prepass (_ : Unit) : IO UInt64 := do
  let input ← getCached denseCoprime8 fun _ => requireCoprimeRoute (denseRouteCoprime 8)
  return phase input true
def runDenseCoprime8Proposal (_ : Unit) : IO UInt64 := do
  let input ← getCached denseCoprime8 fun _ => requireCoprimeRoute (denseRouteCoprime 8)
  return phase input false
def runSparseCoprime8Prepass (_ : Unit) : IO UInt64 := do
  let input ← getCached routeSparse8 fun _ => requireCoprimeRoute (sparseRouteCoprime 8 128)
  return phase input true
def runSparseCoprime8Proposal (_ : Unit) : IO UInt64 := do
  let input ← getCached routeSparse8 fun _ => requireCoprimeRoute (sparseRouteCoprime 8 128)
  return phase input false

setup_fixed_benchmark runDenseCoprime8Prepass where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runDenseCoprime8Proposal where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runSparseCoprime8Prepass where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runSparseCoprime8Proposal where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runDenseCoprime8Check where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runSparseCoprime8Check where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }

/- Reference arms for the route-1 target: the coprime ratio is the route-1
median over these. They carry no verdict of their own. -/
setup_fixed_benchmark runDenseCoprime8Eval where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }
setup_fixed_benchmark runSparseCoprime8Eval where
  { repeats := 5, maxSecondsPerCall := 4.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }

/- Brown's `O(D)` count omits the cost of every image gcd, interpolation, CRT,
and checked replay.  The attempted `3d5, 3d10, 3d20, 4d5, 5d5` grid varies
several of those costs at once, and no published bound covers this concrete
pipeline. The fixed registration uses `5d5`; 50 s is 3.04× its clean 16.466 s median. -/
setup_fixed_benchmark runDenseGcd5d5 where
  mode3Config 0xbd6798d21ee1b1e0 90.0

/- The sparse family reaches the dispatcher's Zippel route.  Its probe count
omits the cost of each image gcd and Vandermonde solve, and degree-only
endpoints do not control coefficient size.  The fixed registration uses the
complete `5d16` call; the 4 s ceiling dates from the dense PRS fallback this
input reached before the Zippel route, which runs it in about 20 ms.
`8d16` and `12d16` extend the arity axis; their 1 s and 2 s ceilings are 9.1×
and 6.1× their paired medians, 110 ms and 329 ms. -/
setup_fixed_benchmark runSparseStress5d16 where
  mode3Config 0xbd6798d21ee1b1e0 20.0
setup_fixed_benchmark runSparseStress8d16 where
  mode3Config 0xc98beef9ed877616 20.0
setup_fixed_benchmark runSparseStress12d16 where
  mode3Config 0xccb4f856deae8744 20.0

/- Rational lifting adds denominator scans and scaling to a dispatcher whose
integer-route probe costs are already unmodelled.  The attempted five-shape
grid changes arity, dense size, and coefficient work together, and no cited
upper bound covers the profiled rational producer. The fixed registration pins `5d5`; 10 s is
3.10× its clean 3.230 s median. -/
setup_fixed_benchmark runRationalGcd5d5 where
  mode3Config 0xcb197b68a2a27c66 45.0

/- Yun performs one dispatcher-dependent gcd per level and variable.  The
attempted multiplicity patterns vary arity, factor count, and missing levels,
so `n * M` probe count is not a wall model; no cited bound covers the gcd work.
The fixed registration pins the hardest observed `3m1-to-5` input; 8 s is 3.33× its clean
2.405 s median. -/
setup_fixed_benchmark runSquarefree3m1to5 where
  mode3Config 0x664d8f4f4d3e40ef 20.0

/-! # Second sizes

Each fixed-budget family above has a second canonical size, so the record
holds time and memory at two points of its range. The performance report
compares the growth between them with the family's source operation bound:
the SPEC's probe count times the cost of one image evaluation and one image
gcd. -/

initialize denseGcd4d5B : IO.Ref (Option (P 4 Int × P 4 Int)) ← IO.mkRef none
initialize sparseStress5d64 : IO.Ref (Option (P 5 Int × P 5 Int)) ← IO.mkRef none
initialize rationalGcd4d5B : IO.Ref (Option (P 4 Rat × P 4 Rat)) ← IO.mkRef none
initialize squarefree3m1to3 : IO.Ref (P 3 Int) ←
  IO.mkRef (squarefreeShape 3 [1, 2, 3])

def runDenseGcd4d5 (_ : Unit) : IO UInt64 := do
  return runBrownPair (← getCached denseGcd4d5B fun _ => denseGcd 4 5)
def runSparseStress5d64 (_ : Unit) : IO UInt64 := do
  return runIntPair (← getCached sparseStress5d64 fun _ => sparseGapGcd 5 64)
def runRationalGcd4d5 (_ : Unit) : IO UInt64 := do
  return runRatPair (← getCached rationalGcd4d5B fun _ => rationalGcd 4 5)
def runSquarefree3m1to3 (_ : Unit) : IO UInt64 := do
  return runSquarefree (← squarefree3m1to3.get)

def secondConfig : LeanBench.FixedBenchmarkConfig :=
  { repeats := 3, maxSecondsPerCall := 60.0, warmupFirstIter := true,
    tags := #[scheduledHardwareTag] }

setup_fixed_benchmark runDenseGcd4d5 where
  { secondConfig with expectedHash := some 0xa56be5fdc3e32b20 }
setup_fixed_benchmark runSparseStress5d64 where
  { secondConfig with expectedHash := some 0xbd6798d21ee1b1e0 }
setup_fixed_benchmark runRationalGcd4d5 where
  { secondConfig with expectedHash := some 0x7a6eed34dac1cd4b }
setup_fixed_benchmark runSquarefree3m1to3 where
  { secondConfig with expectedHash := some 0x7c3aaf8518381ec6 }

/-! # Degree and pattern endpoints

The SPEC's dense and rational families range over degree 5 to 20, and its
squarefree family includes the pattern `2,3,5,7` in five variables. These
registrations hold the arity at 3 and raise the cofactor degree from 5 to 10
and 20, and add the five-variable pattern on `squarefreeStress5`. -/

initialize denseGcd3d10 : IO.Ref (Option (P 3 Int × P 3 Int)) ← IO.mkRef none
initialize denseGcd3d20 : IO.Ref (Option (P 3 Int × P 3 Int)) ← IO.mkRef none
initialize rationalGcd3d10 : IO.Ref (Option (P 3 Rat × P 3 Rat)) ← IO.mkRef none
initialize rationalGcd3d20 : IO.Ref (Option (P 3 Rat × P 3 Rat)) ← IO.mkRef none
initialize squarefree5m2357 : IO.Ref (Option (P 5 Int)) ← IO.mkRef none

def runDenseGcd3d5 (_ : Unit) : IO UInt64 := do
  return runBrownPair (← denseGcd3d5.get)
def runRationalGcd3d5 (_ : Unit) : IO UInt64 := do
  return runRatPair (← rationalGcd3d5.get)
def runDenseGcd3d10 (_ : Unit) : IO UInt64 := do
  return runBrownPair (← getCached denseGcd3d10 fun _ => denseGcd 3 10)
def runDenseGcd3d20 (_ : Unit) : IO UInt64 := do
  return runBrownPair (← getCached denseGcd3d20 fun _ => denseGcd 3 20)
def runRationalGcd3d10 (_ : Unit) : IO UInt64 := do
  return runRatPair (← getCached rationalGcd3d10 fun _ => rationalGcd 3 10)
def runRationalGcd3d20 (_ : Unit) : IO UInt64 := do
  return runRatPair (← getCached rationalGcd3d20 fun _ => rationalGcd 3 20)
def runSquarefree5m2357 (_ : Unit) : IO UInt64 := do
  return runSquarefree (← getCached squarefree5m2357 fun _ => squarefreeStress5)

setup_fixed_benchmark runDenseGcd3d5 where
  { secondConfig with expectedHash := some 0x4a63cc50df074eb4 }
setup_fixed_benchmark runRationalGcd3d5 where
  { secondConfig with expectedHash := some 0x13101c4072427dd1 }
setup_fixed_benchmark runDenseGcd3d10 where
  { secondConfig with expectedHash := some 0x4a63cc50df074eb4 }
setup_fixed_benchmark runDenseGcd3d20 where
  { secondConfig with expectedHash := some 0x4a63cc50df074eb4 }
setup_fixed_benchmark runRationalGcd3d10 where
  { secondConfig with expectedHash := some 0x13101c4072427dd1 }
setup_fixed_benchmark runRationalGcd3d20 where
  { secondConfig with expectedHash := some 0x13101c4072427dd1 }
setup_fixed_benchmark runSquarefree5m2357 where
  { secondConfig with expectedHash := some 0x4f644b92da420b36 }
end Hex.MvGcdBench.Matrix
