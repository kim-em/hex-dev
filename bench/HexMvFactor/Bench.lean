/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor
public import HexMvFactor.Families
public import HexMvFactor.Flint
public import LeanBench

public section

/-!
Native benchmark registrations for `hex-mv-factor`.

The ten families of the SPEC's "Benchmarking" section (inputs in
`HexMvFactor.Families`). Every registration is a fixed rung: the families
change several costs at once as their size moves (point search, univariate
factorization, lifting and recombination), and the SPEC gives probe counts
rather than a wall-time model for any of them, so the rungs record
representative time at several sizes and make no scaling claim. Each timed
body hashes the canonical answer (content, and factors made positive and
sorted), so the expected hash pins the factorization.

The dense-EEZ and repeated-factor rungs have a FLINT `fmpz_mpoly_factor` arm
with the same canonical answer, so `compare` checks agreement as well as
reporting the ratio; that is the SPEC's performance target. FLINT is recorded for
orientation on the other families, where it runs routes this library does
not have. Registrations tagged `scheduled-hardware` are the scientific and
comparator rungs; the merge-gated `verify` runs only the untagged smoke rungs.
-/

namespace Hex.MvFactorBench

open Hex
open Hex.MvPoly
open Hex.MvFactor

/-! # Inputs, built at startup outside every timed region -/

initialize dense2r2e2 : IO.Ref (P 2) ← IO.mkRef (denseEez 1 2 2)
initialize dense2r2e4 : IO.Ref (P 2) ← IO.mkRef (denseEez 1 2 4)
initialize dense2r2e6 : IO.Ref (P 2) ← IO.mkRef (denseEez 1 2 6)
initialize dense2r3e4 : IO.Ref (P 2) ← IO.mkRef (denseEez 1 3 4)
initialize dense3r2e2 : IO.Ref (P 3) ← IO.mkRef (denseEez 2 2 2)
initialize dense3r2e3 : IO.Ref (P 3) ← IO.mkRef (denseEez 2 2 3)
initialize dense3r2e4 : IO.Ref (P 3) ← IO.mkRef (denseEez 2 2 4)
initialize dense4r2e2 : IO.Ref (P 4) ← IO.mkRef (denseEez 3 2 2)
initialize dense4r2e3 : IO.Ref (P 4) ← IO.mkRef (denseEez 3 2 3)

initialize leading2 : IO.Ref (P 2) ← IO.mkRef (nonconstantLeading 1 2)
initialize leading3 : IO.Ref (P 3) ← IO.mkRef (nonconstantLeading 2 2)

initialize count2 : IO.Ref (P 2) ← IO.mkRef (factorCount 2)
initialize count4 : IO.Ref (P 2) ← IO.mkRef (factorCount 4)
initialize count6 : IO.Ref (P 2) ← IO.mkRef (factorCount 6)
initialize count8 : IO.Ref (P 2) ← IO.mkRef (factorCount 8)

initialize recomb1 : IO.Ref (P 2) ← IO.mkRef (recombination 1)
initialize recomb2 : IO.Ref (P 2) ← IO.mkRef (recombination 2)
initialize recomb3 : IO.Ref (P 2) ← IO.mkRef (recombination 3)

initialize points : IO.Ref (P 2) ← IO.mkRef pointDifficulty

initialize coeff16 : IO.Ref (P 2) ← IO.mkRef (coefficientSize 16)
initialize coeff64 : IO.Ref (P 2) ← IO.mkRef (coefficientSize 64)
initialize coeff256 : IO.Ref (P 2) ← IO.mkRef (coefficientSize 256)

initialize choice : IO.Ref (P 2) ← IO.mkRef mainChoice

initialize irredDense : IO.Ref (P 2) ← IO.mkRef (irreducibleDense 1 4)
initialize irredKron : IO.Ref (P 2) ← IO.mkRef kronOnly

initialize repeated2e2m21 : IO.Ref (P 2) ← IO.mkRef (repeated 1 2 [2, 1])
initialize repeated2e4m21 : IO.Ref (P 2) ← IO.mkRef (repeated 1 4 [2, 1])
initialize repeated3e2m21 : IO.Ref (P 3) ← IO.mkRef (repeated 2 2 [2, 1])
initialize repeated3e2m3 : IO.Ref (P 3) ← IO.mkRef (repeated 2 2 [3])
initialize repeated3e1m123 : IO.Ref (P 3) ← IO.mkRef (repeated 2 1 [1, 2, 3])
initialize repeated3e3m21 : IO.Ref (P 3) ← IO.mkRef (repeated 2 3 [2, 1])
initialize repeated4e1m21 : IO.Ref (P 4) ← IO.mkRef (repeated 3 1 [2, 1])
initialize repeated4e1m123 : IO.Ref (P 4) ← IO.mkRef (repeated 3 1 [1, 2, 3])
initialize repeated4e2m21 : IO.Ref (P 4) ← IO.mkRef (repeated 3 2 [2, 1])

initialize sparse4 : IO.Ref (P 3) ← IO.mkRef (sparse 4)
initialize sparse8 : IO.Ref (P 3) ← IO.mkRef (sparse 8)

/-! # Hex arms -/

def runDense2r2e2 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense2r2e2.get)
def runDense2r2e4 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense2r2e4.get)
def runDense2r2e6 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense2r2e6.get)
def runDense2r3e4 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense2r3e4.get)
def runDense3r2e2 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense3r2e2.get)
def runDense3r2e3 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense3r2e3.get)
def runDense3r2e4 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense3r2e4.get)
def runDense4r2e2 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense4r2e2.get)
def runDense4r2e3 (_ : Unit) : IO Answer := do Flint.hexFactor (← dense4r2e3.get)

def runLeading2 (_ : Unit) : IO Answer := do Flint.hexFactor (← leading2.get)
def runLeading3 (_ : Unit) : IO Answer := do Flint.hexFactor (← leading3.get)

def runCount2 (_ : Unit) : IO Answer := do Flint.hexFactor (← count2.get)
def runCount4 (_ : Unit) : IO Answer := do Flint.hexFactor (← count4.get)
def runCount6 (_ : Unit) : IO Answer := do Flint.hexFactor (← count6.get)
def runCount8 (_ : Unit) : IO Answer := do Flint.hexFactor (← count8.get)

/-- The recombination rungs turn off prime-coordinate points, so every lift
starts at a shell point with more images than factors. -/
def shellsOnly : Config := { Config.default with primePoints := 0 }

def runRecomb1 (_ : Unit) : IO Answer := do Flint.hexFactorWith shellsOnly (← recomb1.get)
def runRecomb2 (_ : Unit) : IO Answer := do Flint.hexFactorWith shellsOnly (← recomb2.get)
def runRecomb3 (_ : Unit) : IO Answer := do Flint.hexFactorWith shellsOnly (← recomb3.get)
/-- The same input at the default configuration, where a prime-coordinate
point with exactly three images is lifted instead. -/
def runRecomb3Default (_ : Unit) : IO Answer := do Flint.hexFactor (← recomb3.get)

def runPoints (_ : Unit) : IO Answer := do Flint.hexFactor (← points.get)

def runCoeff16 (_ : Unit) : IO Answer := do Flint.hexFactor (← coeff16.get)
def runCoeff64 (_ : Unit) : IO Answer := do Flint.hexFactor (← coeff64.get)
def runCoeff256 (_ : Unit) : IO Answer := do Flint.hexFactor (← coeff256.get)

/-! # Repeated factors

Rungs are written as variables, per-factor degree and multiplicities: `3e2m21`
is `f²·g` with `f`, `g` dense of degree 2 in each of 3 variables. Every
squarefree-decomposition gcd that finds a repeated factor is not coprime. -/

def runRepeated2e2m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated2e2m21.get)
def runRepeated2e4m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated2e4m21.get)
def runRepeated3e2m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated3e2m21.get)
def runRepeated3e2m3 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated3e2m3.get)
def runRepeated3e1m123 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated3e1m123.get)
def runRepeated3e3m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated3e3m21.get)
def runRepeated4e1m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated4e1m21.get)
def runRepeated4e1m123 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated4e1m123.get)
def runRepeated4e2m21 (_ : Unit) : IO Answer := do Flint.hexFactor (← repeated4e2m21.get)

def runSparse4 (_ : Unit) : IO Answer := do Flint.hexFactor (← sparse4.get)
def runSparse8 (_ : Unit) : IO Answer := do Flint.hexFactor (← sparse8.get)

/-! # Main-variable choice

`runChoiceRule` is the public `factor?`, which picks `x`. The other two arms
run the same-arity EEZ queue (`factorQueue`, what `factor?` runs after the
content and squarefree passes, which are trivial here) with the main variable
forced: `x`, the larger degree, as the rule picks, and `y`, the smaller one,
as the opposite rule would. All three return the same canonical answer. -/

/-- The lower-arity factorizer `factor?` itself threads into the EEZ queue. -/
def lowerOf (m : Nat) : LowerFactor m := fun p r =>
  match (factorOps m).run Mono.lex Config.default p r with
  | .ok answer => .ok answer
  | .error s => .error ⟨⟨publicFailure s.reason, s.rand⟩, some s.found⟩

def queueAt (i : Fin 2) (f : P 2) : IO Answer :=
  match factorQueue (lowerOf 1) Config.default i (2 * f.totalDegree + 1) [f] []
      Config.default.rand with
  | .ok (factors, _) => return canonical 1 (factors.map fun g => (termsOf g, 1))
  | .error _ => throw <| IO.userError "hex-mv-factor: factorQueue stopped"

def runChoiceRule (_ : Unit) : IO Answer := do Flint.hexFactor (← choice.get)
def runChoiceLarger (_ : Unit) : IO Answer := do queueAt 0 (← choice.get)
def runChoiceSmaller (_ : Unit) : IO Answer := do queueAt 1 (← choice.get)

/-! # Irreducible inputs, `kronecker` off and on -/

def certName : IrredCert 2 Mono.lex → String
  | @IrredCert.degreeOne _ _ _ _ _ _ _ _ => "degreeOne"
  | @IrredCert.image _ _ _ _ _ _ _ _ _ => "image"
  | @IrredCert.embed _ _ _ _ _ _ _ _ _ => "embed"
  | @IrredCert.kronecker _ _ _ _ _ _ => "kronecker"

/-- The certificate constructor, or `none` when no route certifies `f`. -/
def irredWith (kronecker : Bool) (f : P 2) : IO String :=
  match irredCert? { Config.default with kronecker } f with
  | .ok (cert, _) => return certName cert
  | .error _ => return "none"

def runIrredImageOff (_ : Unit) : IO String := do irredWith false (← irredDense.get)
def runIrredImageOn (_ : Unit) : IO String := do irredWith true (← irredDense.get)
def runIrredKronOff (_ : Unit) : IO String := do irredWith false (← irredKron.get)
def runIrredKronOn (_ : Unit) : IO String := do irredWith true (← irredKron.get)

/-! # FLINT arms

The dense-EEZ arms carry the SPEC's performance target. The others record
FLINT for orientation on one representative rung per family: there FLINT's
sparse lifting and its own point and leading-coefficient strategies have no
counterpart in this library, so the ratio checks no shared route. The
coefficient-size family has no FLINT arm: python-flint 0.9.0's
`fmpz_mpoly.factor` raises `OverflowError` while sorting its result when a
factor has a coefficient beyond a C `long`. -/

def runFlintDense2r2e2 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense2r2e2" (← dense2r2e2.get)
def runFlintDense2r2e4 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense2r2e4" (← dense2r2e4.get)
def runFlintDense2r2e6 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense2r2e6" (← dense2r2e6.get)
def runFlintDense2r3e4 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense2r3e4" (← dense2r3e4.get)
def runFlintDense3r2e2 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense3r2e2" (← dense3r2e2.get)
def runFlintDense3r2e3 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense3r2e3" (← dense3r2e3.get)
def runFlintDense3r2e4 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense3r2e4" (← dense3r2e4.get)
def runFlintDense4r2e2 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense4r2e2" (← dense4r2e2.get)
def runFlintDense4r2e3 (_ : Unit) : IO Answer := do
  Flint.flintFactor "dense4r2e3" (← dense4r2e3.get)

/- The repeated-factor rungs carry the same FLINT target as the dense-EEZ
ones. -/
def runFlintRepeated2e2m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated2e2m21" (← repeated2e2m21.get)
def runFlintRepeated2e4m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated2e4m21" (← repeated2e4m21.get)
def runFlintRepeated3e2m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated3e2m21" (← repeated3e2m21.get)
def runFlintRepeated3e2m3 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated3e2m3" (← repeated3e2m3.get)
def runFlintRepeated3e1m123 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated3e1m123" (← repeated3e1m123.get)
def runFlintRepeated3e3m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated3e3m21" (← repeated3e3m21.get)
def runFlintRepeated4e1m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated4e1m21" (← repeated4e1m21.get)
def runFlintRepeated4e1m123 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated4e1m123" (← repeated4e1m123.get)
def runFlintRepeated4e2m21 (_ : Unit) : IO Answer := do
  Flint.flintFactor "repeated4e2m21" (← repeated4e2m21.get)

def runFlintLeading3 (_ : Unit) : IO Answer := do Flint.flintFactor "leading3" (← leading3.get)
def runFlintCount8 (_ : Unit) : IO Answer := do Flint.flintFactor "count8" (← count8.get)
def runFlintRecomb3 (_ : Unit) : IO Answer := do Flint.flintFactor "recomb3" (← recomb3.get)
def runFlintPoints (_ : Unit) : IO Answer := do Flint.flintFactor "points" (← points.get)
def runFlintChoice (_ : Unit) : IO Answer := do Flint.flintFactor "choice" (← choice.get)
def runFlintSparse8 (_ : Unit) : IO Answer := do Flint.flintFactor "sparse8" (← sparse8.get)

/-! # Dense-EEZ phase attribution

`factor?` on a dense subject spends its time in two places: the squarefree
decomposition (`MvPoly.sqfDecomp`, from hex-mv-gcd) and the EEZ split of the
squarefree primitive part (`splitAt` on the selected main variable, which
covers the leading-coefficient factorization, point search, univariate
factorization, lift and recombination). These rungs time each phase alone on
the dense-EEZ subjects, so the gap to FLINT can be attributed. The squarefree
rung calls `MvPoly.intSqfDecomp`, the integer form equal to `sqfDecomp` that
`factor?` runs. -/

def runDenseSqf3r2e2 (_ : Unit) : IO Nat := do
  return (MvPoly.intSqfDecomp (← dense3r2e2.get)).factors.length

/-- `intSqfDecomp` on the repeated-factor subject `3e2m21`. -/
def runRepeatedSqf3e2m21 (_ : Unit) : IO Nat := do
  return (MvPoly.intSqfDecomp (← repeated3e2m21.get)).factors.length

def splitOnce {m : Nat} (f : P (m + 1)) : IO Nat :=
  match splitAt (lowerOf m) Config.default 0 f Config.default.rand with
  | .ok (.atoms factors, _) => return factors.length
  | .ok (.grouped .., _) => return 2
  | .error _ => throw <| IO.userError "hex-mv-factor: splitAt stopped"

def runDenseSplit3r2e2 (_ : Unit) : IO Nat := do splitOnce (← dense3r2e2.get)
def runDenseSplit4r2e2 (_ : Unit) : IO Nat := do splitOnce (← dense4r2e2.get)

/-! # Recombination-stress phase attribution

`runRecomb3` takes many times longer than `runRecomb3Default` on the same
input. These rungs time the phases of the first `splitAt` call on that input
separately, through the public entry points `splitAt` itself runs:
`scoutPoints`, the full lift `tryLift` at the best probe, and the grouping
search `tryRecombine` at that probe. Under `shellsOnly` the best shell probe
has four images for three factors, so the full lift fails to reconstruct and
the grouping search runs; under the default configuration the
prime-coordinate phase supplies a probe with exactly three images, whose full
lift succeeds. The scouting pass and the leading-coefficient decomposition
are computed at startup, so each lift rung times only its lift. -/

/-- The scouting pass of `splitAt` on `f` in the main variable `x₀`, from the
same generator state `splitAt` starts with. -/
def scoutAt (cfg : Config) (f : P 2) : Option (PointSearchResult 1 Mono.lex Mono.lex) :=
  match lowerOf 1 (MvHensel.lcIn 0 Mono.lex f) cfg.rand with
  | .ok (d, r) => some (scoutPoints cfg 0 Mono.lex f d.raw r)
  | .error _ => none

initialize recomb3Shells : IO.Ref (Option (PointSearchResult 1 Mono.lex Mono.lex)) ←
  IO.mkRef (scoutAt shellsOnly (recombination 3))
initialize recomb3Default : IO.Ref (Option (PointSearchResult 1 Mono.lex Mono.lex)) ←
  IO.mkRef (scoutAt Config.default (recombination 3))

/-- The best probe of a stored scouting pass, with the generator state after it. -/
def bestProbe (search : IO.Ref (Option (PointSearchResult 1 Mono.lex Mono.lex))) :
    IO (Probe 1 Mono.lex Mono.lex × Rand) := do
  match ← search.get with
  | some s => match s.accepted with
    | head :: _ => return (head, s.rand)
    | [] => throw <| IO.userError "hex-mv-factor: no admissible probe"
  | none => throw <| IO.userError "hex-mv-factor: leading coefficient not factored"

/-- Code of a full-lift outcome: 0 when the lift fails to reconstruct, otherwise the
number of factors found. -/
def liftCode : Except EezError (Option (ProbeSearch (n := 2) Mono.lex)) → Nat
  | .ok none => 0
  | .ok (some (.found (.atoms fs))) => fs.length
  | .ok (some (.found (.grouped ..))) => 2
  | .ok (some (.declined _)) => 100
  | .error _ => 101

/-- Code of a grouping-search outcome: the number of pieces of the split found. -/
def recombineCode : Except EezError (ProbeSearch (n := 2) Mono.lex) → Nat
  | .ok (.found (.atoms fs)) => fs.length
  | .ok (.found (.grouped ..)) => 2
  | .ok (.declined _) => 100
  | .error _ => 101

/-- Admissible probes found by the scouting pass. -/
def runRecombScout3 (_ : Unit) : IO Nat := do
  return ((scoutAt shellsOnly (← recomb3.get)).map (·.accepted.length)).getD 0
def runRecombScout3Default (_ : Unit) : IO Nat := do
  return ((scoutAt Config.default (← recomb3.get)).map (·.accepted.length)).getD 0
/-- The full lift at the best probe. -/
def runRecombLift3 (_ : Unit) : IO Nat := do
  let (head, r) ← bestProbe recomb3Shells
  return liftCode (tryLift shellsOnly (0 : Fin 2) (← recomb3.get) head r)
def runRecombLift3Default (_ : Unit) : IO Nat := do
  let (head, r) ← bestProbe recomb3Default
  return liftCode (tryLift Config.default (0 : Fin 2) (← recomb3.get) head r)
/-- The grouping search at the best probe, after its full lift failed. -/
def runRecombGroup3 (_ : Unit) : IO Nat := do
  let (head, r) ← bestProbe recomb3Shells
  return recombineCode (tryRecombine shellsOnly (0 : Fin 2) (← recomb3.get) head r)
/-- The whole first `splitAt` call, for the share of the phases above. -/
def runRecombSplit3 (_ : Unit) : IO Nat := do
  match splitAt (lowerOf 1) shellsOnly 0 (← recomb3.get) shellsOnly.rand with
  | .ok (.atoms factors, _) => return factors.length
  | .ok (.grouped .., _) => return 2
  | .error _ => throw <| IO.userError "hex-mv-factor: splitAt stopped"

/-! # Registrations -/

/-- Merge-gated smoke rungs: each completes in milliseconds. -/
def smoke (hash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 3, maxSecondsPerCall := 30.0, minTotalSeconds := 0.05,
    expectedHash := some hash }

/-- Scientific rungs, run manually on the shared host. -/
def scientific (hash : UInt64) : LeanBench.FixedBenchmarkConfig :=
  { repeats := 5, maxSecondsPerCall := 60.0, minTotalSeconds := 0.2,
    expectedHash := some hash, tags := #[scheduledHardwareTag] }

/- Smoke rungs: the smallest rung of every family. -/
setup_fixed_benchmark runDense2r2e2 where smoke 0xf048e88739ed994e
setup_fixed_benchmark runDenseSplit3r2e2 where smoke 0x0000000000000002
setup_fixed_benchmark runLeading2 where smoke 0xe248253ef7ca5c87
setup_fixed_benchmark runCount2 where smoke 0xdbfdad5a26d6a1a9
setup_fixed_benchmark runRecomb1 where smoke 0xcb826ac5aa4150af
setup_fixed_benchmark runPoints where smoke 0xcea60c49efd4d3dd
setup_fixed_benchmark runCoeff16 where smoke 0xa28a4b8c7196c2c9
setup_fixed_benchmark runChoiceRule where smoke 0xa66a6a17deb6a3b4
setup_fixed_benchmark runChoiceLarger where smoke 0xa66a6a17deb6a3b4
setup_fixed_benchmark runChoiceSmaller where smoke 0xa66a6a17deb6a3b4
setup_fixed_benchmark runIrredImageOff where smoke 0x1b5af0659b8ee6c1
setup_fixed_benchmark runIrredImageOn where smoke 0x1b5af0659b8ee6c1
setup_fixed_benchmark runIrredKronOff where smoke 0xc7c58c5b47b8937d
setup_fixed_benchmark runIrredKronOn where smoke 0x38b14f1f70136734
setup_fixed_benchmark runSparse4 where smoke 0x8898016825d040d3
setup_fixed_benchmark runRepeated2e2m21 where smoke 0xdd08d684b84903fa

/- Dense EEZ, Hex and FLINT. The four-variable Hex rungs hit the 60 s cap on
the recorded host; their expected hash is FLINT's answer. -/
setup_fixed_benchmark runDense2r2e4 where Flint.hexConfig "dense-eez" 0xf04d669148b62751
setup_fixed_benchmark runDense2r2e6 where Flint.hexConfig "dense-eez" 0x7f5bd5aa82ac4749
setup_fixed_benchmark runDense2r3e4 where Flint.hexConfig "dense-eez" 0x4a05ca70170dbc05
setup_fixed_benchmark runDense3r2e2 where Flint.hexConfig "dense-eez" 0x5a23286608f0646b
setup_fixed_benchmark runDense3r2e3 where Flint.hexConfig "dense-eez" 0xc3578d91d70d6100
setup_fixed_benchmark runDense3r2e4 where Flint.hexConfig "dense-eez" 0x87e42c4d92a0a7cd
setup_fixed_benchmark runDense4r2e2 where Flint.hexConfig "dense-eez" 0xeed879ecaf83b548
setup_fixed_benchmark runDense4r2e3 where Flint.hexConfig "dense-eez" 0x9a93d8d5c293f3ff

setup_fixed_benchmark runFlintDense2r2e2 where Flint.flintConfig "dense-eez" 0xf048e88739ed994e
setup_fixed_benchmark runFlintDense2r2e4 where Flint.flintConfig "dense-eez" 0xf04d669148b62751
setup_fixed_benchmark runFlintDense2r2e6 where Flint.flintConfig "dense-eez" 0x7f5bd5aa82ac4749
setup_fixed_benchmark runFlintDense2r3e4 where Flint.flintConfig "dense-eez" 0x4a05ca70170dbc05
setup_fixed_benchmark runFlintDense3r2e2 where Flint.flintConfig "dense-eez" 0x5a23286608f0646b
setup_fixed_benchmark runFlintDense3r2e3 where Flint.flintConfig "dense-eez" 0xc3578d91d70d6100
setup_fixed_benchmark runFlintDense3r2e4 where Flint.flintConfig "dense-eez" 0x87e42c4d92a0a7cd
setup_fixed_benchmark runFlintDense4r2e2 where Flint.flintConfig "dense-eez" 0xeed879ecaf83b548
setup_fixed_benchmark runFlintDense4r2e3 where Flint.flintConfig "dense-eez" 0x9a93d8d5c293f3ff
setup_fixed_benchmark Flint.runFlintOverhead where Flint.flintConfig "overhead" 0x0000000000000007

/- Repeated factors, Hex and FLINT. -/
setup_fixed_benchmark runRepeated2e4m21 where Flint.hexConfig "repeated" 0x2f24dac3275a6bdd
setup_fixed_benchmark runRepeated3e2m21 where Flint.hexConfig "repeated" 0xfa69f6319ef27cc7
setup_fixed_benchmark runRepeated3e2m3 where Flint.hexConfig "repeated" 0x45997eb1a664c54c
setup_fixed_benchmark runRepeated3e1m123 where Flint.hexConfig "repeated" 0x044124fee8f29ede
setup_fixed_benchmark runRepeated3e3m21 where Flint.hexConfig "repeated" 0x84b26fcedb0fc6e4
setup_fixed_benchmark runRepeated4e1m21 where Flint.hexConfig "repeated" 0x0a3b2654f16b1570
setup_fixed_benchmark runRepeated4e1m123 where Flint.hexConfig "repeated" 0x408e6e179bcdb0e4
setup_fixed_benchmark runRepeated4e2m21 where Flint.hexConfig "repeated" 0x0e24f247a059368c

setup_fixed_benchmark runFlintRepeated2e2m21 where Flint.flintConfig "repeated" 0xdd08d684b84903fa
setup_fixed_benchmark runFlintRepeated2e4m21 where Flint.flintConfig "repeated" 0x2f24dac3275a6bdd
setup_fixed_benchmark runFlintRepeated3e2m21 where Flint.flintConfig "repeated" 0xfa69f6319ef27cc7
setup_fixed_benchmark runFlintRepeated3e2m3 where Flint.flintConfig "repeated" 0x45997eb1a664c54c
setup_fixed_benchmark runFlintRepeated3e1m123 where Flint.flintConfig "repeated" 0x044124fee8f29ede
setup_fixed_benchmark runFlintRepeated3e3m21 where Flint.flintConfig "repeated" 0x84b26fcedb0fc6e4
setup_fixed_benchmark runFlintRepeated4e1m21 where Flint.flintConfig "repeated" 0x0a3b2654f16b1570
setup_fixed_benchmark runFlintRepeated4e1m123 where Flint.flintConfig "repeated" 0x408e6e179bcdb0e4
setup_fixed_benchmark runFlintRepeated4e2m21 where Flint.flintConfig "repeated" 0x0e24f247a059368c

/- Phase attribution for the dense-EEZ gap. -/
setup_fixed_benchmark runDenseSqf3r2e2 where scientific 0x0000000000000001
setup_fixed_benchmark runDenseSplit4r2e2 where scientific 0x0000000000000002
setup_fixed_benchmark runRepeatedSqf3e2m21 where scientific 0x0000000000000002
/- Phase attribution for the recombination-stress gap. The expected hashes are
the outcome codes: four probes; a failed full lift (0) under `shellsOnly` and
three factors under the default; a two-piece split from the grouping search. -/
setup_fixed_benchmark runRecombScout3 where scientific 0x0000000000000004
setup_fixed_benchmark runRecombScout3Default where scientific 0x0000000000000004
setup_fixed_benchmark runRecombLift3 where scientific 0x0000000000000000
setup_fixed_benchmark runRecombLift3Default where scientific 0x0000000000000003
setup_fixed_benchmark runRecombGroup3 where scientific 0x0000000000000002
setup_fixed_benchmark runRecombSplit3 where scientific 0x0000000000000002

/- The other families' larger rungs. -/
setup_fixed_benchmark runLeading3 where scientific 0xec8d44816656f025
setup_fixed_benchmark runCount4 where scientific 0x608264e529a282ee
setup_fixed_benchmark runCount6 where scientific 0x2b6c36f49538a0a7
setup_fixed_benchmark runCount8 where scientific 0x0c8732b4f0d1b4e2
setup_fixed_benchmark runRecomb2 where scientific 0x6633e1f582d29705
setup_fixed_benchmark runRecomb3 where scientific 0x1677e07b2e46c668
setup_fixed_benchmark runRecomb3Default where scientific 0x1677e07b2e46c668
setup_fixed_benchmark runCoeff64 where scientific 0x345a25527c792e35
setup_fixed_benchmark runCoeff256 where scientific 0x094c23b42257e4bd
setup_fixed_benchmark runSparse8 where scientific 0xa31335450d329df7

/- FLINT for orientation on the other families. -/
setup_fixed_benchmark runFlintLeading3 where Flint.flintConfig "leading" 0xec8d44816656f025
setup_fixed_benchmark runFlintCount8 where Flint.flintConfig "factor-count" 0x0c8732b4f0d1b4e2
setup_fixed_benchmark runFlintRecomb3 where Flint.flintConfig "recombination" 0x1677e07b2e46c668
setup_fixed_benchmark runFlintPoints where Flint.flintConfig "points" 0xcea60c49efd4d3dd
setup_fixed_benchmark runFlintChoice where Flint.flintConfig "main-variable" 0xa66a6a17deb6a3b4
setup_fixed_benchmark runFlintSparse8 where Flint.flintConfig "sparse" 0xa31335450d329df7

/-- Verify the untagged smoke rungs; explicit names and the other
subcommands use the standard CLI path. -/
def verifySmokeTargetsOnly : IO UInt32 := do
  let fixed ← LeanBench.allFixedRuntimeEntries
  let names := fixed.filter (fun e => !e.spec.config.tags.contains scheduledHardwareTag)
    |>.map (·.spec.name) |>.toList
  let reports ← LeanBench.verify names
  IO.println (LeanBench.Format.fmtCombinedVerify reports)
  return if reports.passed then 0 else 1

end Hex.MvFactorBench

def main (args : List String) : IO UInt32 :=
  match args with
  | ["verify"] => Hex.MvFactorBench.verifySmokeTargetsOnly
  | _ => LeanBench.Cli.dispatch args
