/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBerlekampZassenhaus.Factorization
public meta import HexBerlekampZassenhaus.Factorization

public section

/-! # Ticked twins of the factorization route

`ZPoly.factorizeM tick` repeats `ZPoly.factorize` with a caller-supplied `tick` run
before each leaf of the classical subset recombination, before each Frobenius power,
column, pivot and split of the modular factorizations of prime selection, before
each Gram row, Schur entry, size reduction and swap of the lattice recombination's
LLL reduction, and before each stage of the route, so a caller in `CoreM` can raise
the heartbeat error inside a recombination search that would otherwise run
uninterrupted (`x ^ 1000 + 1`, whose modular factorization has many more factors
than the integer one, is one). Each docstring names its pure twin. The lattice
recombination twin `runLatticePlanM` is proved equal to `runLatticePlan` at `Id`
(`runLatticePlanM_id`); the twins here are not, so their factorizations are
untrusted: callers reach users only through a checker of the final answer, such as
`MvFactor.checkDecomp`. -/

namespace Hex

/-- Ticked twin of `scanDirectCombinations`, running `tick` at each node of the traversal. -/
def scanDirectCombinationsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (lift : LiftSupport basis) (image : TargetImage target)
    (head : DirectLiftedIndex basis) :
    (xs : List (DirectLiftedIndex basis)) → (choose : Nat) →
      (selectedRev rejectedRev : List (DirectLiftedIndex basis)) →
      (selectedDegree : Nat) → (selectedTrail : Int) →
      m (DirectLevelResult basis)
  | xs, 0, selectedRev, rejectedRev, selectedDegree, selectedTrail => do
      tick
      pure (directLeaf coreLc target image basis lift.modulus head xs
        selectedRev rejectedRev selectedDegree selectedTrail)
  | [], _ + 1, _, _, _, _ => pure (.exhausted 0)
  | x :: xs, choose + 1, selectedRev, rejectedRev,
      selectedDegree, selectedTrail => do
      -- An inner node ticks too: a level wider than the remaining tail still walks
      -- both branches down to the empty list before it is exhausted.
      tick
      match ← scanDirectCombinationsM tick coreLc target basis lift image head xs choose
          (x :: selectedRev) rejectedRev
          (selectedDegree + lift.degree x)
          (selectedTrail * lift.trail x % lift.modulus.int) with
      | .found split tried => pure (.found split tried)
      | .exhausted triedLeft =>
          match ← scanDirectCombinationsM tick coreLc target basis lift image head xs
              (choose + 1) selectedRev (x :: rejectedRev) selectedDegree
              selectedTrail with
          | .found split triedRight => pure (.found split (triedLeft + triedRight))
          | .exhausted triedRight => pure (.exhausted (triedLeft + triedRight))

/-- Ticked twin of `scanDirectLevel`. -/
def scanDirectLevelM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (head : DirectLiftedIndex basis)
    (tail : List (DirectLiftedIndex basis)) (tailCard : Nat) :
    m (DirectLevelResult basis) := do
  tick
  let lift := liftSupport basis
  scanDirectCombinationsM tick coreLc target basis lift (targetImage target) head tail
    tailCard [] []
    (lift.degree head) (lift.trail head % lift.modulus.int)

/-- Ticked twin of `findDirectHead`. -/
def findDirectHeadM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (head : DirectLiftedIndex basis)
    (tail : List (DirectLiftedIndex basis)) :
    (levels : List Nat) → (budget candidates : Nat) →
      (completed : Array Nat) → m (DirectHeadResult basis)
  | [], budget, candidates, completed =>
      pure (.declined .invalidCandidate budget candidates completed)
  | level :: levels, budget, candidates, completed => do
      let levelCost := Nat.choose tail.length level
      if levelCost > budget then
        pure (.declined .subsetBudget budget candidates completed)
      else
        match ← scanDirectLevelM tick coreLc target basis head tail level with
        | .found split tried =>
            pure (.found split (budget - tried) (candidates + tried) completed)
        | .exhausted tried =>
            findDirectHeadM tick coreLc target basis head tail levels
              (budget - tried) (candidates + tried) (completed.push level)

/-- Ticked twin of `searchDirectAux`. -/
def searchDirectAuxM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (coreLc : Int) (basis : LiftData) :
    Nat → ZPoly → List (DirectLiftedIndex basis) → Nat →
      ClassicalStats → m DirectSearchResult
  | 0, _, _, budget, stats => pure (.declined .liftFailure budget stats)
  | fuel + 1, target, localFactors, budget, stats =>
      if target = 1 then
        pure (.factored [] budget stats)
      else
        match localFactors with
        | [] => pure (.declined .liftFailure budget stats)
        | head :: tail => do
            match ← findDirectHeadM tick coreLc target basis head tail
                (List.range (tail.length + 1)) budget 0 #[] with
            | .declined reason budget' candidates completed =>
                pure (.declined reason budget'
                  { stats with
                    candidatesTried := stats.candidatesTried + candidates
                    completedLevels := stats.completedLevels ++ completed })
            | .found split budget' candidates completed =>
                let stats' :=
                  { stats with
                    candidatesTried := stats.candidatesTried + candidates
                    completedLevels := stats.completedLevels ++ completed }
                match ← searchDirectAuxM tick coreLc basis fuel split.quotient
                    split.remaining budget' stats' with
                | .factored factors budget'' stats'' =>
                    pure (.factored (split.candidate :: factors) budget'' stats'')
                | .declined reason budget'' stats'' =>
                    pure (.declined reason budget'' stats'')

/-- Ticked twin of `searchDirect`. -/
def searchDirectM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (budget : Nat := defaultSubsetBudget) (stats : ClassicalStats := {}) :
    m DirectSearchResult :=
  searchDirectAuxM tick coreLc basis (basis.liftedFactors.size + 1)
    target (List.finRange basis.liftedFactors.size) budget stats

/-- Ticked twin of `factorDirectCoreOfPlan`, running `tick` through the Hensel lift
(`directLiftDataM`) and the recombination search. -/
def factorDirectCoreOfPlanM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (core : SquareFreeInput) (modular : DirectPrimePlan core)
    (budget : Nat := defaultSubsetBudget) :
    m ClassicalOutcome := do
  tick
  let liftPlan := directLiftPlan core modular
  let basis ← ZPoly.directLiftDataM tick core.poly liftPlan.coeffBound modular.data
  let initialStats : ClassicalStats :=
    { prime := modular.prime
      primeProbes := modular.probes.size
      liftedFactorCount := basis.liftedFactors.size
      henselLifts := 1 }
  match ← searchDirectM tick (DensePoly.leadingCoeff core.poly) core.poly basis
      budget initialStats with
  | .declined reason _ stats => pure (.declined reason stats)
  | .factored factors _ stats =>
      tick
      pure <| if validDirectFactors core.poly factors then
        .factored factors.toArray stats
      else
        .declined .invalidCandidate stats

/-- Ticked twin of `runClassicalPlan`. -/
def runClassicalPlanM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (f : ZPoly)
    (modular : DirectPrimePlan
      (SquareFreeInput.ofNormalized (normalizeForFactor f))) : m (ClassicalRun f) := do
  let normalized := normalizeForFactor f
  let core := SquareFreeInput.ofNormalized normalized
  match ← factorDirectCoreOfPlanM tick core modular with
  | .factored coreFactors stats =>
      pure { factors := some (reassemblePolynomialFactors normalized coreFactors)
             trace := { method := .classical, classical := stats }
             modular := some modular }
  | .declined reason stats =>
      pure { factors := none
             trace :=
               { method := .classical
                 classicalDecline := some reason
                 classical := stats }
             modular := some modular }

/-- Ticked twin of `probeDegreePattern?`, through `Berlekamp.scoutDegreePatternM`. -/
def probeDegreePatternM {m : Type → Type} [Monad m] (tick : m PUnit)
    (f : ZPoly) (c : SmallPrimeCandidate) (target : Nat) :
    m (Option Berlekamp.DegreePattern) :=
  letI := c.bounds
  if isGoodPrime f c.m then
    let fModP := ZPoly.modP c.m f
    if hzero : fModP.isZero = false then
      some <$> Berlekamp.scoutDegreePatternM tick (monicModularImage fModP)
        (monicModularImage_monic c.prime fModP hzero) target
    else
      pure none
  else
    pure none

/-- Ticked twin of `scoutBetterPattern`, running `tick` before each scouted candidate. -/
def scoutBetterPatternM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (core : SquareFreeInput) :
    Nat → List SmallPrimeCandidate → ScoutIncumbent →
      Option PrimeDegreePattern → m (Option PrimeDegreePattern)
  | 0, _, _, best => pure best
  | _, [], _, best => pure best
  | fuel + 1, candidate :: candidates, inc, best =>
      if scoutPays core inc candidate.m (fuel + 1) then do
        tick
        match ← probeDegreePatternM tick core.poly candidate inc.degrees.size with
        | none => scoutBetterPatternM tick core (fuel + 1) candidates inc best
        | some pattern =>
            if pattern.complete then
              let candidateScore :=
                directDegreeScore core candidate.m pattern.separated
              if scoreBetter inc.score candidateScore then
                scoutBetterPatternM tick core fuel candidates
                  ⟨candidate.m, pattern.separated, candidateScore⟩
                  (some ⟨candidate, pattern.separated⟩)
              else
                scoutBetterPatternM tick core fuel candidates inc best
            else
              scoutBetterPatternM tick core fuel candidates inc best
      else
        pure best

/-- Ticked twin of `planOfScout`. -/
def planOfScoutM {m : Type → Type} [Monad m] (tick : m PUnit)
    (core : SquareFreeInput) (first : DirectPrimeProbe core) :
    Option PrimeDegreePattern → m (DirectPrimePlan core)
  | none => pure (DirectPrimePlan.ofSelection first #[])
  | some scouted => do
      match ← probePrimeDataM tick core.poly scouted.candidate with
      | none => pure (DirectPrimePlan.ofSelection first #[])
      | some data =>
          pure (DirectPrimePlan.ofSelection
            (DirectPrimeProbe.ofData core scouted.candidate data) #[first])

/-- Ticked twin of `firstDirectPlan?`, running `tick` before each candidate. -/
def firstDirectPlanM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (core : SquareFreeInput) :
    List SmallPrimeCandidate → m (Option (DirectPrimePlan core))
  | [] => pure none
  | candidate :: candidates => do
      tick
      match ← probePrimeDataM tick core.poly candidate with
      | none => firstDirectPlanM tick core candidates
      | some data =>
          let first := DirectPrimeProbe.ofData core candidate data
          let scouted ← scoutBetterPatternM tick core scoutFuel candidates
            ⟨candidate.m, first.factorDegrees, directProbeScore core first⟩ none
          some <$> planOfScoutM tick core first scouted

/-- Ticked twin of `directPrimePlan?`. -/
def directPrimePlanM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (core : SquareFreeInput) : m (Option (DirectPrimePlan core)) :=
  firstDirectPlanM tick core (smallPrimeCandidates ++ extendedSmallPrimeCandidates)

/-- Ticked twin of the `planned` branch of `ClassicalInput.beforeProposal`. -/
def runPlannedM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly)
    (modular : DirectPrimePlan
      (SquareFreeInput.ofNormalized (normalizeForFactor f))) : m (ClassicalRun f) :=
  if proposalEligible (normalizeForFactor f).squareFreeCore
      modular.data.factorsModP.size ∧
      (normalizeForFactor f).squareFreeCore = f then
    pure { factors := none
           trace :=
             { method := .classical
               classicalDecline := some .largeSupport
               classical :=
                 { prime := modular.prime
                   primeProbes := modular.probes.size
                   liftedFactorCount := modular.data.factorsModP.size } }
           modular := some modular }
  else
    runClassicalPlanM tick f modular

/-- Ticked twin of `routeClassical`: `classicalInput` followed by
`ClassicalInput.beforeProposal`, with prime selection through `directPrimePlanM`. -/
def routeClassicalM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly) :
    m (ClassicalRun f) := do
  tick
  let normalized := normalizeForFactor f
  if normalized.squareFreeCore.natDegree = 0 then
    pure { factors := some
             (reassemblePolynomialFactors normalized #[normalized.squareFreeCore])
           trace := { method := .constant } }
  else
    match quadraticIntegerRootFactors? normalized.squareFreeCore with
    | some coreFactors =>
        pure { factors := some (reassemblePolynomialFactors normalized coreFactors)
               trace := { method := .quadratic } }
    | none =>
        match ← directPrimePlanM tick (SquareFreeInput.ofNormalized normalized) with
        | none =>
            pure { factors := none
                   trace :=
                     { method := .classical
                       classicalDecline := some .noGoodPrime } }
        | some modular =>
            tick
            if quadraticNormCertified normalized.squareFreeCore
                modular.data.factorsModP.size then
              pure { factors := some
                       (reassemblePolynomialFactors normalized
                         #[normalized.squareFreeCore])
                     trace :=
                       { method := .quadraticNorm
                         classical :=
                           { prime := modular.prime
                             primeProbes := modular.probes.size
                             liftedFactorCount := modular.data.factorsModP.size } } }
            else
              runPlannedM tick f modular

/-- Ticked twin of `runFactor`: the classical route and the lattice recombination
(`runLatticePlanM`) are ticked, and `tick` runs before the product check and before
the proposal replay and trial-division fallbacks, which run unticked. -/
def runFactorM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly) : m FactorRun := do
  let run ← routeClassicalM tick f
  tick
  match run.factors with
  | some factors =>
      let φ := factorizationOfFactors f factors
      if Factorization.product φ = f then
        pure { factors, trace := run.trace }
      else
        tick
        pure { factors :=
                 factorTrialFactorsWithBound f (ZPoly.defaultFactorCoeffBound f)
               trace := { run.trace with method := .trial } }
  | none =>
      match run.modular with
      | some modular =>
          if proposalEligible (normalizeForFactor f).squareFreeCore
              modular.data.factorsModP.size then
            if hcore : (normalizeForFactor f).squareFreeCore = f then
              let proposal := proposeFactorization f hcore modular
              match proposal.1 with
              | some result =>
                  pure { factors := result.factors
                         trace :=
                           { method := .replay
                             classicalDecline := run.trace.classicalDecline
                             classical := proposal.2.classical } }
              | none =>
                  tick
                  runLatticePlanM tick f run.trace modular
            else
              runLatticePlanM tick f run.trace modular
          else
            runLatticePlanM tick f run.trace modular
      | none =>
          pure { factors :=
                   factorTrialFactorsWithBound f (ZPoly.defaultFactorCoeffBound f)
                 trace := { run.trace with method := .trial } }

/-- Ticked twin of `ZPoly.factorize`. -/
def ZPoly.factorizeM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly) :
    m Factorization := do
  let run ← runFactorM tick f
  pure (factorizationOfFactors f run.factors)

-- With `tick = pure ()` the twin returns the factorization of `ZPoly.factorize`.
#guard
  let f : ZPoly := DensePoly.ofCoeffs ((Array.replicate 49 (0 : Int)).set! 0 (-1) |>.set! 48 1)
  (Id.run (ZPoly.factorizeM (pure ()) f)).factors == (ZPoly.factorize f).factors
#guard
  let f : ZPoly := DensePoly.ofCoeffs #[-6, 11, -6, 1] * DensePoly.ofCoeffs #[1, 0, 1]
  (Id.run (ZPoly.factorizeM (pure ()) f)).factors == (ZPoly.factorize f).factors
#guard
  let f : ZPoly := DensePoly.ofCoeffs ((Array.replicate 65 (0 : Int)).set! 0 1 |>.set! 64 1)
  (Id.run (ZPoly.factorizeM (pure ()) f)).factors == (ZPoly.factorize f).factors

end Hex
