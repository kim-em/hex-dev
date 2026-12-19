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
before each leaf of the classical subset recombination and of the proposal tier's
peel, before each Frobenius power, column, pivot and split of the modular
factorizations of prime selection, before each Gram row, Schur entry, size reduction
and swap of the native LLL reductions of the lattice recombination and of the
proposal tier's selected-coordinate lattices, and before each stage of the route, so a caller in `CoreM` can raise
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

/-- Ticked twin of `scanDirectSubsets`, running `tick` at each leaf and inner node of the
traversal. -/
def scanDirectSubsetsM {m : Type → Type} [Monad m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (lift : LiftSupport basis) (image : TargetImage target) :
    (xs : List (DirectLiftedIndex basis)) → (choose : Nat) →
      (selectedRev rejectedRev : List (DirectLiftedIndex basis)) →
      (selectedDegree : Nat) → (selectedTrail : Int) →
      m (DirectSubsetLevelResult basis)
  | xs, 0, selectedRev, rejectedRev, selectedDegree, selectedTrail => do
      tick
      pure (scanDirectSubsets coreLc target basis lift image xs 0 selectedRev rejectedRev
        selectedDegree selectedTrail)
  | [], _ + 1, _, _, _, _ => pure (.exhausted {})
  | x :: xs, choose + 1, selectedRev, rejectedRev,
      selectedDegree, selectedTrail => do
      tick
      match ← scanDirectSubsetsM tick coreLc target basis lift image xs choose
          (x :: selectedRev) rejectedRev
          (selectedDegree + lift.degree x)
          (selectedTrail * lift.trail x % lift.modulus.int) with
      | .found split stats => pure (.found split stats)
      | .exhausted leftStats =>
          match ← scanDirectSubsetsM tick coreLc target basis lift image xs (choose + 1)
              selectedRev (x :: rejectedRev) selectedDegree selectedTrail with
          | .found split rightStats => pure (.found split (leftStats.add rightStats))
          | .exhausted rightStats => pure (.exhausted (leftStats.add rightStats))

/-- Ticked twin of `findDirectSubset`, through `scanDirectSubsetsM`. -/
def findDirectSubsetM {m : Type → Type} [Monad m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (lift : LiftSupport basis) (image : TargetImage target)
    (support : List (DirectLiftedIndex basis)) :
    (levels : List Nat) → (budget : Nat) →
      (stats : DirectCandidateStats) →
      (completed : Array Nat) → m (DirectSweepResult basis)
  | [], budget, stats, completed =>
      pure (.stopped .cardinalityCap budget stats completed)
  | level :: levels, budget, stats, completed => do
      let levelCost := Nat.choose support.length level
      if levelCost > budget then
        pure (.stopped .subsetBudget budget stats completed)
      else
        match ← scanDirectSubsetsM tick coreLc target basis lift image support level
            [] [] 0 1 with
        | .found split levelStats =>
            pure (.found split (budget - levelStats.leaves) (stats.add levelStats) completed)
        | .exhausted levelStats =>
            findDirectSubsetM tick coreLc target basis lift image support levels
              (budget - levelStats.leaves) (stats.add levelStats) (completed.push level)

/-- Ticked twin of `peelDirectAux`, through `findDirectSubsetM`. -/
def peelDirectAuxM {m : Type → Type} [Monad m] (tick : m PUnit)
    (coreLc : Int) (basis : LiftData) (lift : LiftSupport basis)
    (repeatLevels : List Nat) :
    Nat → ZPoly → List (DirectLiftedIndex basis) → Array ZPoly → Nat →
      ClassicalStats → List Nat → m (DirectPartialFactorization basis)
  | 0, target, support, factors, budget, stats, levels =>
      pure (peelDirectAux coreLc basis lift repeatLevels 0 target support factors budget
        stats levels)
  | fuel + 1, target, support, factors, budget, stats, levels => do
      tick
      if target = 1 then
        pure (peelDirectAux coreLc basis lift repeatLevels (fuel + 1) target support factors
          budget stats levels)
      else
        match ← findDirectSubsetM tick coreLc target basis lift (targetImage target)
            support levels budget {} #[] with
        | .stopped reason budget' sweepStats completed =>
            pure
              { factors, residual := target, support, budget := budget'
                stats :=
                  { stats with
                    candidatesTried :=
                      stats.candidatesTried + sweepStats.exactDivisions
                    unforced := stats.unforced.add sweepStats
                    unforcedCompletedLevels :=
                      stats.unforcedCompletedLevels ++ completed
                    residualLiftedFactorCount := support.length
                    remainingSubsetBudget := budget'
                    unforcedDecline := some reason } }
        | .found split budget' sweepStats completed =>
            let stats' :=
              { stats with
                candidatesTried :=
                  stats.candidatesTried + sweepStats.exactDivisions
                unforced := stats.unforced.add sweepStats
                unforcedCompletedLevels :=
                  stats.unforcedCompletedLevels ++ completed
                peeledFactorDegrees :=
                  stats.peeledFactorDegrees.push
                    (split.candidate.natDegree)
                peeledSupportSizes :=
                  stats.peeledSupportSizes.push split.selected.length
                peeledComplementSizes :=
                  stats.peeledComplementSizes.push split.remaining.length
                residualLiftedFactorCount := split.remaining.length
                remainingSubsetBudget := budget'
                unforcedDecline := none }
            peelDirectAuxM tick coreLc basis lift repeatLevels fuel split.quotient
              split.remaining (factors.push split.candidate) budget' stats'
              repeatLevels

/-- Ticked twin of `peelDirect`, through `peelDirectAuxM`. -/
def peelDirectM {m : Type → Type} [Monad m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (maxCardinality : Nat := 3) (repeatCardinality : Nat := 2)
    (budget : Nat := defaultSubsetBudget)
    (stats : ClassicalStats := {}) : m (DirectPartialFactorization basis) := do
  tick
  let support := List.finRange basis.liftedFactors.size
  let levels := (List.range maxCardinality).map (· + 1)
  let repeatLevels := (List.range repeatCardinality).map (· + 1)
  peelDirectAuxM tick coreLc basis (liftSupport basis) repeatLevels
    (support.length + 1) target support #[] budget stats levels

/-- Ticked twin of `bhksLeadingLogDerivativeData`, running `tick` before each cut
threshold and each lifted factor's leading CLD coefficients. With `F` the largest
`Int.weigh` of a coefficient of `f`, `n` its degree, `W = a · (log₂ p + 1) / 64 + 1`
the limbs of `p ^ a`, and `w` the number of coordinates, a cut threshold is charged
as in `bhksLatticeBasisM`, and a lifted factor of degree `d` with `G`-limb
coefficients `w` thresholds plus `w · (d · F · G + w · W · G + W · W)`: its `w`
numerator coefficients, quotient recurrences, and the reductions modulo `p ^ a` and cuts
of its `w` entries. -/
def bhksLeadingLogDerivativeDataM {m : Type → Type} [Monad m] [MonadCharge m]
    (tick : m PUnit) (f : ZPoly) (p a : Nat) (liftedFactors : Array ZPoly) (width : Nat) :
    m BhksLeadingLogDerivativeData := do
  let degree := f.natDegree
  let coordinates :=
    ((List.range (min degree width)).map fun i => degree - 1 - i).toArray
  let F := f.toArray.foldl (fun w c => max w (Int.weigh c)) 1
  let lp := p.log2 + 1
  let W := a * lp / 64 + 1
  let B := (degree + degree.log2) / 64 + F + 2
  let threshold := degree * F * F + 2 * F * F * (F.log2 + 1) + 64 * B * B / lp
  let cutThresholds ← coordinates.mapM fun j => do
    MonadCharge.charge threshold
    tick
    pure (bhksCoeffCutThreshold p f j)
  let w := coordinates.size
  let cldRows ← liftedFactors.mapM fun g => do
    let G := g.toArray.foldl (fun w c => max w c.natAbs.log2) 0 / 64 + 1
    MonadCharge.charge
      (w * threshold + w * (g.natDegree * F * G + w * W * G + W * W))
    tick
    pure (cldLeadingCoeffs f p a g width)
  pure { degree, p, precision := a, liftedFactors, coordinates, cutThresholds, cldRows }

/-- Ticked twin of `coordinateProjectedRows`, through `lllM` and
`bhksCutProjectReducedRowsM`. -/
def coordinateProjectedRowsM {m : Type → Type} [Monad m] [MonadCharge m]
    (tick : m PUnit) (L : BhksLatticeBasis)
    (hrows : 1 ≤ L.factorCount + L.coeffWidth) : m BhksProjectedRows := do
  let reduced ← lllM tick MonadCharge.charge L.basis (3 / 4) (by grind) lll_delta_upper hrows
  let reducedRows := reduced.rows.toArray
  let reducedBasis :=
    bhksRowsArrayToMatrix (L.factorCount + L.coeffWidth) reducedRows
  let projectedRows ← bhksCutProjectReducedRowsM tick L reducedBasis
  pure { factorCount := L.factorCount
         coeffWidth := L.coeffWidth
         cutRadiusSq4 := bhksCutRadiusSq4 L
         reducedRowCount := reducedRows.size
         projectedRows }

/-- Ticked twin of `coordinateLatticeProposal`, through `coordinateProjectedRowsM`. -/
def coordinateLatticeProposalM {m : Type → Type} [Monad m] [MonadCharge m]
    (tick : m PUnit) (f : ZPoly) (d : LiftData) (prepared : BhksLeadingLogDerivativeData)
    (width : Nat) : m (Option (Array ZPoly) × CoordinateLatticeStats) := do
  tick
  let L := prepared.coordinateLattice width
  let baseStats : CoordinateLatticeStats :=
    { residualDegree := f.natDegree
      liftedFactorCount := d.liftedFactors.size
      coordinates := prepared.coordinates
      cutThresholds := L.cutThresholds
      dimension := L.factorCount + L.coeffWidth
      henselPrecision := d.k
      maxEntryBits := coordinateLatticeMaxEntryBits L }
  if hrows : 1 ≤ L.factorCount + L.coeffWidth then
    let projected ← coordinateProjectedRowsM tick L hrows
    tick
    let indicators := bhksEquivalenceClassIndicators projected
    let stats :=
      { baseStats with
        reducedRows := projected.reducedRowCount
        projectedRows := projected.projectedRows.size
        indicatorCount := indicators.size
        supportSizes := indicatorSupportSizes indicators }
    if bhksDegenerateIndicatorPartition projected indicators then
      pure (none, stats)
    else
      tick
      match bhksIndicatorCandidates? f d indicators with
      | none => pure (none, stats)
      | some candidates =>
          let stats :=
            { stats with
              candidateDegrees := candidates.map (·.natDegree) }
          tick
          if Array.polyProduct candidates = f then
            pure (some candidates, { stats with accepted := true })
          else
            pure (none, stats)
  else
    pure (none, baseStats)

/-- Ticked twin of `proposeCoordinatePrefixes`, through `coordinateLatticeProposalM`. -/
def proposeCoordinatePrefixesM {m : Type → Type} [Monad m] [MonadCharge m]
    (tick : m PUnit) (f : ZPoly) (d : LiftData) (prepared : BhksLeadingLogDerivativeData) :
    List Nat → Array CoordinateLatticeStats →
      m (Option (Array ZPoly) × Array CoordinateLatticeStats)
  | [], attempts => pure (none, attempts)
  | width :: widths, attempts => do
      let (candidate, stats) ← coordinateLatticeProposalM tick f d prepared width
      let attempts := attempts.push stats
      match candidate with
      | some factors => pure (some factors, attempts)
      | none => proposeCoordinatePrefixesM tick f d prepared widths attempts

/-- Ticked twin of `coordinateLatticeProposals`, through
`bhksLeadingLogDerivativeDataM` and `proposeCoordinatePrefixesM`. -/
def coordinateLatticeProposalsM {m : Type → Type} [Monad m] [MonadCharge m]
    (tick : m PUnit) (f : ZPoly) (d : LiftData) (widths : List Nat)
    (attempts : Array CoordinateLatticeStats) :
    m (Option (Array ZPoly) × Array CoordinateLatticeStats) := do
  let maxWidth := widths.foldl max 0
  let prepared ←
    bhksLeadingLogDerivativeDataM tick f d.p d.k d.liftedFactors maxWidth
  proposeCoordinatePrefixesM tick f d prepared widths attempts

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

/-- `classicalInput f`, with prime selection through `directPrimePlanM`, followed by `run`
on a selected plan. -/
def classicalWithM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly)
    (run : DirectPrimePlan (SquareFreeInput.ofNormalized (normalizeForFactor f)) →
      m (ClassicalRun f)) :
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
              run modular

/-- Ticked twin of `routeClassical`: `classicalInput` followed by
`ClassicalInput.beforeProposal`, with prime selection through `directPrimePlanM`. -/
def routeClassicalM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly) :
    m (ClassicalRun f) :=
  classicalWithM tick f (runPlannedM tick f)

/-- Ticked twin of `runClassical`: `classicalInput` followed by `ClassicalInput.run`,
with prime selection through `directPrimePlanM`. -/
def runClassicalM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) (f : ZPoly) :
    m (ClassicalRun f) :=
  classicalWithM tick f (runClassicalPlanM tick f)

/-- Ticked twin of `replayClassicalList`, through `runClassicalM`. -/
def replayClassicalListM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit) :
    List ZPoly → m (Option (Array ZPoly))
  | [] => pure (some #[])
  | piece :: pieces => do
      match (← runClassicalM tick piece).factors with
      | none => pure none
      | some pieceFactors =>
          match ← replayClassicalListM tick pieces with
          | some factors => pure (some (pieceFactors ++ factors))
          | none => pure none

/-- Ticked twin of `proposeFactorization`: the Hensel lift through `directLiftDataM`,
the peel through `peelDirectM`, the selected-coordinate lattices through
`coordinateLatticeProposalsM` and the replay through `replayClassicalListM`. It returns
the replayed factors, without the proof fields of `ProposedFactorization`. Within one
lattice, the row reduction of the class indicators and the candidate reconstruction each
run between two ticks. -/
def proposeFactorizationM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (f : ZPoly)
    (modular : DirectPrimePlan
      (SquareFreeInput.ofNormalized (normalizeForFactor f))) :
    m (Option (Array ZPoly) × ProposalTrace) := do
  let normalized := normalizeForFactor f
  let core := SquareFreeInput.ofNormalized normalized
  let liftPlan := directLiftPlan core modular
  let lifted ← ZPoly.directLiftDataM tick core.poly liftPlan.coeffBound modular.data
  let initialStats : ClassicalStats :=
    { prime := modular.prime
      primeProbes := modular.probes.size
      liftedFactorCount := lifted.liftedFactors.size
      henselLifts := 1 }
  let peeled ← peelDirectM tick (DensePoly.leadingCoeff core.poly)
    core.poly lifted 3 2 proposalSubsetBudget initialStats
  let residualFactors :=
    (peeled.support.map (directLiftedFactor lifted)).toArray
  let residualLift : LiftData :=
    { p := lifted.p
      p_pos := lifted.p_pos
      k := lifted.k
      liftedFactors := residualFactors }
  let (residualPieces, lattices) ←
    if peeled.residual = 1 then
      pure (some #[], #[])
    else if peeled.factors.isEmpty then
      pure (none, #[])
    else if residualFactors.size < proposalLiftedFactorThreshold then
      pure (none, #[])
    else
      coordinateLatticeProposalsM tick peeled.residual residualLift
        coordinateLatticeWidths #[]
  let residualPieces := match residualPieces with
    | some pieces => some pieces
    | none => if peeled.factors.isEmpty then none else some #[peeled.residual]
  match residualPieces with
  | none => pure (none, { classical := peeled.stats, lattices })
  | some residualPieces =>
      let pieces := peeled.factors ++ residualPieces
      let pieceDegrees := pieces.map (·.natDegree)
      tick
      if Array.polyProduct pieces = core.poly then
        match ← replayClassicalListM tick pieces.toList with
        | none =>
            pure (none, { classical := peeled.stats, lattices, pieceDegrees })
        | some coreFactors =>
            let factorDegrees := coreFactors.map (·.natDegree)
            tick
            if Factorization.product (factorizationOfFactors f coreFactors) = f then
              pure (some coreFactors,
                { classical := peeled.stats, lattices, pieceDegrees, factorDegrees })
            else
              pure (none,
                { classical := peeled.stats, lattices, pieceDegrees, factorDegrees })
      else
        pure (none, { classical := peeled.stats, lattices, pieceDegrees })

/-- Ticked twin of `runFactor`: the classical route, the proposal tier
(`proposeFactorizationM`) and the lattice recombination (`runLatticePlanM`) are ticked,
and `tick` runs before the product check and before the trial-division fallback, which
runs unticked. -/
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
            if (normalizeForFactor f).squareFreeCore = f then
              let (factors, proposal) ← proposeFactorizationM tick f modular
              match factors with
              | some factors =>
                  pure { factors
                         trace :=
                           { method := .replay
                             classicalDecline := run.trace.classicalDecline
                             classical := proposal.classical } }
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
