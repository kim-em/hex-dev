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
before each leaf of the classical subset recombination and before each stage of the
route, so a caller in `CoreM` can raise the heartbeat error inside a recombination
search that would otherwise run uninterrupted (`x ^ 1000 + 1`, whose modular
factorization has many more factors than the integer one, is one). Each docstring
names its pure twin. The twins are not proved equal to their pure counterparts, so
their factorizations are untrusted: callers reach users only through a checker of
the final answer, such as `MvFactor.checkDecomp`. -/

namespace Hex

/-- Ticked twin of `scanDirectCombinations`, running `tick` at each node of the traversal. -/
def scanDirectCombinationsM {m : Type → Type} [Monad m] (tick : m PUnit)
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
def scanDirectLevelM {m : Type → Type} [Monad m] (tick : m PUnit)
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
def findDirectHeadM {m : Type → Type} [Monad m] (tick : m PUnit)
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
def searchDirectAuxM {m : Type → Type} [Monad m] (tick : m PUnit)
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
def searchDirectM {m : Type → Type} [Monad m] (tick : m PUnit)
    (coreLc : Int) (target : ZPoly) (basis : LiftData)
    (budget : Nat := defaultSubsetBudget) (stats : ClassicalStats := {}) :
    m DirectSearchResult :=
  searchDirectAuxM tick coreLc basis (basis.liftedFactors.size + 1)
    target (List.finRange basis.liftedFactors.size) budget stats

/-- Ticked twin of `factorDirectCoreOfPlan`, running `tick` before the Hensel lift and
through the recombination search. -/
def factorDirectCoreOfPlanM {m : Type → Type} [Monad m] (tick : m PUnit)
    (core : SquareFreeInput) (modular : DirectPrimePlan core)
    (budget : Nat := defaultSubsetBudget) :
    m ClassicalOutcome := do
  tick
  let liftPlan := directLiftPlan core modular
  let basis := directLiftedBasis core modular liftPlan
  let initialStats : ClassicalStats :=
    { prime := modular.prime
      primeProbes := modular.probes.size
      liftedFactorCount := basis.data.liftedFactors.size
      henselLifts := 1 }
  match ← searchDirectM tick (DensePoly.leadingCoeff core.poly) core.poly basis.data
      budget initialStats with
  | .declined reason _ stats => pure (.declined reason stats)
  | .factored factors _ stats =>
      tick
      pure <| if validDirectFactors core.poly factors then
        .factored factors.toArray stats
      else
        .declined .invalidCandidate stats

/-- Ticked twin of `runClassicalPlan`. -/
def runClassicalPlanM {m : Type → Type} [Monad m] (tick : m PUnit)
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

/-- Ticked twin of `ClassicalInput.beforeProposal`. -/
def ClassicalInput.beforeProposalM {m : Type → Type} [Monad m] (tick : m PUnit)
    {f : ZPoly} : ClassicalInput f → m (ClassicalRun f)
  | .answered factors trace => pure { factors := some factors, trace }
  | .noGoodPrime =>
      pure { factors := none
             trace :=
               { method := .classical
                 classicalDecline := some .noGoodPrime } }
  | .planned modular _ =>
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

/-- Ticked twin of `routeClassical`, running `tick` before prime selection. -/
def routeClassicalM {m : Type → Type} [Monad m] (tick : m PUnit) (f : ZPoly) :
    m (ClassicalRun f) := do
  tick
  (classicalInput f).beforeProposalM tick

/-- Ticked twin of `runFactor`: the classical route is ticked, and `tick` runs before
the product check and before each fallback (proposal replay, lattice recombination,
trial division), which run unticked. -/
def runFactorM {m : Type → Type} [Monad m] (tick : m PUnit) (f : ZPoly) : m FactorRun := do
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
                  pure (runLatticePlan f run.trace modular)
            else
              pure (runLatticePlan f run.trace modular)
          else
            pure (runLatticePlan f run.trace modular)
      | none =>
          pure { factors :=
                   factorTrialFactorsWithBound f (ZPoly.defaultFactorCoeffBound f)
                 trace := { run.trace with method := .trial } }

/-- Ticked twin of `ZPoly.factorize`. -/
def ZPoly.factorizeM {m : Type → Type} [Monad m] (tick : m PUnit) (f : ZPoly) :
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

end Hex
