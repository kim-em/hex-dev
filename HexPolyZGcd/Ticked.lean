/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexPoly.Tick
public meta import HexPolyZGcd.SquareFree
public import HexPoly.Tick
public import HexPolyZGcd.SquareFree
import all HexPolyZGcd.Cert
import all HexPolyZGcd.Fast
import all HexPolyZGcd.Heu
import all HexPolyZGcd.Brown
import all HexPolyZGcd.Prs
import all HexPolyZGcd.Gcd
import all HexPolyZGcd.SquareFree

public section

/-!
Interruptible forms of the checked integer gcd. `gcdCertM` follows the route dispatch of
`gcdCert` step by step in a caller's monad: it runs the caller's `tick` before each modular
image (one prime of a witness search or of Brown's reconstruction), each GCDHEU evaluation,
each candidate reconstruction, each elimination step of the exact divisions (through
`DensePoly.divModM`) and each product replay of the checker, and it charges the limb
products of the big-integer steps through `MonadCharge.charge`: the two packed product
replays of `checkGcd`, a constant Bézout replay, each Brown CRT fold and each GCDHEU
evaluation. `checkedGcdM` and `sqfDecompM` are the ticked `gcd` and `sqfDecomp`, and
`sqfCoreM` is the ticked square-free core. Each `fooM_id` states that at `Id` with the
trivial tick the twin is the pure function.

These are the ticked forms of the integer-gcd route. The older `ZPoly.squareFreeCoreM` and
`ZPoly.primitiveSquareFreeDecompositionM` (HexPolyZ) tick the rational Euclidean
reference route instead; callers that want the compiled integer route should use
`sqfCoreM` and `sqfDecompM`.

Polling is cooperative: each step between two ticks runs to completion. Between two ticks
there is at most one CRT fold, one candidate reconstruction, one GCDHEU evaluation, one
elimination step or chunk of one, one row of a schoolbook product, one coefficient operation
of a subresultant step, or one packed product replay. Some pure steps also run between two
ticks: the single passes over the inputs (contents, primitive parts, reductions modulo a
prime), the structural route's zero, constant and common-factor reductions, Brown's prime
budget, the rational candidate of `sqfDecomp` below degree eight, and the rational
contingency of the dispatch. Their cost grows with the input, so a step can still be long on
pathological sizes (a degree in the millions, a dense monomial factor of high degree, a
packed replay of billions of bits); these are known limits, not polling points.
-/

namespace Hex

namespace ZPoly

variable {m : Type → Type} [Monad m] [MonadCharge m]

/-- The limbs of all coefficients of `p`. -/
def limbs (p : ZPoly) : Nat :=
  p.toArray.foldl (fun s a => s + Weigh.weigh a) 0

/-- The limb products of the packed replay `mulEqPacked p q target`: the limbs of the two
packed operands, whose slots of `b` bits include the padding between coefficients. -/
def packedWeight (p q target : ZPoly) : Nat :=
  if p.isZero || q.isZero || p.size + q.size - 1 < target.size then
    0
  else
    let width := bitLen (max (max (maxAbs p) (maxAbs q)) (maxAbs target))
    let b := 2 * width + ceilLog2 (min p.size q.size) + 1
    (p.size * b / 64 + 1) * (q.size * b / 64 + 1)

/-- Factors with at most this many coefficients are multiplied by `mulEqM` through
`DensePoly.mulM` rather than packed: packing the other factor would cost as much as the
product, in one step. -/
def directLimit : Nat := 8

/-- `mulEqPacked p q target`, with the product through `DensePoly.mulM` when a factor has at
most `directLimit` coefficients, and otherwise a charge and `tick` before the packed product. -/
def mulEqM (tick : m Unit) (p q target : ZPoly) : m Bool := do
  if p.size ≤ directLimit || q.size ≤ directLimit then
    pure ((← DensePoly.mulM tick p q) == target)
  else
    MonadCharge.charge (packedWeight p q target)
    tick
    pure (mulEqPacked p q target)

theorem mulEqM_id (p q target : ZPoly) :
    Id.run (mulEqM (pure ()) p q target) = mulEqPacked p q target := by
  unfold mulEqM
  split
  · simp only [Id.run_bind, DensePoly.mulM_id]
    show (p * q == target) = mulEqPacked p q target
    cases hm : mulEqPacked p q target with
    | true => simp [mulEqPacked_sound hm]
    | false =>
        cases hpq : (p * q == target) with
        | false => rfl
        | true => exact absurd (mulEqPacked_complete (by simpa using hpq)) (by simp [hm])
  · simp only [charge_id, pure_bind]
    rfl

/-- `checkCoprime`, with a modular witness's two image products, and a constant witness's
two Bézout products, through `DensePoly.mulM`. -/
@[expose] def checkCoprimeM (tick : m Unit) (f h : ZPoly) : CoprimeWitness → m Bool
  | .constant u v k => do
      if k ≠ 0 then
        let a ← DensePoly.mulM tick u f
        let b ← DensePoly.mulM tick v h
        pure (a + b == DensePoly.C k)
      else pure false
  | .modular p alpha beta =>
      letI : ZMod64.Bounds p.m := p.bounds
      letI : ZMod64.PrimeModulus p.m := ZMod64.primeModulusOfPrime p.prime
      let fp := reduceModP p.m f
      let hp := reduceModP p.m h
      if decide (fp.size = f.size) && decide (hp.size = h.size) then do
        let a ← DensePoly.mulM tick alpha fp
        let b ← DensePoly.mulM tick beta hp
        pure (a + b == 1)
      else pure false

theorem checkCoprimeM_id (f h : ZPoly) (w : CoprimeWitness) :
    Id.run (checkCoprimeM (pure ()) f h w) = checkCoprime f h w := by
  cases w with
  | constant u v k =>
      unfold checkCoprimeM checkCoprime
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, DensePoly.mulM_id]
  | modular p alpha beta =>
      unfold checkCoprimeM checkCoprime
      dsimp only
      split
      · next hs =>
        simp only [Id.run_bind, DensePoly.mulM_id]
        rw [hs]
        rfl
      · next hs =>
        simp only [Bool.not_eq_true] at hs
        rw [hs]
        rfl

/-- `checkGcd`, with its two product replays through `mulEqM` and through `checkCoprimeM`. -/
@[expose] def checkGcdM (tick : m Unit) (f h : ZPoly) (c : GcdCert) : m Bool := do
  if ← mulEqM tick c.gcd c.cofL f then
    if ← mulEqM tick c.gcd c.cofR h then
      if NormalizedGcd c.gcd && decide (Int.gcd (content c.cofL) (content c.cofR) = 1) then
        checkCoprimeM tick c.cofL c.cofR c.coprime
      else pure false
    else pure false
  else pure false

theorem checkGcdM_id (f h : ZPoly) (c : GcdCert) :
    Id.run (checkGcdM (pure ()) f h c) = checkGcd f h c := by
  unfold checkGcdM checkGcd
  simp only [Id.run_bind, mulEqM_id]
  by_cases h1 : mulEqPacked c.gcd c.cofL f <;>
    by_cases h2 : mulEqPacked c.gcd c.cofR h <;>
    simp only [h1, h2, Id.run_bind, mulEqM_id, ↓reduceIte, Bool.false_eq_true,
      Bool.true_and, Bool.false_and] <;>
    (try split) <;> simp_all [checkCoprimeM_id] <;> rfl

/-! The route twins. They are not user API: they are public only so that `gcdCertM` can be
specialized in an importing module, where a specialization cannot reach private helpers. -/
namespace GcdRoute.Internal

/-- `modularWitnessAt`, with the image gcd through `DensePoly.gcdM`, the Bézout witness
through `DensePoly.xgcdM` and its replay through `checkCoprimeM`. -/
def modularWitnessAtM (tick : m Unit) (f h : ZPoly) (p : ZMod64.Prime) :
    m (Option CoprimeWitness) :=
  letI : ZMod64.Bounds p.m := p.bounds
  letI : ZMod64.PrimeModulus p.m := ZMod64.primeModulusOfPrime p.prime
  let fp := reduceModP p.m f
  let hp := reduceModP p.m h
  if fp.size != f.size || hp.size != h.size then
    pure none
  else do
    let imageGcd ← DensePoly.gcdM tick fp hp
    if imageGcd.size != 1 then
      pure none
    else do
      let xg ← DensePoly.xgcdM tick fp hp
      let scalar := xg.gcd.coeff 0
      if scalar == 0 then
        pure none
      else
        let alpha := DensePoly.scale scalar⁻¹ xg.left
        let beta := DensePoly.scale scalar⁻¹ xg.right
        let witness := CoprimeWitness.modular p alpha beta
        if ← checkCoprimeM tick f h witness then pure (some witness) else pure none

private theorem modularWitnessAtM_id (f h : ZPoly) (p : ZMod64.Prime) :
    Id.run (modularWitnessAtM (pure ()) f h p) = modularWitnessAt f h p := by
  unfold modularWitnessAtM modularWitnessAt
  dsimp only
  split
  · rfl
  · simp only [Id.run_bind, DensePoly.gcdM_id, ← FpPoly.gcdCached_eq]
    split
    · rfl
    · simp only [Id.run_bind, DensePoly.xgcdM_id]
      split
      · rfl
      · simp only [Id.run_bind, checkCoprimeM_id]
        split <;> rfl

/-- `modularWitness.go`, with `tick` before each prime. -/
def modularWitnessGoM (tick : m Unit) (f h : ZPoly) (supply : Array ZMod64.Prime)
    (index fuel : Nat) : m (Option CoprimeWitness) :=
  if fuel = 0 then
    pure none
  else if hi : index < supply.size then do
    tick
    match ← modularWitnessAtM tick f h supply[index] with
    | some witness => pure (some witness)
    | none => modularWitnessGoM tick f h supply (index + 1) (fuel - 1)
  else
    pure none
termination_by fuel
decreasing_by omega

private theorem modularWitnessGoM_id (f h : ZPoly) (supply : Array ZMod64.Prime) (index fuel : Nat) :
    Id.run (modularWitnessGoM (pure ()) f h supply index fuel) =
      modularWitness.go f h supply index fuel := by
  induction fuel generalizing index with
  | zero =>
      unfold modularWitnessGoM modularWitness.go
      rfl
  | succ fuel ih =>
      unfold modularWitnessGoM modularWitness.go
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split
      · simp only [Id.run_bind, modularWitnessAtM_id]
        cases modularWitnessAt f h supply[index] with
        | some witness => rfl
        | none => exact ih (index + 1)
      · rfl

/-- `candidateWitness`, charging the constant identity's replay and ticking per prime. -/
def candidateWitnessM (tick : m Unit) (f h : ZPoly) : m (Option CoprimeWitness) := do
  let difference := f - h
  if difference.size = 1 && difference.coeff 0 != 0 then
    let witness := CoprimeWitness.constant 1 (-1) (difference.coeff 0)
    if ← checkCoprimeM tick f h witness then
      return some witness
  modularWitnessGoM tick f h ZPoly.witnessSupply 0 ZPoly.witnessSupply.size

private theorem candidateWitnessM_id (f h : ZPoly) :
    Id.run (candidateWitnessM (pure ()) f h) = candidateWitness f h := by
  unfold candidateWitnessM candidateWitness differenceWitness? modularWitness
  rw [← modularWitnessGoM_id]
  by_cases hd : ((f - h).size = 1 && (f - h).coeff 0 != 0) = true
  · simp only [hd, ↓reduceIte, Id.run_bind, checkCoprimeM_id]
    cases checkCoprime f h (CoprimeWitness.constant 1 (-1) ((f - h).coeff 0)) <;> rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]

/-- A certificate whose left cofactor is a quotient with a nonzero remainder fails the
checker. -/
private theorem checkGcd_remL {f h g cofR : ZPoly} {w : CoprimeWitness} (hg : g ≠ 0)
    (hr : (DensePoly.divMod f g).2 ≠ 0) :
    checkGcd f h { gcd := g, cofL := (DensePoly.divMod f g).1, cofR, coprime := w } = false := by
  cases hk : checkGcd f h { gcd := g, cofL := (DensePoly.divMod f g).1, cofR, coprime := w } with
  | false => rfl
  | true =>
      have hf := (checkGcd_sound hk).1
      have hd := ZPoly.divMod_eq_mul_of_ne_zero f g (DensePoly.divMod f g).1 hg
        (by rw [DensePoly.mul_comm_poly]; exact hf.symm)
      exact absurd (congrArg Prod.snd hd) hr

/-- A certificate whose right cofactor is a quotient with a nonzero remainder fails the
checker. -/
private theorem checkGcd_remR {f h g cofL : ZPoly} {w : CoprimeWitness} (hg : g ≠ 0)
    (hr : (DensePoly.divMod h g).2 ≠ 0) :
    checkGcd f h { gcd := g, cofL, cofR := (DensePoly.divMod h g).1, coprime := w } = false := by
  cases hk : checkGcd f h { gcd := g, cofL, cofR := (DensePoly.divMod h g).1, coprime := w } with
  | false => rfl
  | true =>
      have hh := (checkGcd_sound hk).2.1
      have hd := ZPoly.divMod_eq_mul_of_ne_zero h g (DensePoly.divMod h g).1 hg
        (by rw [DensePoly.mul_comm_poly]; exact hh.symm)
      exact absurd (congrArg Prod.snd hd) hr

/-- `checkedCandidate?`, through `DensePoly.divModM`, `candidateWitnessM` and
`checkGcdM`. A candidate that leaves a nonzero remainder is rejected before the witness
search and the product replays, which the checker would reject. -/
def checkedCandidateM (tick : m Unit) (f h candidate : ZPoly) :
    m (Option GcdCert) := do
  if candidate == 0 then
    return none
  let qf ← DensePoly.divModM tick f candidate
  let qh ← DensePoly.divModM tick h candidate
  if qf.2 ≠ 0 ∨ qh.2 ≠ 0 then
    pure none
  else
    let cofL := qf.1
    let cofR := qh.1
    match ← candidateWitnessM tick cofL cofR with
    | none => pure none
    | some witness =>
        let cert : GcdCert := { gcd := candidate, cofL, cofR, coprime := witness }
        if ← checkGcdM tick f h cert then pure (some cert) else pure none

private theorem checkedCandidateM_id (f h candidate : ZPoly) :
    Id.run (checkedCandidateM (pure ()) f h candidate) = checkedCandidate? f h candidate := by
  unfold checkedCandidateM checkedCandidate?
  by_cases hzero : (candidate == 0) = true
  · simp only [hzero, ↓reduceIte]
    rfl
  · have hc0 : candidate ≠ 0 := by simpa using hzero
    simp only [hzero, Bool.false_eq_true, ↓reduceIte, Id.run_bind, DensePoly.divModM_id]
    by_cases hg : (DensePoly.divMod f candidate).2 ≠ 0 ∨ (DensePoly.divMod h candidate).2 ≠ 0
    · rw [ite_eq_left hg]
      cases candidateWitness (DensePoly.divMod f candidate).1 (DensePoly.divMod h candidate).1 with
      | none => rfl
      | some witness =>
          rcases hg with hr | hr
          · simp only [checkGcd_remL hc0 hr]
            rfl
          · simp only [checkGcd_remR hc0 hr]
            rfl
    · rw [ite_eq_right hg]
      simp only [Id.run_bind, candidateWitnessM_id]
      cases candidateWitness (DensePoly.divMod f candidate).1 (DensePoly.divMod h candidate).1 with
      | none => rfl
      | some witness =>
          simp only [Id.run_bind, checkGcdM_id]
          split <;> simp_all

/-- `coprimeCert?`, through `modularWitnessGoM` and `checkGcdM`. -/
def coprimeCertM (tick : m Unit) (f h : ZPoly) : m (Option GcdCert) := do
  match ← modularWitnessGoM tick f h ZPoly.coprimeSupply 0 ZPoly.coprimeSupply.size with
  | none => pure none
  | some witness =>
      let candidate : GcdCert := { gcd := 1, cofL := f, cofR := h, coprime := witness }
      if ← checkGcdM tick f h candidate then pure (some candidate) else pure none

private theorem coprimeCertM_id (f h : ZPoly) :
    Id.run (coprimeCertM (pure ()) f h) = coprimeCert? f h := by
  unfold coprimeCertM coprimeCert?
  simp only [Id.run_bind, modularWitnessGoM_id]
  cases modularWitness.go f h ZPoly.coprimeSupply 0 ZPoly.coprimeSupply.size with
  | none => rfl
  | some witness =>
      simp only [Id.run_bind, checkGcdM_id]
      split <;> simp_all

/-- `differenceCert?`, through `DensePoly.divModM` and `checkGcdM`. -/
def differenceCertM (tick : m Unit) (f h : ZPoly) : m (Option GcdCert) := do
  tick
  let difference := f - h
  if difference == 0 then return none
  if min f.size h.size <= difference.size then return none
  let sign : Int := if difference.leadingCoeff < 0 then -1 else 1
  let candidate := normalizePrimitiveSign difference
  let qf ← DensePoly.divModM tick f candidate
  -- A nonzero remainder fails the checker; rejecting it here skips its product replays.
  if qf.2 ≠ 0 ∧ candidate ≠ 0 then
    pure none
  else
    let cofL := qf.1
    let cofR := cofL - DensePoly.C sign
    let cert : GcdCert :=
      { gcd := candidate
        cofL
        cofR
        coprime := .constant 1 (-1) sign }
    if ← checkGcdM tick f h cert then pure (some cert) else pure none

private theorem differenceCertM_id (f h : ZPoly) :
    Id.run (differenceCertM (pure ()) f h) = differenceCert? f h := by
  unfold differenceCertM differenceCert?
  by_cases h0 : (f - h == 0) = true
  · simp [h0]
  · by_cases h1 : min f.size h.size ≤ (f - h).size
    · simp [h0, h1]
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Id.run_bind, DensePoly.divModM_id]
      by_cases hg : (DensePoly.divMod f (normalizePrimitiveSign (f - h))).2 ≠ 0 ∧
          normalizePrimitiveSign (f - h) ≠ 0
      · rw [ite_eq_left hg]
        simp only [checkGcd_remL hg.2 hg.1]
        rfl
      · rw [ite_eq_right hg]
        simp only [Id.run_bind, checkGcdM_id]
        split <;> rfl

/-- `brownImage?`, with the image gcd through `DensePoly.gcdM`. -/
def brownImageM (tick : m Unit) (f h : ZPoly) (p : ZMod64.Prime) :
    m (Option BrownImage) :=
  letI : ZMod64.Bounds p.m := p.bounds
  letI : ZMod64.PrimeModulus p.m := ZMod64.primeModulusOfPrime p.prime
  let f0 := primitivePart f
  let h0 := primitivePart h
  let fp := reduceModP p.m f0
  let hp := reduceModP p.m h0
  if fp.size != f0.size || hp.size != h0.size then
    pure none
  else do
    let raw ← DensePoly.gcdM tick fp hp
    if raw.isZero then
      pure none
    else
      let unit := raw.leadingCoeff
      if unit == 0 then
        pure none
      else
        let monic := DensePoly.scale unit⁻¹ raw
        let gamma : Int := Int.ofNat (Int.gcd f0.leadingCoeff h0.leadingCoeff)
        let gammaP := ZMod64.intCast p.m gamma
        if gammaP == 0 then
          pure none
        else
          let scaled := DensePoly.scale gammaP monic
          pure (some
            { degree := scaled.size - 1
              coeffs := scaled.toArray.map fun c => Int.ofNat c.toNat })

private theorem brownImageM_id (f h : ZPoly) (p : ZMod64.Prime) :
    Id.run (brownImageM (pure ()) f h p) = brownImage? f h p := by
  unfold brownImageM brownImage?
  dsimp only
  split
  · rfl
  · simp only [Id.run_bind, DensePoly.gcdM_id, ← FpPoly.gcdCached_eq]
    rfl

/-- `brownOffer`, through `brownImageM`, with a charge and `tick` before a CRT fold (two
products per coordinate at the accumulated modulus's width). -/
def brownOfferM (tick : m Unit) (f h : ZPoly) (state : Option BrownState)
    (p : ZMod64.Prime) : m BrownOffer := do
  match ← brownImageM tick f h p with
  | none => pure .bad
  | some image =>
      match state with
      | none =>
          match BrownState.start image p.m with
          | some next => pure (.accumulated next)
          | none => pure .bad
      | some old =>
          if image.degree > old.degree then
            pure .unlucky
          else if image.degree < old.degree then
            match BrownState.start image p.m with
            | some next => pure (.restarted next)
            | none => pure .bad
          else do
            MonadCharge.charge (2 * (old.degree + 1) * (old.crt.modulus.log2 / 64 + 1))
            tick
            match old.push image p.m with
            | some next => pure (.accumulated next)
            | none => pure .bad

private theorem brownOfferM_id (f h : ZPoly) (state : Option BrownState) (p : ZMod64.Prime) :
    Id.run (brownOfferM (pure ()) f h state p) = brownOffer f h state p := by
  unfold brownOfferM brownOffer
  simp only [Id.run_bind, brownImageM_id]
  cases brownImage? f h p with
  | none => rfl
  | some image =>
      cases state with
      | none => dsimp only; cases BrownState.start image p.m <;> rfl
      | some old =>
          dsimp only
          split
          · rfl
          · split
            · cases BrownState.start image p.m <;> rfl
            · simp only [charge_id, pure_bind]
              cases old.push image p.m <;> rfl

/-- `brownLoop`, with `tick` before each prime's image, a charge and `tick` before each
candidate reconstruction (the CRT vector times the limbs of its modulus), and the candidate
check through `checkedCandidateM`. -/
def brownLoopM (tick : m Unit) (f h : ZPoly) (supply : Array ZMod64.Prime)
    (index fuel : Nat) (state : Option BrownState) : m BrownProgress :=
  if fuel = 0 then
    pure (.pending state)
  else if hi : index < supply.size then do
    let p := supply[index]
    tick
    match ← brownOfferM tick f h state p with
    | .bad | .unlucky => brownLoopM tick f h supply (index + 1) (fuel - 1) state
    | .restarted next | .accumulated next =>
        -- The reconstruction takes the primitive part of the CRT vector.
        MonadCharge.charge ((next.degree + 1) * (next.crt.modulus.log2 / 64 + 1))
        tick
        let candidate := next.candidate f h
        match ← checkedCandidateM tick f h candidate with
        | some cert => pure (.found cert)
        | none => brownLoopM tick f h supply (index + 1) (fuel - 1) (some next)
  else
    pure (.pending state)
termination_by fuel
decreasing_by all_goals omega

private theorem brownLoopM_id (f h : ZPoly) (supply : Array ZMod64.Prime)
    (index fuel : Nat) (state : Option BrownState) :
    Id.run (brownLoopM (pure ()) f h supply index fuel state) =
      brownLoop f h supply index fuel state := by
  induction fuel generalizing index state with
  | zero =>
      unfold brownLoopM brownLoop
      rfl
  | succ fuel ih =>
      unfold brownLoopM brownLoop
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split
      · simp only [Id.run_bind, brownOfferM_id]
        cases brownOffer f h state supply[index] with
        | bad => exact ih (index + 1) state
        | unlucky => exact ih (index + 1) state
        | restarted next =>
            simp only [Id.run_bind, checkedCandidateM_id]
            cases checkedCandidate? f h (next.candidate f h) with
            | some cert => rfl
            | none => exact ih (index + 1) (some next)
        | accumulated next =>
            simp only [Id.run_bind, checkedCandidateM_id]
            cases checkedCandidate? f h (next.candidate f h) with
            | some cert => rfl
            | none => exact ih (index + 1) (some next)
      · rfl

/-- `brownBatches`, through `brownLoopM`. -/
def brownBatchesM (tick : m Unit) (f h : ZPoly) (remaining start : Nat)
    (state : Option BrownState) : m (Option GcdCert) :=
  if hr : remaining = 0 then
    pure none
  else do
    tick
    let count := min ZPoly.brownBatchSize remaining
    let supply := (ZMod64.primesBelow start count).filter (fun p => 2 ^ 30 < p.m)
    match ← brownLoopM tick f h supply 0 supply.size state with
    | .found cert => pure (some cert)
    | .pending next =>
        let nextStart := supply.back?.map (fun p => p.m - 1) |>.getD 0
        brownBatchesM tick f h (remaining - count) nextStart next
termination_by remaining
decreasing_by
  have hcount : 0 < min ZPoly.brownBatchSize remaining := by
    simp [ZPoly.brownBatchSize]
    omega
  omega

private theorem brownBatchesM_id (f h : ZPoly) (remaining start : Nat)
    (state : Option BrownState) :
    Id.run (brownBatchesM (pure ()) f h remaining start state) =
      brownBatches f h remaining start state := by
  induction remaining using Nat.strongRecOn generalizing start state with
  | _ remaining ih =>
      unfold brownBatchesM brownBatches
      by_cases hr : remaining = 0
      · simp [hr]
      · simp only [hr, ↓reduceDIte, ↓reduceIte, Id.run_bind, brownLoopM_id]
        split
        · next cert heq => simp only [heq]; rfl
        · next next heq =>
          simp only [heq]
          apply ih
          have hcount : 0 < min ZPoly.brownBatchSize remaining := by
            simp [ZPoly.brownBatchSize]
            omega
          omega

/-- `brownCert?`, through `brownLoopM` and `brownBatchesM`. -/
def brownCertM (tick : m Unit) (f h : ZPoly) : m (Option GcdCert) := do
  match ← brownLoopM tick f h ZPoly.brownBundledSupply 0 ZPoly.brownBundledSupply.size none with
  | .found cert => pure (some cert)
  | .pending state =>
      let budget := brownPrimeBudget f h
      if budget <= ZPoly.brownBundledSupply.size then
        pure none
      else
        brownBatchesM tick f h (budget - ZPoly.brownBundledSupply.size) (2 ^ 31 - 1) state

private theorem brownCertM_id (f h : ZPoly) :
    Id.run (brownCertM (pure ()) f h) = brownCert? f h := by
  unfold brownCertM brownCert?
  simp only [Id.run_bind, brownLoopM_id]
  split
  · next cert heq => simp only [heq]; rfl
  · next state heq =>
    simp only [heq]
    split
    · rfl
    · exact brownBatchesM_id _ _ _ _ _

/-- `heuLoop`, with `tick` and a charge before each evaluation: the square of the projected
evaluation's limbs, for its integer gcd and reconstruction. -/
def heuLoopM (tick : m Unit) (f h : ZPoly) (base remainingBits : Nat)
    (hbase : 1 < base) : m (Option GcdCert) := do
  let cost := ZPoly.projectedBits f h base
  if cost > remainingBits then
    pure none
  else do
    MonadCharge.charge ((cost / 64 + 1) * (cost / 64 + 1))
    tick
    match ← checkedCandidateM tick f h (ZPoly.heuCandidateAt f h base hbase) with
    | some cert => pure (some cert)
    | none => heuLoopM tick f h (2 * base + 1) (remainingBits - cost) (by omega)
termination_by remainingBits
decreasing_by
  have hcostOne : 1 ≤ ZPoly.projectedBits f h base := by
    unfold ZPoly.projectedBits
    exact Nat.le_max_left 1 _
  omega

private theorem heuLoopM_id (f h : ZPoly) (base remainingBits : Nat) (hbase : 1 < base) :
    Id.run (heuLoopM (pure ()) f h base remainingBits hbase) =
      heuLoop f h base remainingBits hbase := by
  induction remainingBits using Nat.strongRecOn generalizing base with
  | _ remainingBits ih =>
      unfold heuLoopM heuLoop
      by_cases hcost : ZPoly.projectedBits f h base > remainingBits
      · simp [hcost]
      · simp only [hcost, ↓reduceIte, Id.run_bind, checkedCandidateM_id]
        split
        · next cert heq => simp only [heq]; rfl
        · next heq =>
          simp only [heq]
          apply ih
          have hcostOne : 1 ≤ ZPoly.projectedBits f h base := by
            unfold ZPoly.projectedBits
            exact Nat.le_max_left 1 _
          omega

/-- `heuCert?`, through `heuLoopM`. -/
def heuCertM (tick : m Unit) (f h : ZPoly) : m (Option GcdCert) :=
  let norm := max (ZPoly.coeffNorm f) (ZPoly.coeffNorm h)
  let base := max 3 (2 * norm + 1)
  heuLoopM tick f h base 4096 (by omega)

private theorem heuCertM_id (f h : ZPoly) :
    Id.run (heuCertM (pure ()) f h) = heuCert? f h :=
  heuLoopM_id _ _ _ _ _

/-- `SubresultantExt.numerator`, with the cofactor product through `DensePoly.mulM`. -/
def numeratorM (tick : m Unit) (a : Int) (q prev curr : ZPoly) : m ZPoly := do
  let qc ← DensePoly.mulM tick q curr
  pure (DensePoly.scaleImpl a prev - qc)

private theorem numeratorM_id (a : Int) (q prev curr : ZPoly) :
    Id.run (numeratorM (pure ()) a q prev curr) =
      DensePoly.SubresultantExt.numerator a q prev curr := by
  simp only [numeratorM, Id.run_bind, DensePoly.mulM_id]
  rfl

/-- `subresultantAuxExt` at `Int`, with `tick` before each chain step, the pseudo-division
through `DensePoly.pseudoDivModM`, the powers and the scalar update through `powNatM` and
`divExpM`, the exact scalar divisions through `DensePoly.divScalarM` and the cofactor
products through `numeratorM`. -/
def prsAuxM (tick : m Unit) (prev curr : ZPoly) (hPrev : Int) (prevU prevV currU currV : ZPoly)
    (chain : Array (DensePoly.SubresultantExt.Entry Int)) :
    Nat → m (Array (DensePoly.SubresultantExt.Entry Int))
  | 0 => pure chain
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      if curr.size == 1 then
        pure chain
      else
        let qr ← DensePoly.pseudoDivModM tick prev curr
        let q := qr.1
        let p := qr.2
        if p.isZero then
          pure chain
        else
          let s ← powNatM tick hPrev delta
          let divisor := DensePoly.negOnePow (delta + 1) * prev.leadingCoeff * s
          let next ← DensePoly.divScalarM tick p divisor
          if next.isZero then
            pure chain
          else
            let hCurr ← divExpM tick curr.leadingCoeff hPrev delta
            let a ← powNatM tick curr.leadingCoeff (delta + 1)
            let nextU ← DensePoly.divScalarM tick (← numeratorM tick a q prevU currU) divisor
            let nextV ← DensePoly.divScalarM tick (← numeratorM tick a q prevV currV) divisor
            prsAuxM tick curr next hCurr currU currV nextU nextV
              (chain.push (nextU, nextV, next)) fuel

private theorem prsAuxM_id (prev curr : ZPoly) (hPrev : Int) (prevU prevV currU currV : ZPoly)
    (chain : Array (DensePoly.SubresultantExt.Entry Int)) (fuel : Nat) :
    Id.run (prsAuxM (pure ()) prev curr hPrev prevU prevV currU currV chain fuel) =
      DensePoly.subresultantAuxExt prev curr hPrev prevU prevV currU currV chain fuel := by
  induction fuel generalizing prev curr hPrev prevU prevV currU currV chain with
  | zero => rfl
  | succ fuel ih =>
      simp only [prsAuxM, DensePoly.subresultantAuxExt, pure_bind]
      split
      · rfl
      · simp only [Id.run_bind, DensePoly.pseudoDivModM_pure]
        split
        · rfl
        · simp only [Id.run_bind, powNatM_pure, DensePoly.divScalarM_pure]
          split
          · rfl
          · simp only [Id.run_bind, divExpM_pure, powNatM_pure, numeratorM_id,
              DensePoly.divScalarM_pure, ih]

/-- `subresultantOrderedExt` at `Int`, through `prsAuxM`. -/
def prsOrderedM (tick : m Unit) (f g fU fV gU gV : ZPoly) :
    m (Array (DensePoly.SubresultantExt.Entry Int)) := do
  tick
  let delta := f.size - g.size
  let qr ← DensePoly.pseudoDivModM tick f g
  let q := qr.1
  let p := qr.2
  let seed := #[(fU, fV, f), (gU, gV, g)]
  if p.isZero then
    pure seed
  else
    let sign := DensePoly.negOnePow (delta + 1)
    let g₃ := DensePoly.scaleImpl sign p
    if g₃.isZero then
      pure seed
    else
      let h₂ ← powNatM tick g.leadingCoeff delta
      let a ← powNatM tick g.leadingCoeff (delta + 1)
      let g₃U := DensePoly.scaleImpl sign (← numeratorM tick a q fU gU)
      let g₃V := DensePoly.scaleImpl sign (← numeratorM tick a q fV gV)
      prsAuxM tick g g₃ h₂ gU gV g₃U g₃V (seed.push (g₃U, g₃V, g₃)) (g.size + 1)

private theorem prsOrderedM_id (f g fU fV gU gV : ZPoly) :
    Id.run (prsOrderedM (pure ()) f g fU fV gU gV) =
      DensePoly.subresultantOrderedExt f g fU fV gU gV := by
  simp only [prsOrderedM, DensePoly.subresultantOrderedExt, Id.run_bind, pure_bind,
    DensePoly.pseudoDivModM_pure]
  split
  · rfl
  · split
    · rfl
    · simp only [Id.run_bind, powNatM_pure, numeratorM_id, prsAuxM_id]

/-- `subresultantChainExt` at `Int`, through `prsOrderedM`. -/
def prsChainM (tick : m Unit) (f g : ZPoly) :
    m (Array (DensePoly.SubresultantExt.Entry Int)) :=
  if f.isZero then
    pure (if g.isZero then #[] else #[(0, 1, g)])
  else if g.isZero then
    pure #[(1, 0, f)]
  else if f.size < g.size then
    prsOrderedM tick g f 0 1 1 0
  else
    prsOrderedM tick f g 1 0 0 1

private theorem prsChainM_id (f g : ZPoly) :
    Id.run (prsChainM (pure ()) f g) = DensePoly.subresultantChainExt f g := by
  unfold prsChainM DensePoly.subresultantChainExt
  split
  · rfl
  · split
    · rfl
    · split <;> exact prsOrderedM_id ..

/-- `prsCandidate?`, through `prsChainM`. -/
def prsCandidateM (tick : m Unit) (f h : ZPoly) : m (Option ZPoly) := do
  match (← prsChainM tick (primitivePart f) (primitivePart h)).back? with
  | none => pure none
  | some terminal =>
      let primitive := normalizePrimitiveSign (primitivePart terminal.2.2)
      let commonContent : Int := Int.ofNat (Int.gcd (content f) (content h))
      pure (some (normalizePrimitiveSign (DensePoly.scale commonContent primitive)))

private theorem prsCandidateM_id (f h : ZPoly) :
    Id.run (prsCandidateM (pure ()) f h) = prsCandidate? f h := by
  simp only [prsCandidateM, prsCandidate?, prsTerminal?, Id.run_bind, prsChainM_id]
  cases (DensePoly.subresultantChainExt (primitivePart f) (primitivePart h)).back? <;> rfl

/-- `prsCoprimeWitness?`, through `prsChainM`. -/
def prsCoprimeWitnessM (tick : m Unit) (f h : ZPoly) : m (Option CoprimeWitness) := do
  match (← prsChainM tick f h).back? with
  | none => pure none
  | some terminal => pure (some (CoprimeWitness.constant terminal.1 terminal.2.1 (terminal.2.2.coeff 0)))

private theorem prsCoprimeWitnessM_id (f h : ZPoly) :
    Id.run (prsCoprimeWitnessM (pure ()) f h) = prsCoprimeWitness? f h := by
  simp only [prsCoprimeWitnessM, prsCoprimeWitness?, prsTerminal?, Id.run_bind, prsChainM_id]
  cases (DensePoly.subresultantChainExt f h).back? <;> rfl

/-- `prsCert?`, with both subresultant chains through `prsChainM` and its exact divisions
through `DensePoly.divModM`. -/
def prsCertM (tick : m Unit) (f h : ZPoly) : m (Option GcdCert) :=
  if f.isZero && h.isZero then
    pure (some
      { gcd := 0
        cofL := 1
        cofR := 1
        coprime := .constant 1 0 1 })
  else do
    match ← prsCandidateM tick f h with
    | none => pure none
    | some candidate =>
        let cofL := (← DensePoly.divModM tick f candidate).1
        let cofR := (← DensePoly.divModM tick h candidate).1
        match ← prsCoprimeWitnessM tick cofL cofR with
        | none => pure none
        | some coprime =>
            let cert : GcdCert := { gcd := candidate, cofL, cofR, coprime }
            if ← checkGcdM tick f h cert then pure (some cert) else pure none

private theorem prsCertM_id (f h : ZPoly) :
    Id.run (prsCertM (pure ()) f h) = prsCert? f h := by
  unfold prsCertM prsCert?
  split
  · rfl
  · simp only [Id.run_bind, prsCandidateM_id]
    cases hc : prsCandidate? f h with
    | none => simp
    | some candidate =>
        simp only [Id.run_bind, DensePoly.divModM_id, prsCoprimeWitnessM_id]
        cases hw : prsCoprimeWitness? (DensePoly.divMod f candidate).1
            (DensePoly.divMod h candidate).1 with
        | none => simp [hw]
        | some coprime =>
            simp only [Id.run_bind, checkGcdM_id]
            split <;> simp_all

/-- `fallbackGcdCert`: `prsCertM`, then the rational reference in one step. -/
def fallbackGcdCertM (tick : m Unit) (f h : ZPoly) : m GcdCert := do
  match ← prsCertM tick f h with
  | some cert => pure cert
  | none =>
      tick
      pure (rationalGcdCert f h)

private theorem fallbackGcdCertM_id (f h : ZPoly) :
    Id.run (fallbackGcdCertM (pure ()) f h) = fallbackGcdCert f h := by
  unfold fallbackGcdCertM fallbackGcdCert
  simp only [Id.run_bind, prsCertM_id]
  cases prsCert? f h <;> rfl

def brownOrFallbackM (tick : m Unit) (f h : ZPoly) : m GcdCert := do
  match ← brownCertM tick f h with
  | some cert => pure cert
  | none => fallbackGcdCertM tick f h

private theorem brownOrFallbackM_id (f h : ZPoly) :
    Id.run (brownOrFallbackM (pure ()) f h) = brownOrFallback f h := by
  unfold brownOrFallbackM brownOrFallback
  simp only [Id.run_bind, brownCertM_id]
  cases brownCert? f h with
  | some cert => rfl
  | none => exact fallbackGcdCertM_id f h

def afterCoprimeM (tick : m Unit) (f h : ZPoly) : m GcdCert :=
  if max f.size h.size <= ZPoly.heuSizeLimit then do
    match ← heuCertM tick f h with
    | some cert => pure cert
    | none => brownOrFallbackM tick f h
  else
    brownOrFallbackM tick f h

private theorem afterCoprimeM_id (f h : ZPoly) :
    Id.run (afterCoprimeM (pure ()) f h) = afterCoprime f h := by
  unfold afterCoprimeM afterCoprime
  split
  · simp only [Id.run_bind, heuCertM_id]
    cases heuCert? f h with
    | some cert => rfl
    | none => exact brownOrFallbackM_id f h
  · exact brownOrFallbackM_id f h

def reducedGcdCertM (tick : m Unit) (f h : ZPoly) : m GcdCert := do
  let coefficientBits := max (maxAbs f).log2 (maxAbs h).log2
  match ← differenceCertM tick f h with
  | some cert => pure cert
  | none =>
      if ZPoly.brownBitCutoff < coefficientBits then
        brownOrFallbackM tick f h
      else
        match ← coprimeCertM tick f h with
        | some cert => pure cert
        | none => afterCoprimeM tick f h

private theorem reducedGcdCertM_id (f h : ZPoly) :
    Id.run (reducedGcdCertM (pure ()) f h) = reducedGcdCert f h := by
  unfold reducedGcdCertM reducedGcdCert
  simp only [Id.run_bind, differenceCertM_id]
  cases differenceCert? f h with
  | some cert => rfl
  | none =>
    dsimp only
    split
    · exact brownOrFallbackM_id f h
    · simp only [Id.run_bind, coprimeCertM_id]
      cases coprimeCert? f h with
      | some cert => rfl
      | none => exact afterCoprimeM_id f h

end GcdRoute.Internal

open GcdRoute.Internal

/-- `gcdCert f h`, with `tick` before the structural route and through the ticked route
twins: the modular witness and Brown searches tick per prime, GCDHEU per evaluation, the
exact divisions per elimination step and the checker per product replay. -/
def gcdCertM (tick : m Unit) (f h : ZPoly) : m GcdCert := do
  MonadCharge.charge (limbs f + limbs h)
  tick
  match ZPoly.structuralGcdCert? f h with
  | some cert => pure cert
  | none =>
      match structuralReduction? f h with
      | none => fallbackGcdCertM tick f h
      | some reduced =>
          let cert ← reducedGcdCertM tick reduced.left reduced.right
          if reduced.factor == 1 then
            pure cert
          else
            let restored : GcdCert :=
              { gcd := normalizePrimitiveSign (reduced.factor * cert.gcd)
                cofL := cert.cofL
                cofR := cert.cofR
                coprime := cert.coprime }
            if ← checkGcdM tick f h restored then pure restored
            else fallbackGcdCertM tick f h

theorem gcdCertM_id (f h : ZPoly) : Id.run (gcdCertM (pure ()) f h) = gcdCert f h := by
  unfold gcdCertM gcdCert dispatchGcdCert
  simp only [charge_id, pure_bind]
  cases ZPoly.structuralGcdCert? f h with
  | some cert => rfl
  | none =>
    dsimp only
    cases structuralReduction? f h with
    | none => exact fallbackGcdCertM_id f h
    | some reduced =>
      simp only [Id.run_bind, reducedGcdCertM_id]
      split
      · rfl
      · unfold restoreStructural?
        simp only [Id.run_bind, checkGcdM_id]
        split
        · rfl
        · exact fallbackGcdCertM_id f h

/-- The checked integer gcd `gcd f h` through `gcdCertM`. This is the ticked form of the
integer route; `DensePoly.gcdM` (HexPoly) is the Euclidean gcd over a field. -/
def checkedGcdM (tick : m Unit) (f h : ZPoly) : m ZPoly := do
  pure (← gcdCertM tick f h).gcd

theorem checkedGcdM_id (f h : ZPoly) : Id.run (checkedGcdM (pure ()) f h) = gcd f h := by
  unfold checkedGcdM
  simp only [Id.run_bind, gcdCertM_id]
  rfl

/-- `sqfDecomp f`, through `gcdCertM` for the gcd of the primitive part and its
derivative. Small inputs take the pure rational candidate in one step, as `sqfDecomp`
does. -/
def sqfDecompM (tick : m Unit) (f : ZPoly) : m PrimitiveSquareFreeDecomposition := do
  tick
  let primitive := primitivePart f
  if primitive.isZero then
    pure { primitive, squareFreeCore := 0, repeatedPart := 0 }
  else
    let derivative := DensePoly.derivative primitive
    if derivative.isZero then
      pure
        { primitive
          squareFreeCore := normalizePrimitiveSign primitive
          repeatedPart := 1 }
    else if primitive.size ≤ 8 then
      let repeatedPart := rationalGcdCandidate primitive derivative
      pure
        { primitive
          squareFreeCore := normalizePrimitiveSign (DensePoly.divMod primitive repeatedPart).1
          repeatedPart }
    else
      let cert ← gcdCertM tick primitive derivative
      pure
        { primitive
          squareFreeCore := normalizePrimitiveSign cert.cofL
          repeatedPart := cert.gcd }

theorem sqfDecompM_id (f : ZPoly) : Id.run (sqfDecompM (pure ()) f) = sqfDecomp f := by
  unfold sqfDecompM sqfDecomp
  simp only [pure_bind]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [Id.run_bind, gcdCertM_id]
        rfl

/-- The square-free core `(sqfDecomp f).squareFreeCore` through `sqfDecompM`. Use this, not
the rational `ZPoly.squareFreeCoreM`, on a path that should run the integer gcd. -/
def sqfCoreM (tick : m Unit) (f : ZPoly) : m ZPoly := do
  pure (← sqfDecompM tick f).squareFreeCore

theorem sqfCoreM_id (f : ZPoly) :
    Id.run (sqfCoreM (pure ()) f) = (sqfDecomp f).squareFreeCore := by
  unfold sqfCoreM
  simp only [Id.run_bind, sqfDecompM_id]
  rfl

end ZPoly

end Hex
