/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexBasic.Rand
public import HexBasic.Rand
public import HexMvGcd.Prs

@[expose] public section

/-! Checked proposal plumbing and routes 0--1. -/

namespace Hex.MvPoly

universe u

/-- Tuning parameters for the speculative gcd routes. They affect only which candidates are proposed
and how much work is spent; every result is still accepted only after certificate replay. -/
structure GcdConfig where
  /-- The pseudorandom state from which evaluation points and primes are drawn. -/
  rand : Rand
  /-- The total projected bit size of evaluations the heuristic gcd (GCDHEU) route may spend before
  declining. -/
  heuristicBitBudget : Nat
  /-- The maximum number of primes tried by Brown's modular gcd. -/
  brownPrimeFuel : Nat
  /-- The maximum number of evaluation points tried per interpolation layer of Brown's modular
  gcd. -/
  brownPointFuel : Nat

/-- The default configuration: a fixed seed, a GCDHEU budget of `2 ^ 20` projected bits, 64 primes
and 4096 points for Brown's modular gcd. -/
def GcdConfig.default : GcdConfig where
  rand := Rand.ofSeed 0
  heuristicBitBudget := 1048576
  brownPrimeFuel := 64
  brownPointFuel := 4096

/-- The genuinely small-prime-first prefix below a fixed bounded window.
The whole window is enumerated before reversing; asking the downward scanner
for only `fuel` entries would instead select the largest primes in it. -/
def smallPrimeSupply (bound fuel : Nat) : List ZMod64.Prime :=
  (ZMod64.primesBelow bound bound).toList.reverse.take fuel

/-- State carried by a failed bounded draw.  `zeroBound` consumes nothing;
rejection exhaustion reports the already-advanced state. -/
def randErrorState (initial : Rand) : RandError → Rand
  | .zeroBound => initial
  | .exhausted _ advanced => advanced

/-- Draw one separately sampled field element for each coordinate.  Every
coordinate performs its own bounded rejection-sampling call and the returned
state is threaded into the next draw. -/
def samplePoints {p : Nat} [ZMod64.Bounds p] (sampleFuel : Nat) :
    (n : Nat) → Rand → Except RandError ((Fin n → ZMod64 p) × Rand)
  | 0, rand => .ok (Fin.elim0, rand)
  | n + 1, rand => do
      let (value, rand') ← rand.nat p sampleFuel
      let (rest, rand'') ← samplePoints sampleFuel n rand'
      .ok (Fin.cases (ZMod64.ofNat p value) rest, rand'')

/-- A checked gcd certificate together with the advanced pseudorandom state. -/
structure GcdRun (n : Nat) (R : Type u) [Lean.Grind.CommRing R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The gcd certificate, which passes `checkGcd` for the inputs. -/
  cert : GcdCert n R cmp
  /-- The pseudorandom state after the computation. -/
  rand : Rand

/-- Untrusted fast-backend output. -/
structure GcdProposal (n : Nat) (R : Type u) [Lean.Grind.CommRing R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The proposed gcd certificate, if the backend found one; it is not yet checked. -/
  cert? : Option (GcdCert n R cmp)
  /-- The pseudorandom state after the backend ran. -/
  rand : Rand

/-- Coefficient-specific routes after the public dispatcher has removed the
mandatory route-0 factor.  Implementations must treat their two polynomial
arguments as the already-reduced problem and must not repeat structural
reduction. -/
class GcdProducer (R : Type u) [Lean.Grind.CommRing R] where
  /-- Proposes an unchecked gcd certificate for two structurally reduced polynomials, returning the
  advanced pseudorandom state. -/
  propose : {n : Nat} → (cmp : Mono n → Mono n → Ordering) →
    [IsMonomialOrder cmp] → GcdConfig →
    MvPoly n R cmp → MvPoly n R cmp → GcdProposal n R cmp

/-- Abstract rings have no coefficient-specific speculative route. -/
@[instance_reducible] def noFastProducer {R : Type u} [Lean.Grind.CommRing R] : GcdProducer R where
  propose := fun _ _ cfg _ _ => ⟨none, cfg.rand⟩

instance (priority := 10) instNoFastProducer {R : Type u} [Lean.Grind.CommRing R] :
    GcdProducer R := noFastProducer

/-- Route 0: zero and unit cases, all represented by genuine replayable
certificates. -/
def structuralCert? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [BezoutOps R]
    (f h : MvPoly n R cmp) : Option (GcdCert n R cmp) :=
  if f == 0 && h == 0 then some (.mk 0 1 1 .unit)
  else if f == 0 then
    let g := polyNormalize h
    some (.mk g 0 (quotient h g) .unit)
  else if h == 0 then
    let g := polyNormalize f
    some (.mk g (quotient f g) 0 .unit)
  else if polyIsUnit f || polyIsUnit h then
    some (.mk 1 f h .unit)
  else none

/-- The common monomial/coefficient factor removed before every nondegenerate
route, together with the two exact reduced inputs. -/
structure StructuralReduction (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The common factor: the gcd of the two monomial contents times the gcd of the two scalar
  contents. -/
  factor : MvPoly n R cmp
  /-- The left input divided exactly by `factor`. -/
  left : MvPoly n R cmp
  /-- The right input divided exactly by `factor`. -/
  right : MvPoly n R cmp

/-- Route 0's linear common-monomial and scalar-content reduction.  Exact
division is matched explicitly, so an invariant failure declines rather than
manufacturing a reduced input. -/
def structuralReduction? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R]
    (f h : MvPoly n R cmp) : Option (StructuralReduction n R cmp) := do
  let commonMono := Mono.gcd (monoContent f) (monoContent h)
  let commonCoeff := GcdOps.gcd (content f) (content h)
  let factor := monomial commonMono commonCoeff
  let left ← divExact? f factor
  let right ← divExact? h factor
  some ⟨factor, left, right⟩

/-- Re-embed a certificate for structurally reduced inputs.  The common
factor and the reduced gcd are both normalized, and the final checker is the
only acceptance gate for the reassociated product identities. -/
def restoreStructural? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R]
    (f h : MvPoly n R cmp) (reduced : StructuralReduction n R cmp)
    (cert : GcdCert n R cmp) : Option (GcdCert n R cmp) :=
  let restored := GcdCert.mk (reduced.factor * cert.gcd)
    cert.cofL cert.cofR cert.coprime
  if checkGcd f h restored then some restored else none

/-- Complete checked dispatch. Route 0 is computed once before coefficient
dispatch. Proposals affect performance and random state, but rejection always
falls through to route 4 on the reduced problem and is reconstructed through
the same checker gate.  This plumbing lives below the concrete producers so
one coefficient backend can invoke another without creating an import cycle. -/
def gcdCertWith (cfg : GcdConfig)
    {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : GcdRun n R cmp :=
  match structuralCert? f h with
  | some cert =>
      if checkGcd f h cert then ⟨cert, cfg.rand⟩
      else ⟨prsCert f h, cfg.rand⟩
  | none =>
      match structuralReduction? f h with
      | none => ⟨prsCert f h, cfg.rand⟩
      | some reduced =>
          -- The unreduced PRS arm is a fail-closed response to a violated
          -- reduction/restoration invariant, not an ordinary fallback route.
          let fallback (rand : Rand) : GcdRun n R cmp :=
            let cert := prsCert reduced.left reduced.right
            match restoreStructural? f h reduced cert with
            | some restored => ⟨restored, rand⟩
            | none => ⟨prsCert f h, rand⟩
          let proposal := GcdProducer.propose cmp cfg reduced.left reduced.right
          match proposal.cert? with
          | some candidate =>
              match restoreStructural? f h reduced candidate with
              | some restored => ⟨restored, proposal.rand⟩
              | none => fallback proposal.rand
          | none => fallback proposal.rand

/-- Route 4 for `gcdCertWithM`, the ticked dispatch. Its pure twin
`gcdCertWith` uses the proved `prsCert` directly; here `prsCertM`'s
certificate reaches the caller only after `checkGcd` accepts it, and a
rejected one is replaced by `prsCert`. -/
def prsGateM {m : Type u → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (f h : MvPoly n R cmp) : m (GcdCert n R cmp) := do
  let cert ← prsCertM tick f h
  pure (if checkGcd f h cert then cert else prsCert f h)

/-- Ticked twin of `gcdCertWith`, with the coefficient producer passed as
`propose` rather than found through `GcdProducer`. Every certificate it
returns has passed `checkGcd`: the structural and restored ones through the
same gates as in `gcdCertWith`, and route 4 through `prsGateM`. -/
def gcdCertWithM {m : Type u → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (propose : GcdConfig → MvPoly n R cmp → MvPoly n R cmp → m (GcdProposal n R cmp))
    (cfg : GcdConfig) (f h : MvPoly n R cmp) : m (GcdRun n R cmp) :=
  match structuralCert? f h with
  | some cert =>
      if checkGcd f h cert then pure ⟨cert, cfg.rand⟩
      else return ⟨← prsGateM tick f h, cfg.rand⟩
  | none =>
      match structuralReduction? f h with
      | none => return ⟨← prsGateM tick f h, cfg.rand⟩
      | some reduced => do
          let fallback (rand : Rand) : m (GcdRun n R cmp) := do
            let cert ← prsCertM tick reduced.left reduced.right
            match restoreStructural? f h reduced cert with
            | some restored => pure ⟨restored, rand⟩
            | none => return ⟨← prsGateM tick f h, rand⟩
          let proposal ← propose cfg reduced.left reduced.right
          match proposal.cert? with
          | some candidate =>
              match restoreStructural? f h reduced candidate with
              | some restored => pure ⟨restored, proposal.rand⟩
              | none => fallback proposal.rand
          | none => fallback proposal.rand

/-- Direct coprimality witness when two cofactors differ by one. -/
def unitDiffCert? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (f h : MvPoly n R cmp) : Option (CoprimeCert n R cmp) :=
  if f - h == 1 then some (.bezout 1 (-1))
  else if h - f == 1 then some (.bezout (-1) 1)
  else none

/-- Detect a one-step polynomial remainder equal to `±1` and replay the
resulting direct Bézout identity.  This keeps candidate checking cheap when a
large cofactor is an affine polynomial multiple of the other. -/
def unitRemainderCert? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [GcdOps R]
    (f h : MvPoly n R cmp) : Option (CoprimeCert n R cmp) :=
  let right := divMod h f
  if right.2 == 1 then some (.bezout (-right.1) 1)
  else if right.2 == -1 then some (.bezout right.1 (-1))
  else
    let left := divMod f h
    if left.2 == 1 then some (.bezout 1 (-left.1))
    else if left.2 == -1 then some (.bezout (-1) left.1)
    else none

/-- Offer an arbitrary nonzero polynomial candidate to the full multivariate
checker.  Exact division builds cofactors; a unit difference or unit remainder
gives a direct Bézout witness, and all other pairs use route 4.  Every
producer's candidate reaches a caller only through `checkGcd`, here or in
`intCheckedCandidate?`. -/
def checkedCandidate? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (f h candidate : MvPoly n R cmp) : Option (GcdCert n R cmp) :=
  if candidate == 0 then none
  else
    let normalized := polyNormalize candidate
    -- Fail-fast exact division rejects a non-divisor before any coprimality
    -- evidence is built for meaningless cofactors.
    match divExact? f normalized, divExact? h normalized with
    | some cofL, some cofR =>
        let coprime := match unitDiffCert? cofL cofR with
          | some cert => cert
          | none => match unitRemainderCert? cofL cofR with
            | some cert => cert
            | none => (prsCert cofL cofR).coprime
        let cert := GcdCert.mk normalized cofL cofR coprime
        if checkGcd f h cert then some cert else none
    | _, _ => none

private theorem checkGcd_of_gate {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    {f h : MvPoly n R cmp} {proposed cert : GcdCert n R cmp}
    (hcert : (if checkGcd f h proposed then some proposed else none) =
      some cert) :
    checkGcd f h cert = true := by
  by_cases hcheck : checkGcd f h proposed = true
  · rw [ite_eq_left hcheck] at hcert
    rw [← Option.some.inj hcert]
    exact hcheck
  · rw [ite_eq_right hcheck] at hcert
    contradiction

/-- Every candidate returned by `checkedCandidate?` has passed the complete
multivariate certificate checker. -/
theorem checkedCandidate?_checks {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    {f h candidate : MvPoly n R cmp} {cert : GcdCert n R cmp}
    (hcert : checkedCandidate? f h candidate = some cert) :
    checkGcd f h cert = true := by
  by_cases hzero : candidate == 0
  · simp only [checkedCandidate?, hzero, ↓reduceIte] at hcert
    contradiction
  · simp only [checkedCandidate?, hzero, Bool.false_eq_true, ↓reduceIte] at hcert
    split at hcert
    · exact checkGcd_of_gate hcert
    · contradiction

/-- Offer a strict one-step polynomial remainder as a gcd candidate.  Exact
division and coprimality replay remain the acceptance gate; a division which
makes no progress is skipped, and exact divisibility offers the divisor. -/
def remainderCert? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (f h : MvPoly n R cmp) : Option (GcdCert n R cmp) :=
  let right := (divMod h f).2
  if right != h then
    match checkedCandidate? f h (if right == 0 then f else right) with
    | some cert => some cert
    | none => tryLeft f h
  else tryLeft f h
where
  /-- Offers the remainder of `f` modulo `h` as a candidate, or `h` itself when the division is
  exact, declining when the division makes no progress. -/
  tryLeft (f h : MvPoly n R cmp) : Option (GcdCert n R cmp) :=
    let left := (divMod f h).2
    if left == f then none
    else checkedCandidate? f h (if left == 0 then h else left)

/-- Ticked twin of `checkedCandidate?`: the cofactors' route-4 coprimality
witness comes from `prsCertM`, and `checkGcd` remains the acceptance gate. -/
def checkedCandidateM {m : Type u → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (f h candidate : MvPoly n R cmp) : m (Option (GcdCert n R cmp)) :=
  if candidate == 0 then pure none
  else
    let normalized := polyNormalize candidate
    match divExact? f normalized, divExact? h normalized with
    | some cofL, some cofR => do
        let coprime ← match unitDiffCert? cofL cofR with
          | some cert => pure cert
          | none => match unitRemainderCert? cofL cofR with
            | some cert => pure cert
            | none => pure (← prsCertM tick cofL cofR).coprime
        let cert := GcdCert.mk normalized cofL cofR coprime
        pure (if checkGcd f h cert then some cert else none)
    | _, _ => pure none

/-- Ticked twin of `remainderCert?`, offering candidates through
`checkedCandidateM`. -/
def remainderCertM {m : Type u → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (f h : MvPoly n R cmp) : m (Option (GcdCert n R cmp)) := do
  let right := (divMod h f).2
  if right != h then
    match ← checkedCandidateM tick f h (if right == 0 then f else right) with
    | some cert => pure (some cert)
    | none => tryLeft ()
  else tryLeft ()
where
  /-- Ticked twin of `remainderCert?.tryLeft`, deferred behind `Unit` so the
  division runs only when the right remainder does not settle the pair. -/
  tryLeft (_ : Unit) : m (Option (GcdCert n R cmp)) :=
    let left := (divMod f h).2
    if left == f then pure none
    else checkedCandidateM tick f h (if left == 0 then h else left)

/-! # Integer modular coprimality -/

/-- Canonical reduction homomorphism carried in an image certificate. -/
def intCoeffHom (prime : ZMod64.Prime) :
    @CoeffHom Int prime.m _ _ _ _ prime.bounds := by
  letI : ZMod64.Bounds prime.m := prime.bounds
  exact
    { toField := ZMod64.intCast prime.m
      map_zero := by exact Lean.Grind.Ring.intCast_zero
      map_one := by exact Lean.Grind.Ring.intCast_one
      map_add := by intro a b; exact Lean.Grind.Ring.intCast_add a b
      map_mul := by intro a b; exact Lean.Grind.Ring.intCast_mul a b }

/-- Why a one-prime coprimality attempt produced no certificate.

* `image`: the sampled image was unusable (a degree dropped, a draw failed),
  so another point or prime may succeed.
* `common`: the two images have a common factor of positive degree, which a
  coprime pair shows only at an unlucky point or prime, or at arity zero the
  two constants are not coprime.
* `content`: a coefficient-content step, or the coprimality test of the two
  contents, met a `common` pair. The contents do not depend on the prime or
  the points, so a common factor there is usually a real one, and route 1,
  which certifies only coprime steps, cannot then finish without the PRS
  fallback. -/
inductive CoprimeMiss where
  | image
  | common
  | content
  deriving DecidableEq, Repr

/-- A one-prime coprimality attempt at fixed arity, returning the advanced
random state even when the image is inconclusive.  The coefficient
homomorphism is explicit certificate data, so the same recursion serves
integers and polynomial coefficients evaluated into their ground field.

With `exact = false` an inconclusive image in a coefficient-content fold
abandons the attempt; with `exact = true` that step falls back to the
deterministic PRS certificate. -/
structure CoprimeOpsAt (R : Type u) [Lean.Grind.CommRing R]
    (n : Nat) where
  /-- Attempts a modular coprimality certificate at one prime with sampled evaluation points,
  reporting why when it fails. -/
  tryAt : (cmp : Mono n → Mono n → Ordering) →
    [IsMonomialOrder cmp] → (P : ZMod64.Prime) →
    @CoeffHom R P.m _ _ _ _ P.bounds → (exact : Bool) → Rand →
    MvPoly n R cmp → MvPoly n R cmp →
    Except CoprimeMiss (CoprimeCert n R cmp) × Rand

/-- Arity-zero modular-coprimality leaf. -/
def coprimeBase {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] : CoprimeOpsAt R 0 where
  tryAt := fun cmp _ _ _ _ rand f h =>
    let cert := baseCoprime cmp f h
    (if checkCoprime f h cert then .ok cert else .error .common, rand)

/-- Up to `fuel` one-prime image attempts at fresh points, threading the
random state through each inconclusive attempt, and returning the last miss
when they run out. At a word-sized prime (`2 ^ 16` or more) a `content`
miss, or a second `common` miss in a row, ends the retries: an unlucky point
there makes coprime images share a factor only rarely, and on a pair that
really has a common factor each retry repeats the whole recursive descent
below it. In a small field unlucky points are frequent, so every miss is
retried. -/
def coprimeRetry {n : Nat} {R : Type u} [Lean.Grind.CommRing R]
    (lower : CoprimeOpsAt R n) (cmp : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp] (prime : ZMod64.Prime)
    (φ : @CoeffHom R prime.m _ _ _ _ prime.bounds) (exact : Bool)
    (a b : MvPoly n R cmp) : Nat → Rand → CoprimeMiss →
      Except CoprimeMiss (CoprimeCert n R cmp)
  | 0, _, last => .error last
  | fuel + 1, rand, last =>
      let run := lower.tryAt cmp prime φ exact rand a b
      match run.1 with
      | .ok coprime => .ok coprime
      | .error miss =>
          let settled := miss == .content || (miss == .common && last == .common)
          if settled && 2 ^ 16 ≤ prime.m then .error miss
          else coprimeRetry lower cmp prime φ exact a b fuel run.2 miss

/-- Lower-arity gcd step for the content folds of route 1.  Coefficients of
a coprime pair are usually coprime after route 0's common monomial and
scalar factor is removed, so the one-prime image test is retried at a few
fresh points on the reduced pair.  If it stays inconclusive, an exact
attempt falls back to the deterministic PRS certificate and a non-exact one
gives up, reporting `content` when the pair showed a common factor.
Nothing here is replayed: `tryCoprimeCert?` checks the assembled
certificate once, including every nested content step. -/
def coprimeContentGcd? {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (lower : CoprimeOpsAt R n) (cmp : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp] (prime : ZMod64.Prime)
    (φ : @CoeffHom R prime.m _ _ _ _ prime.bounds) (exact : Bool)
    (rand : Rand) (a b : MvPoly n R cmp) : Except CoprimeMiss (GcdCert n R cmp) :=
  let fallback (miss : CoprimeMiss) : Except CoprimeMiss (GcdCert n R cmp) :=
    if exact || n ≤ 1 then .ok (prsCert a b)
    else .error (if miss == .image then .image else .content)
  match structuralCert? a b with
  | some cert => .ok cert
  | none =>
      match structuralReduction? a b with
      | none => fallback .image
      | some reduced =>
          match coprimeRetry lower cmp prime φ exact
              reduced.left reduced.right 8 rand .image with
          | .error miss => fallback miss
          | .ok coprime =>
              .ok (GcdCert.mk reduced.factor reduced.left reduced.right
                coprime)

/-- Coefficient-content fold with a partial step producer; the first
unavailable step ends it with that step's miss. -/
def contentCert? {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [Lean.Grind.CommRing R]
    (produce : MvPoly n R cmp → MvPoly n R cmp → Except CoprimeMiss (GcdCert n R cmp))
    (coeffs : List (MvPoly n R cmp)) : Except CoprimeMiss (ContentCert n R cmp) := do
  let pair ← coeffs.foldlM
    (fun state q => do
      let step ← produce state.1 q
      pure (step.gcd, step :: state.2))
    ((0 : MvPoly n R cmp), ([] : List (GcdCert n R cmp)))
  pure (.ofSteps pair.1 pair.2.reverse)

/-- One recursive modular image and coefficient-content descent. A
`common` miss of the contents' own coprimality test is reported as
`content`, like one met inside the folds. -/
def coprimeStep {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (lower : CoprimeOpsAt R n) : CoprimeOpsAt R (n + 1) where
  tryAt := fun cmp _ prime φ exact rand f h =>
    letI : ZMod64.Bounds prime.m := prime.bounds
    letI : ZMod64.PrimeModulus prime.m :=
      ZMod64.primeModulusOfPrime prime.prime
    match samplePoints 8 n rand with
    | .error error => (.error .image, randErrorState rand error)
    | .ok (points, rand') =>
      let main : Fin (n + 1) := ⟨0, by omega⟩
      let fView := toUnivariate main Mono.lex f
      let hView := toUnivariate main Mono.lex h
      let fImage := imageAt prime φ points main Mono.lex f
      let hImage := imageAt prime φ points main Mono.lex h
      if fImage.degree? != fView.degree? || hImage.degree? != hView.degree? then
        (.error .image, rand')
      else
        let xg := DensePoly.xgcd fImage hImage
        if xg.gcd.size != 1 then
          (.error .common, rand')
        else
          let scalar := xg.gcd.coeff 0
          if scalar == 0 then
            (.error .image, rand')
          else
            let alpha := DensePoly.scaleImpl scalar⁻¹ xg.left
            let beta := DensePoly.scaleImpl scalar⁻¹ xg.right
            let content := coprimeContentGcd? lower Mono.lex prime φ exact rand'
            match contentCert? content fView.toArray.toList,
                contentCert? content hView.toArray.toList with
            | .ok left, .ok right =>
                let restRun := lower.tryAt Mono.lex prime φ exact rand'
                  left.value right.value
                match restRun.1 with
                | .error miss =>
                    (.error (if miss == .image then .image else .content), restRun.2)
                | .ok rest =>
                    (.ok (CoprimeCert.split main Mono.lex prime φ points
                      alpha beta left right rest), restRun.2)
            | .error miss, _ => (.error miss, rand')
            | _, .error miss => (.error miss, rand')

/-! # Route 1: one image probe per variable -/

/-- Probe one variable `x_i`, from the terms of both inputs and the sizes of
their views in `x_i`, up to `fuel` fresh points. An input constant in the variable needs no image. At a word-sized
prime a second `common` miss in a row ends the attempt: coprime images share
a factor there only at a rare unlucky point. -/
def probeVar {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (i : Fin (n + 1)) (fTerms hTerms : List (Mono (n + 1) × R)) (fSize hSize : Nat) :
    Nat → Rand → CoprimeMiss →
      Except CoprimeMiss (Option (Fin n → @ZMod64 P.m P.bounds)) × Rand
  | 0, rand, last => (.error last, rand)
  | fuel + 1, rand, last =>
      if fSize == 1 || hSize == 1 then (.ok none, rand) else
      letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
      match samplePoints 8 n rand with
      | .error error => (.error .image, randErrorState rand error)
      | .ok (point, rand') =>
          let point := (Vector.ofFn point).get
          let fImage := termImage P φ point i fSize fTerms
          let hImage := termImage P φ point i hSize hTerms
          if fImage.size != fSize || hImage.size != hSize then
            probeVar P φ i fTerms hTerms fSize hSize fuel rand' .image
          else
            if (DensePoly.gcd fImage hImage).size != 1 then
              if last == .common && 2 ^ 16 ≤ P.m then (.error .common, rand')
              else probeVar P φ i fTerms hTerms fSize hSize fuel rand' .common
            else
              (.ok (some point), rand')

/-- Probes for the listed variables, in order; the first variable that fails
ends the attempt. -/
def probeVars {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (f h : MvPoly (n + 1) R cmp) :
    List (Fin (n + 1)) → Rand →
      Except CoprimeMiss (List (Option (Fin n → @ZMod64 P.m P.bounds))) × Rand
  | [], rand => (.ok [], rand)
  | i :: is, rand =>
      let fTerms := f.termsList
      let hTerms := h.termsList
      let run := probeVar P φ i fTerms hTerms (toUnivariateSize i fTerms)
        (toUnivariateSize i hTerms)
        8 rand .image
      match run.1 with
      | .error miss => (.error miss, run.2)
      | .ok probe =>
          let rest := probeVars P φ f h is run.2
          (rest.1.map (probe :: ·), rest.2)

/-- Weights `w` with `Σ wₖ eₖ = 1` over a list of scalars, when an initial
segment has a unit gcd. A unit entry is used alone. Otherwise the running
gcd is extended one entry at a time with `BezoutOps.xgcd`, recording each
step's multipliers, and the weights are recovered in one backward pass. -/
def unitWeights {R : Type u} [Lean.Grind.CommRing R] [BezoutOps R]
    (entries : List R) : Option (List R) :=
  match entries.findIdx? GcdOps.isUnit with
  | some k =>
      some ((List.range entries.length).map fun j =>
        if j = k then GcdOps.exactDiv 1 (entries.getD k 0) else 0)
  | none =>
      match entries with
      | [] => none
      | first :: rest => forward first [] rest
where
  /-- Extend the running gcd `g`; `steps` holds the multipliers, last first. -/
  forward (g : R) (steps : List (R × R)) : List R → Option (List R)
    | [] => none
    | e :: es =>
        let uv := BezoutOps.xgcd g e
        let g' := uv.1 * g + uv.2 * e
        if GcdOps.isUnit g' then
          some (backward (GcdOps.exactDiv 1 g') (uv :: steps) [] ++
            (es.map fun _ => 0))
        else forward g' (uv :: steps) es
  /-- Unfold `g_k = u_k g_{k-1} + v_k e_k` from the last step: entry `k`
  gets `carry * v_k` and the carry picks up `u_k`. -/
  backward (carry : R) : List (R × R) → List R → List R
    | [], acc => carry :: acc
    | (u, v) :: steps, acc => backward (carry * u) steps (carry * v :: acc)

/-- Coefficient weights of `f` and `h` whose weighted sum is `1`, so that
only units divide every coefficient of both. -/
def scalarBezout? {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [BEq R] [BezoutOps R]
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (f h : MvPoly n R cmp) :
    Option (List (Mono n × R) × List (Mono n × R)) := do
  let fs := f.termsList
  let hs := h.termsList
  let weights ← unitWeights (fs.map (·.2) ++ hs.map (·.2))
  let pick := fun (terms : List (Mono n × R)) (ws : List R) =>
    (terms.zip ws).filterMap fun (t, w) => if w == 0 then none else some (t.1, w)
  return (pick fs weights, pick hs (weights.drop fs.length))

/-- The probe certificate of `f` and `h` at one prime: the scalar weights,
then one probe per variable. Unchecked; `coprimeRun` replays it. -/
def probeCert? {n : Nat} {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [BezoutOps R]
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (rand : Rand) (f h : MvPoly (n + 1) R cmp) :
    Except CoprimeMiss (CoprimeCert (n + 1) R cmp) × Rand :=
  match scalarBezout? f h with
  | none => (.error .content, rand)
  | some (u, v) =>
      let run := probeVars P φ f h (List.finRange (n + 1)) rand
      (run.1.map fun probes => .probes Mono.lex P φ probes u v, run.2)

/-- Construct the per-variable modular coprimality route. -/
def coprimeOps {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] :
    (n : Nat) → CoprimeOpsAt R n
  | 0 => coprimeBase
  | n + 1 => coprimeStep (coprimeOps n)

/-- Route-1 probe certificate at any arity; at arity zero the scalar leaf. -/
def probeRun {R : Type u}
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] :
    (n : Nat) → {cmp : Mono n → Mono n → Ordering} → [IsMonomialOrder cmp] →
    (P : ZMod64.Prime) → @CoeffHom R P.m _ _ _ _ P.bounds → Rand →
    MvPoly n R cmp → MvPoly n R cmp →
      Except CoprimeMiss (CoprimeCert n R cmp) × Rand
  | 0, cmp, _, P, φ, rand, f, h => coprimeBase.tryAt cmp P φ false rand f h
  | _ + 1, _, _, P, φ, rand, f, h => probeCert? P φ rand f h

/-- Route 1 at one selected prime and coefficient homomorphism, with the
reason when it produces no certificate. Below `2 ^ 16` a missed probe attempt
falls back to the content-fold certificate, drawn from the same random state.
A returned certificate has passed the full recursive checker. -/
def coprimeRun {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (exact : Bool) (rand : Rand) (f h : MvPoly n R cmp) :
    Except CoprimeMiss (GcdCert n R cmp) × Rand :=
  let first := probeRun n P φ rand f h
  let run := match first.1 with
    | .ok _ => first
    | .error _ =>
        if 2 ^ 16 ≤ P.m then first
        else (coprimeOps (R := R) n).tryAt cmp P φ exact rand f h
  match run.1 with
  | .error miss => (.error miss, run.2)
  | .ok coprime =>
      let cert := GcdCert.mk 1 f h coprime
      (if checkGcd f h cert then .ok cert else .error .image, run.2)

/-- Route 1 at one selected prime and coefficient homomorphism.  A failed
image is inconclusive, while a returned gcd certificate has passed the full
recursive checker. -/
def tryCoprimeCert? {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (exact : Bool) (rand : Rand) (f h : MvPoly n R cmp) :
    Option (GcdCert n R cmp) × Rand :=
  let run := coprimeRun P φ exact rand f h
  (run.1.toOption, run.2)

/-- The prime supply of integer route 1: sixteen word-sized primes, below
`2 ^ 31`. -/
def wordPrimes : List ZMod64.Prime :=
  (ZMod64.primesBelow (2 ^ 31 - 1) 16).toList

/-- Search a finite prime supply for a probe certificate, threading fresh
points through every failed attempt. A `content` miss ends the search: a
non-unit scalar divides every coefficient of both inputs, whatever the prime.
The result is unchecked; the dispatcher's acceptance gate replays it. -/
def intCoprimeLoop {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) :
    List ZMod64.Prime → Nat → Rand →
      Except CoprimeMiss (GcdCert n Int cmp) × Rand
  | _, 0, rand => (.error .image, rand)
  | [], _, rand => (.error .image, rand)
  | prime :: primes, fuel + 1, rand =>
      let run := probeRun n prime (intCoeffHom prime) rand f h
      match run.1 with
      | .ok coprime => (.ok (GcdCert.mk 1 f h coprime), run.2)
      | .error .content => (.error .content, run.2)
      | .error _ => intCoprimeLoop f h primes fuel run.2

/-- Route 1 over integers: one image probe per variable at one prime of
`wordPrimes`. The certificate is unchecked. -/
def intTryCoprimeCert? {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (primeFuel : Nat) (rand : Rand) (f h : MvPoly n Int cmp) :
    Option (GcdCert n Int cmp) × Rand :=
  let run := intCoprimeLoop f h (wordPrimes.take primeFuel) primeFuel rand
  (run.1.toOption, run.2)

/-- Integer route 1 on an already route-0-reduced problem. -/
def intFastProposal {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (cfg : GcdConfig) (f h : MvPoly n Int cmp) : GcdProposal n Int cmp :=
  let run := intTryCoprimeCert? cfg.brownPrimeFuel cfg.rand f h
  ⟨run.1, run.2⟩

/-- The word-sized prime of the integer coprimality test. -/
def coprimePrime : Option ZMod64.Prime :=
  wordPrimes.head?

/-- An unchecked route-1 coprimality witness at `coprimePrime`. The caller's
`checkGcd` is its only replay. -/
def wordCoprime? {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    Option (CoprimeCert n Int cmp) :=
  match coprimePrime with
  | none => none
  | some P => (probeRun n P (intCoeffHom P) (Rand.ofSeed 0) f h).1.toOption

/-- Screen an untrusted gcd image: `none` when `candidate` does not divide
both `f` and `h`, `some true` when route 1 finds the cofactors coprime at
`P`, and `some false` when those probes are inconclusive.  The route-1
witness is built but never replayed, and no certificate is returned. -/
def probedCandidate {n : Nat} {R : Type u}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    (P : ZMod64.Prime) (φ : @CoeffHom R P.m _ _ _ _ P.bounds)
    (f h candidate : MvPoly n R cmp) : Option Bool :=
  match divExact? f candidate, divExact? h candidate with
  | some cofL, some cofR =>
      match (probeRun n P φ (Rand.ofSeed 0) cofL cofR).1 with
      | .ok _ => some true
      | .error _ => some false
  | _, _ => none

/-- Offer one coprimality witness for given cofactors to the checker. -/
def gateCert {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f h g cofL cofR : MvPoly n Int cmp)
    (coprime : CoprimeCert n Int cmp) : Option (GcdCert n Int cmp) :=
  let cert := GcdCert.mk g cofL cofR coprime
  if checkGcd f h cert then some cert else none

/-- A certificate offered through `gateCert` has passed `checkGcd`. -/
theorem gateCert_checks {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] {f h g cofL cofR : MvPoly n Int cmp}
    {coprime : CoprimeCert n Int cmp} {cert : GcdCert n Int cmp}
    (hcert : gateCert f h g cofL cofR coprime = some cert) :
    checkGcd f h cert = true :=
  checkGcd_of_gate hcert

/-- `checkedCandidate?` over the integers.  Before the PRS certificate, the
cofactors' coprimality witness is tried as a route-1 image certificate at
`coprimePrime`: on the cofactors of a large gcd PRS can cost more than the
gcd itself.  `checkGcd` remains the acceptance gate, and a word witness the
checker rejects falls back to PRS. -/
def intCheckedCandidate? {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f h candidate : MvPoly n Int cmp) :
    Option (GcdCert n Int cmp) :=
  if candidate == 0 then none
  else
    let normalized := polyNormalize candidate
    match divExact? f normalized, divExact? h normalized with
    | some cofL, some cofR =>
        let direct := match unitDiffCert? cofL cofR with
          | some cert => some cert
          | none => unitRemainderCert? cofL cofR
        match direct with
        | some coprime => gateCert f h normalized cofL cofR coprime
        | none =>
            ((wordCoprime? cofL cofR).bind (gateCert f h normalized cofL cofR)).orElse
              fun _ => gateCert f h normalized cofL cofR (prsCert cofL cofR).coprime
    | _, _ => none

/-- Every candidate returned by `intCheckedCandidate?` has passed the
complete multivariate certificate checker. -/
theorem intCheckedCandidate?_checks {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f h candidate : MvPoly n Int cmp} {cert : GcdCert n Int cmp}
    (hcert : intCheckedCandidate? f h candidate = some cert) :
    checkGcd f h cert = true := by
  unfold intCheckedCandidate? at hcert
  split at hcert
  · contradiction
  · dsimp only at hcert
    split at hcert
    · split at hcert
      · exact gateCert_checks hcert
      · rename_i cofL cofR _ _ _ _
        generalize hw : (wordCoprime? cofL cofR).bind
          (gateCert f h (polyNormalize candidate) cofL cofR) = w at hcert
        cases w with
        | none =>
            simp only [Option.orElse] at hcert
            exact gateCert_checks hcert
        | some c =>
            simp only [Option.orElse, Option.some.injEq] at hcert
            subst hcert
            obtain ⟨c', _, hc'⟩ := Option.bind_eq_some_iff.mp hw
            exact gateCert_checks hc'
    · contradiction

/-- Ticked twin of `intCheckedCandidate?`: the cofactors' route-4 coprimality
witness comes from `prsCertM`, and `checkGcd` remains the acceptance gate. -/
def intCheckedCandidateM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f h candidate : MvPoly n Int cmp) :
    m (Option (GcdCert n Int cmp)) :=
  if candidate == 0 then pure none
  else
    let normalized := polyNormalize candidate
    match divExact? f normalized, divExact? h normalized with
    | some cofL, some cofR =>
        let direct := match unitDiffCert? cofL cofR with
          | some cert => some cert
          | none => unitRemainderCert? cofL cofR
        match direct with
        | some coprime => pure (gateCert f h normalized cofL cofR coprime)
        | none =>
            match (wordCoprime? cofL cofR).bind (gateCert f h normalized cofL cofR) with
            | some cert => pure (some cert)
            | none => do
                let cert ← prsCertM tick cofL cofR
                pure (gateCert f h normalized cofL cofR cert.coprime)
    | _, _ => pure none

/-! # Concrete finite-field coefficient homomorphisms -/

/-- Identity coefficient homomorphism for a polynomial already over the
selected bundled prime field. -/
def primeCoeffHom {p : Nat} [hp : ZMod64.Bounds p] :
    @CoeffHom (@ZMod64 p hp) p _ _ _ _ hp :=
  { toField := fun x => x
    map_zero := rfl
    map_one := rfl
    map_add := by intros; rfl
    map_mul := by intros; rfl }

/-- Evaluation of a univariate prime-field polynomial at a chosen field
point, packaged with the homomorphism laws required by `CoprimeCert.split`. -/
def fpCoeffHom {p : Nat} [hp : ZMod64.Bounds p]
    (point : @ZMod64 p hp) :
    @CoeffHom (@FpPoly p hp) p _ _ _ _ hp :=
  { toField := fun f => DensePoly.evalImpl f point
    map_zero := by
      simpa only [← DensePoly.eval_eq_evalImpl] using FpPoly.eval_zero point
    map_one := by
      simpa only [← DensePoly.eval_eq_evalImpl] using FpPoly.eval_one point
    map_add := by
      intro f h
      simpa only [← DensePoly.eval_eq_evalImpl] using FpPoly.eval_add f h point
    map_mul := by
      intro f h
      simpa only [← DensePoly.eval_eq_evalImpl] using FpPoly.eval_mul f h point }

/-- Route 1 over a fixed bounded prime field on an already route-0-reduced
problem. -/
def primeFastProposal {n p : Nat} [hp : ZMod64.Bounds p]
    [ZMod64.PrimeModulus p]
    (cmp : Mono n → Mono n → Ordering) [IsMonomialOrder cmp]
    (cfg : GcdConfig) (f h : MvPoly n (@ZMod64 p hp) cmp) :
    GcdProposal n (@ZMod64 p hp) cmp :=
  let P : ZMod64.Prime :=
    { m := p, bounds := hp, prime := ZMod64.PrimeModulus.prime }
  let first := tryCoprimeCert? P primeCoeffHom false cfg.rand f h
  match first.1 with
  | some cert => ⟨some cert, first.2⟩
  | none =>
      let run := tryCoprimeCert? P primeCoeffHom true first.2 f h
      ⟨run.1, run.2⟩

/-- Route 1 for `FpPoly` coefficients on an already route-0-reduced problem.
One random field point defines the total evaluation homomorphism carried by
the certificate; subsequent draws are used for the multivariate image
points. -/
def fpFastProposal {n p : Nat} [hp : ZMod64.Bounds p]
    [ZMod64.PrimeModulus p]
    (cmp : Mono n → Mono n → Ordering) [IsMonomialOrder cmp]
    (cfg : GcdConfig) (f h : MvPoly n (@FpPoly p hp) cmp) :
    GcdProposal n (@FpPoly p hp) cmp :=
  let P : ZMod64.Prime :=
    { m := p, bounds := hp, prime := ZMod64.PrimeModulus.prime }
  match cfg.rand.nat p 8 with
  | .error error => ⟨none, randErrorState cfg.rand error⟩
  | .ok (value, rand') =>
      let point := ZMod64.ofNat p value
      let first := tryCoprimeCert? P (fpCoeffHom point) false rand' f h
      match first.1 with
      | some cert => ⟨some cert, first.2⟩
      | none =>
          let run := tryCoprimeCert? P (fpCoeffHom point) true first.2 f h
          ⟨run.1, run.2⟩

/-! Sampling pins: a non-power-of-two modulus gets one bounded draw per
coordinate, with deterministic values and exactly the corresponding advanced
state. -/

#guard
  letI : ZMod64.Bounds 5 := ⟨by decide, by decide⟩
  match samplePoints (p := 5) 8 3 (Rand.ofSeed 17) with
  | .error _ => false
  | .ok (points, rand) =>
      [points 0 |>.toNat, points 1 |>.toNat, points 2 |>.toNat] == [4, 3, 1] &&
        rand.state == (Rand.ofSeed 17).next.2.next.2.next.2.state

end Hex.MvPoly
