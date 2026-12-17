/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module
public meta import HexMvGcd.Gcd
public meta import HexMvGcd.Prs
public meta import HexMvGcd.Squarefree
public meta import HexMvPoly.Ring
public import HexMvGcd.Gcd
public import HexMvGcd.Squarefree

public section

/-!
Evaluated regression checks for the multivariate gcd library. Each `#guard`
runs the compiled code on a small fixed input:

* the prime supplies, and the Brown state machine that consumes them: prime
  and point states, image degrees, interpolation, and the fuel bounds;
* the gcd configuration and producer interface, through `gcd` and
  `gcdCertWith`, together with the subresultant fallback certificate;
* `content`, `isSquarefree` and `sqfDecomp` on inputs with known answers.
-/
namespace Hex.MvPoly
/-- Integer polynomials in no variables. -/
private abbrev P0 := MvPoly 0 Int Mono.lex
/-- Integer polynomials in one variable. -/
private abbrev P1 := MvPoly 1 Int Mono.lex
/-- Integer polynomials in two variables. -/
private abbrev P2 := MvPoly 2 Int Mono.lex
/-- Rational polynomials in two variables. -/
private abbrev Q2 := MvPoly 2 Rat Mono.lex
/-- Rational polynomials in three variables. -/
private abbrev Q3 := MvPoly 3 Rat Mono.lex
/-- The largest prime at most `min p (2^31 - 1)`, with its primality evidence, if there is
one. -/
private def brownPrimeAt? (p : Nat) : Option ZMod64.Prime :=
  (ZMod64.primesBelow p 1)[0]?
#guard (brownPrimeSupply 3).map (fun P => P.m) == [2147483647, 2147483629, 2147483587]
/-- State marker proving that a backend received the route-0-reduced pair used
by the fallback reconstruction guards below. -/
private def observedRand {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) : Rand :=
  if content f == 2 && content h == 3 &&
      monoContent f == Mono.zero && monoContent h == Mono.zero then
    Rand.ofSeed 9457
  else
    Rand.ofSeed 1

/-- A producer that never proposes a certificate, returning the `observedRand` marker for the
pair it received. -/
@[instance_reducible] private def decliningProducer : GcdProducer Int where
  propose := fun _ _ _ f h => ⟨none, observedRand f h⟩

/-- A producer that always proposes gcd `1` with the inputs themselves as cofactors and a `.unit`
coprimality certificate, which the checker rejects when the inputs share a nonunit factor;
its random state is `observedRand f h`. -/
@[instance_reducible] private def rejectingProducer : GcdProducer Int where
  propose := fun _ _ _ f h =>
    ⟨some (.mk 1 f h .unit), observedRand f h⟩
#guard checkGcd (0 : P0) 0 (prsCert 0 0)
#guard
  let f : P0 := C 12
  let h : P0 := C 18
  checkGcd f h (prsCert f h)
#guard
  let x : P1 := X 0
  let f := C 12 * x
  let h := C 18 * x
  checkGcd f h (prsCert f h)
#guard
  let x : P1 := X 0
  let common := x + 1
  let f := common * (x + 2)
  let h := common * (x + 3)
  checkGcd f h (prsCert f h)
#guard
  let x : P1 := X 0
  let common := x + 1
  let f := common * (x + 2)
  let h := common * (x + 3)
  checkGcd f h (intArityOneCert f h)
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x + y + 1
  let f := common * (x + 2)
  let h := common * (y + 3)
  checkGcd f h (prsCert f h)
#guard (structuralCert? (0 : P1) 0).isSome
#guard
  letI : GcdProducer Int := rejectingProducer
  let cfg := { GcdConfig.default with rand := Rand.ofSeed 17 }
  let run := gcdCertWith cfg (0 : P1) 0
  checkGcd 0 0 run.cert && run.rand == cfg.rand
#guard
  let x : P1 := X 0
  (intTryCoprimeCert? 8 (Rand.ofSeed 0) (x + 1) (x + 2)).1.isSome
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let f := x + y + 1
  let h := x * y + x + 2
  let run := intTryCoprimeCert? 8 (Rand.ofSeed 17) f h
  match run.1 with
  | some cert => checkGcd f h cert && cert.gcd == 1
  | none => false
/-- Whether a coprimality witness is a route-1 probe certificate. -/
private def isImage {n : Nat} : CoprimeCert n Int Mono.lex → Bool
  | @Cert.Coprime.probes _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
#guard wordPrimes.length == 16 && wordPrimes.all fun P => 2 ^ 30 ≤ P.m
/- A non-unit scalar dividing every coefficient of both inputs is a `content`
   miss, which ends the search at the first prime. -/
#guard
  let v : Fin 1 → MvPoly 1 Int Mono.lex := fun i => X i
  let f := C 2 * (v 0 + 1)
  let h := C 2 * (v 0 + 2)
  let loop := intCoprimeLoop f h (wordPrimes.take 8) 8 (Rand.ofSeed 0)
  let first := intCoprimeLoop f h (wordPrimes.take 1) 1 (Rand.ofSeed 0)
  (match loop.1 with | .error .content => true | _ => false) &&
    loop.2.state == first.2.state
/- The coefficients of `f` in `x` share the factor `y + z`, so a content fold
   in `x` meets a real common factor. One image probe per variable needs no
   contents: route 1 certifies the pair at the first prime. -/
#guard
  let v : Fin 4 → MvPoly 4 Int Mono.lex := fun i => X i
  let f := (v 1 + v 2) * (v 0 * v 1 + v 3 + 2)
  let h := v 0 + v 3 + 5
  match (intCoprimeLoop f h (wordPrimes.take 1) 1 (Rand.ofSeed 0)).1 with
  | .ok cert =>
      checkGcd f h cert && cert.gcd == 1 &&
        isImage cert.coprime
  | .error _ => false
/- Modulo the first of `wordPrimes`, `p`, the factors `y + 1` and `y + 1 + p`
   agree, so every probe in `y` meets a common factor; the search moves on to
   the next prime and certifies. -/
#guard
  let v : Fin 2 → MvPoly 2 Int Mono.lex := fun i => X i
  match wordPrimes.head? with
  | some P =>
      let f := (v 1 + 1) * (v 0 + 1)
      let h := (v 1 + C (1 + (P.m : Int))) * (v 0 + 2)
      match (intTryCoprimeCert? 8 (Rand.ofSeed 0) f h).1 with
      | some cert => checkGcd f h cert && cert.gcd == 1
      | none => false
  | none => false
/- Over `𝔽₂`, `f = y + 1` and `h = y + 1 + x² + x` have equal images in `y`
   at both values of `x`, so no probe certificate exists. Below `2 ^ 16` the
   content-fold certificate is tried next, from the same random state, so
   route 1 certifies the pair from exactly the seeds the content-fold
   certificate alone does, such as `2`. -/
#guard
  letI : ZMod64.Bounds 2 := ⟨by decide, by decide⟩
  letI : ZMod64.PrimeModulus 2 := ZMod64.primeModulusOfPrime (by decide)
  let v : Fin 2 → MvPoly 2 (ZMod64 2) Mono.lex := fun i => X i
  let f := v 1 + C 1
  let h := v 1 + C 1 + v 0 ^ 2 + v 0
  let P : ZMod64.Prime := { m := 2, bounds := inferInstance, prime := by decide }
  (match (probeRun 2 P primeCoeffHom (Rand.ofSeed 0) f h).1 with
    | .error _ => true
    | .ok _ => false) &&
  (List.range 16).all (fun seed =>
    (tryCoprimeCert? P primeCoeffHom false (Rand.ofSeed seed) f h).1.isSome ==
      ((coprimeOps (R := ZMod64 2) 2).tryAt Mono.lex P primeCoeffHom false
        (Rand.ofSeed seed) f h).1.toOption.isSome) &&
  match (tryCoprimeCert? P primeCoeffHom false (Rand.ofSeed 2) f h).1 with
  | some cert => checkGcd f h cert && cert.gcd == 1
  | none => false
/- The checker's two obligations. With `f = 2(x + 1)` and `h = 2(x + 2)` the
   probe in `x` replays, but no scalar weights reach `1`. With
   `f = (y + 1)(x + 1)` and `h = (y + 1)(x + 2)` the probe in `x` and the
   scalar weights replay, but neither input is constant in `y`. -/
#guard
  match wordPrimes.head? with
  | none => false
  | some P =>
      let v : Fin 1 → MvPoly 1 Int Mono.lex := fun i => X i
      let f := C 2 * (v 0 + 1)
      let h := C 2 * (v 0 + 2)
      match (probeVars P (intCoeffHom P) f h (List.finRange 1) (Rand.ofSeed 0)).1 with
      | .ok probes =>
          !checkCoprime f h (.probes Mono.lex P (intCoeffHom P) probes [] [])
      | .error _ => false
#guard
  match wordPrimes.head? with
  | none => false
  | some P =>
      let v : Fin 2 → MvPoly 2 Int Mono.lex := fun i => X i
      let f := (v 1 + 1) * (v 0 + 1)
      let h := (v 1 + 1) * (v 0 + 2)
      match (probeVars P (intCoeffHom P) f h [0] (Rand.ofSeed 0)).1,
          scalarBezout? f h with
      | .ok [probe], some (u, w) =>
          !checkCoprime f h (.probes Mono.lex P (intCoeffHom P) [probe, none] u w)
      | _, _ => false
/- Compiled replay builds no view dense in a large exponent: with `f = x + y^(2^40) + 1`
   and `h = x + 2`, the probe in `y` is omitted because `h` is constant in `y`,
   and the image in `x` is computed term by term. -/
#guard
  match wordPrimes.head? with
  | none => false
  | some P =>
      let v : Fin 2 → MvPoly 2 Int Mono.lex := fun i => X i
      let f := v 0 + monomial #v[0, 2 ^ 40] 1 + 1
      let h := v 0 + 2
      match (probeRun 2 P (intCoeffHom P) (Rand.ofSeed 0) f h).1 with
      | .ok coprime => checkCoprime f h coprime
      | .error _ => false
/- Route 1 certifies a coprime pair over `𝔽₅` at its one prime. -/
#guard
  letI : ZMod64.Bounds 5 := ⟨by decide, by decide⟩
  letI : ZMod64.PrimeModulus 5 := ZMod64.primeModulusOfPrime (by decide)
  let v : Fin 3 → MvPoly 3 (ZMod64 5) Mono.lex := fun i => X i
  let f := (v 1 + C 1) * v 0 + (v 1 + v 2 + C 2)
  let h := v 0
  let P : ZMod64.Prime := { m := 5, bounds := inferInstance, prime := by decide }
  match (tryCoprimeCert? P primeCoeffHom false (Rand.ofSeed 0) f h).1 with
  | some cert => checkGcd f h cert && cert.gcd == 1
  | none => false
/- The same at the word-sized prime `65537`. -/
#guard
  letI : ZMod64.Bounds 65537 := ⟨by decide, by decide⟩
  letI : ZMod64.PrimeModulus 65537 := ZMod64.primeModulusOfPrime (by decide)
  let v : Fin 3 → MvPoly 3 (ZMod64 65537) Mono.lex := fun i => X i
  let f := (v 1 - C 7066) * v 0 + (v 1 + v 2 - C 14132)
  let h := v 0
  let P : ZMod64.Prime := { m := 65537, bounds := inferInstance, prime := by decide }
  match (tryCoprimeCert? P primeCoeffHom false (Rand.ofSeed 0) f h).1 with
  | some cert => checkGcd f h cert && cert.gcd == 1
  | none => false
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let f := C 6 * x * y * (x + 1)
  let h := C 9 * x * y * (y + 1)
  match structuralReduction? f h with
  | none => false
  | some reduced =>
      let run := intFastProposal GcdConfig.default reduced.left reduced.right
      match run.cert?.bind (restoreStructural? f h reduced) with
      | some cert => checkGcd f h cert && cert.gcd == C 3 * x * y
      | none => false
#guard
  let x : P1 := X 0
  let common := x + 1
  (intTryCoprimeCert? 8 (Rand.ofSeed 0)
    (common * (x + 2)) (common * (x + 3))).1.isNone
#guard
  let x : P1 := X 0
  let common := x + 1
  let f := common * (x + 2)
  let h := common * (x + 3)
  let cfg : GcdConfig :=
    { GcdConfig.default with brownPrimeFuel := 0, brownPointFuel := 0 }
  let cfg : GcdConfig := { cfg with heuristicBitBudget := 0 }
  let proposal := GcdProducer.propose Mono.lex cfg f h
  match proposal.cert? with
  | some cert => cert.gcd == common && checkGcd f h cert
  | none => false
#guard
  let x : P1 := X 0
  (intHeuristicCert? { GcdConfig.default with heuristicBitBudget := 0 }
    (x + 1) (x + 2)).isNone
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x + y + 1
  let f := common * (x + 2)
  let h := common * (y + 3)
  (checkedCandidate? f h (intHeuristicCandidateAt f h 101)).isSome
/- The integer candidate checker certifies dense coprime cofactors with a
   route-1 image witness, and still rejects a non-divisor. -/
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x * y + x + 2
  let cofL := x ^ 2 + 3 * x * y + y ^ 2 + 1
  let cofR := x ^ 2 * y + x + 5 * y + 7
  let f := common * cofL
  let h := common * cofR
  (match intCheckedCandidate? f h common with
   | some cert => checkGcd f h cert && cert.gcd == common && isImage cert.coprime
   | none => false) &&
    ((checkedCandidate? f h common).map (isImage ·.coprime)) == some false &&
    (intCheckedCandidate? f h (x + 1)).isNone
/- Cofactors that agree modulo `coprimePrime` leave the route-1 image
   inconclusive, and the checker falls back to PRS. -/
#guard
  match coprimePrime with
  | none => false
  | some P =>
    let x : P2 := X 0
    let y : P2 := X 1
    let common := x * y + x + 2
    let cofL := x + y
    let cofR := x + y + C (P.m : Int)
    let f := common * cofL
    let h := common * cofR
    (wordCoprime? cofL cofR).isNone &&
      (match intCheckedCandidate? f h common with
       | some cert => checkGcd f h cert && cert.gcd == common && !isImage cert.coprime
       | none => false)
#guard
  let x : P1 := X 0
  let common := x + 1
  let f := common * x
  let h := common * (x ^ 2 + 1)
  match remainderCert? f h with
  | some cert => checkGcd f h cert && cert.gcd == common
  | none => false
#guard
  let x : P1 := X 0
  let f := x
  let h := x ^ 2 + 1
  match unitRemainderCert? f h with
  | some cert => checkCoprime f h cert
  | none => false
#guard
  let x : P1 := X 0
  let f := x
  let h := x + 5
  (checkedCandidate? f h (intHeuristicCandidateAt f h 5)).isNone
#guard
  letI : GcdProducer Int := decliningProducer
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x + 1
  let f := C 6 * x * y * common * (x + 2)
  let h := C 9 * x * y * common * (y + 3)
  let run := gcdCertWith GcdConfig.default f h
  checkGcd f h run.cert &&
    run.cert.gcd == C 3 * x * y * common &&
    run.rand == Rand.ofSeed 9457
#guard
  letI : GcdProducer Int := rejectingProducer
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x + 1
  let f := C 6 * x * y * common * (x + 2)
  let h := C 9 * x * y * common * (y + 3)
  let run := gcdCertWith GcdConfig.default f h
  checkGcd f h run.cert &&
    run.cert.gcd == C 3 * x * y * common &&
    run.rand == Rand.ofSeed 9457
#guard
  let state : BrownPointState :=
    { bestDegree? := some 2, accepted := 3 }
  let offered := state.offer false true 1
  offered.1 == .bad && offered.2 == state
#guard
  let state : BrownPointState :=
    { bestDegree? := some 2, accepted := 3 }
  let larger := state.offer true true 4
  let smaller := state.offer true true 1
  larger.1 == .unlucky && larger.2 == state &&
    smaller.1 == .restart &&
    smaller.2 == { bestDegree? := some 1, accepted := 1 }
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  brownMainIndex (x ^ 5 + y) (x ^ 4 + y) == some (1 : Fin 2)
#guard
  let x : Q2 := X 0
  let y : Q2 := X 1
  let gamma : MvPoly 1 Rat Mono.lex := X 0
  brownPointBad 0 gamma (y * x + 1) (y * x + 2)
#guard
  let x : Mono 1 := Mono.unit 0
  let state : BrownPrimeState 1 :=
    { bestDegree? := some 1, support := [Mono.zero, x], stableRounds := 0 }
  let same := state.offer true true 1 [Mono.zero, x]
  let changed := state.offer true true 1 [x]
  same.1 == .stable && same.2.stableRounds == 1 &&
    changed.1 == .restart && changed.2.stableRounds == 0
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let integral := x + C 2 * y ^ 3 + y ^ 2
  match brownPrimeAt? 2, brownPrimeAt? 3 with
  | some p2, some p3 =>
      let low := mapCoeffs (@ZMod64.intCast p2.m p2.bounds) integral
      let high := mapCoeffs (@ZMod64.intCast p3.m p3.bounds) integral
      let main := brownMainIndex integral integral
      let lowDegree := brownImageDegree main low
      let highDegree := brownImageDegree main high
      let first := ({} : BrownPrimeState 2).offer
        true true highDegree high.monomials
      let second := first.2.offer true true lowDegree low.monomials
      let third := second.2.offer true true highDegree high.monomials
      high.totalDegree == 3 && low.totalDegree == 2 &&
        highDegree == 1 && lowDegree == 1 &&
        first.1 == .accumulate && second.1 == .restart &&
        third.1 == .restart && third.2.bestDegree? == some 1
  | _, _ => false
#guard
  match brownCorrectImage? (2 : Rat) (DensePoly.ofList [1, 1]) with
  | some image => image == DensePoly.ofList [2, 2]
  | none => false
#guard
  let samples : List (Rat × MvPoly 0 Rat Mono.lex) :=
    [(0, C 2), (1, C 5)]
  match brownInterpolate? samples with
  | some interpolation =>
      interpolation == DensePoly.ofList [C 2, C 3]
  | none => false
#guard
  let x : P1 := X 0
  let common := C 2 * x + 1
  let f := common * (x + 1)
  let h := common * (x + 2)
  match intBrownCert? Mono.lex GcdConfig.default f h with
  | some cert => checkGcd f h cert
  | none => false
#guard
  let x : Q2 := X 0
  let y : Q2 := X 1
  let common := x + y + 1
  let f := common * (x + 2)
  let h := common * (y + 3)
  match brownFieldCert? 12 [0, 1, 2, 3] f h with
  | some cert => checkGcd f h cert && cert.gcd == common
  | none => false
#guard
  let x : Q3 := X 0
  let y : Q3 := X 1
  let z : Q3 := X 2
  let common := x + y + z + 1
  let f := common * (x + 2)
  let h := common * (x + 3)
  match brownFieldCert? 12 [0, 1, 2] f h with
  | some cert => checkGcd f h cert && cert.gcd == common
  | none => false
#guard
  let x : Q2 := X 0
  let y : Q2 := X 1
  let left := C ((1 : Rat) / 2) * x + C ((1 : Rat) / 3) * y + 1
  let right := C ((1 : Rat) / 5) * x * y + x + 2
  match (ratLiftCoprime? GcdConfig.default left right).1 with
  | some cert => checkCoprime left right cert
  | none => false
#guard
  let x : Q2 := X 0
  let p := -(C ((1 : Rat) / 2) * x + 1)
  let model := ratPrimitiveModel p
  C model.scale * intModelToRat model.poly == p
#guard
  let x : Q2 := X 0
  let y : Q2 := X 1
  let common := C ((1 : Rat) / 2) * x + C ((1 : Rat) / 3) * y + 1
  let f := common * (x + C ((1 : Rat) / 5))
  let h := common * (y + C ((1 : Rat) / 7))
  match (ratIntegerLiftCert? GcdConfig.default f h).cert? with
  | some cert => checkGcd f h cert
  | none => false
#guard
  let x : Q2 := X 0
  let y : Q2 := X 1
  let f := C ((1 : Rat) / 2) * x + C ((1 : Rat) / 3) * y + 1
  let h := C ((1 : Rat) / 5) * x * y + x + 2
  let cfg := { GcdConfig.default with rand := Rand.ofSeed 23 }
  let left := ratPrimitiveModel f
  let right := ratPrimitiveModel h
  let proposal := intConcreteProposal Mono.lex cfg left.poly right.poly
  let first := gcdCertWith cfg left.poly right.poly
  let nextCfg := { cfg with rand := first.rand }
  let second := gcdCertWith nextCfg left.poly right.poly
  let lifted := ratIntegerLiftCert? cfg f h
  match proposal.cert? with
  | some proposed =>
      checkGcd left.poly right.poly proposed &&
        first.cert.gcd == proposed.gcd &&
        lifted.rand == second.rand && lifted.rand != cfg.rand &&
        match lifted.cert? with
        | some cert => checkGcd f h cert
        | none => false
  | none => false
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := x + y + 1
  let f := common * (x + 2)
  let h := common * (y + 3)
  let cfg : GcdConfig :=
    { GcdConfig.default with brownPrimeFuel := 8, brownPointFuel := 8 }
  match intBrownModularCert? cfg f h with
  | some cert => checkGcd f h cert && cert.gcd == common
  | none => false
/- An input symmetric in two variables: at the layer interpolating `x₁` the
   images at `b₁` and `b₂` agree whenever `b₁ + b₂ ≡ 2x₄`, so a stop on one
   confirming point would accept a wrong interpolant at nearly every prime. -/
#guard
  let x : Fin 5 → MvPoly 5 Int Mono.lex := fun i => X i
  let g := (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + x 2 ^ 2 - 1
  let f := g ^ 2
  let h := MvPoly.derivative 0 f
  match intBrownModularCert? GcdConfig.default f h with
  | some cert => checkGcd f h cert && cert.gcd == g
  | none => false
/- At `p = 5` every evaluation point of the outer variable is lucky, and
   the completed field image is the gcd itself. -/
#guard
  let x : Fin 5 → MvPoly 5 Int Mono.lex := fun i => X i
  let g := (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + x 2 ^ 2 - 1
  let f := g ^ 2
  let h := MvPoly.derivative 0 f
  match brownPrimeAt? 5 with
  | some prime =>
      match intBrownImage? 4096 f h prime with
      | none => false
      | some image =>
          letI : ZMod64.Bounds prime.m := prime.bounds
          letI : ZMod64.PrimeModulus prime.m :=
            ZMod64.primeModulusOfPrime prime.prime
          let expected := mapCoeffs (ZMod64.intCast prime.m) g
          image.support == expected.monomials &&
            image.residues == expected.termsList.map
              (fun term => Int.ofNat term.2.toNat)
  | none => false
#guard
  let lower : BrownOpsAt Id Rat 1 :=
    { candidate? := fun _ _ _ _ _ _ => pure none }
  let x : Q2 := X 0
  let y : Q2 := X 1
  let common := x + y + 1
  let f := common * (x + 2)
  let h := common * (y + 3)
  (Id.run ((brownStepOps (pure PUnit.unit) lower).candidate? Mono.lex 8 [0, 1, 2] f h)).isNone
/- At `z = 3` the interpolant predicts the next image, and taking its content needs a lower
   gcd that declines on these points; the layer keeps sampling instead of declining. -/
#guard
  let x : Q3 := X 0
  let y : Q3 := X 1
  let z : Q3 := X 2
  let g := x ^ 2 + (3 + y * (z - 1) * (z - 3)) * x + 8 + y * z * (z - 2) +
    z * (z - 1) * (z - 2) * (z - 3)
  match Id.run ((brownOps (pure PUnit.unit) 3).candidate? Mono.lex 6 [0, 1, 2, 3, 4, 5]
      (g * (1 + x)) (g * (1 + 2 * x))) with
  | some candidate => polyNormalize candidate == polyNormalize g
  | none => false
#guard
  let x : P2 := X 0
  let f := C 2 * x + 1
  let h := C 2 * x + 3
  match brownPrimeAt? 2 with
  | some prime => (intBrownImage? 4 f h prime).isNone
  | none => false
#guard
  let x : P2 := X 0
  let f := x
  let h := x + 2
  match brownPrimeAt? 2, brownPrimeAt? 3 with
  | some p2, some p3 =>
      match intBrownImage? 4 f h p2, intBrownImage? 4 f h p3 with
      | some image2, some image3 =>
          let first := ({} : BrownPrimeState 2).offer
            true true image2.mainDegree image2.support
          let second := first.2.offer
            true true image3.mainDegree image3.support
          first.1 == .accumulate && second.1 == .restart
      | _, _ => false
  | _, _ => false
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := C 2 * x + y + 1
  let f := common * (x + 1)
  let h := common * (y + 2)
  match brownPrimeAt? 5 with
  | some prime =>
      match intBrownImage? 8 f h prime with
      | none => false
      | some image =>
          letI : ZMod64.Bounds prime.m := prime.bounds
          letI : ZMod64.PrimeModulus prime.m :=
            ZMod64.primeModulusOfPrime prime.prime
          let expected := mapCoeffs (ZMod64.intCast prime.m) common
          image.support == expected.monomials &&
            image.residues == expected.termsList.map
              (fun term => Int.ofNat term.2.toNat)
  | none => false
-- The image screen accepts the image gcd, and rejects a candidate that does
-- not divide or that leaves a common factor in the cofactors.
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let common := C 2 * x + y + 1
  match brownPrimeAt? 5 with
  | some prime =>
      letI : ZMod64.Bounds prime.m := prime.bounds
      letI : ZMod64.PrimeModulus prime.m :=
        ZMod64.primeModulusOfPrime prime.prime
      let image := mapCoeffs (ZMod64.intCast prime.m)
      let f := image (common * (x + 1))
      let h := image (common * (y + 2))
      probedCandidate prime primeCoeffHom f h (image common) == some true &&
        probedCandidate prime primeCoeffHom f h (image (x + 1)) == none &&
        probedCandidate prime primeCoeffHom f h 1 == some false
  | none => false
-- Over `𝔽₂` the probes cannot separate these coprime cofactors, so the image
-- is skipped rather than certified: the prime layer moves to its next prime.
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let f := y ^ 2 + y + 1
  let h := f + x ^ 2 + x
  match brownPrimeAt? 2 with
  | some prime =>
      letI : ZMod64.Bounds prime.m := prime.bounds
      letI : ZMod64.PrimeModulus prime.m :=
        ZMod64.primeModulusOfPrime prime.prime
      let image := mapCoeffs (ZMod64.intCast prime.m)
      probedCandidate prime primeCoeffHom (image f) (image h) 1 == some false &&
        (intBrownImage? 4 f h prime).isNone
  | none => false
-- Over `𝔽₂` the leading coefficient `y² + y` vanishes at every point, so the
-- probes on `x` always lose a degree; the unit remainder `f mod x = 1` still
-- shows the cofactors coprime.
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let f := (y ^ 2 + y) * x + 1
  match brownPrimeAt? 2 with
  | some prime =>
      letI : ZMod64.Bounds prime.m := prime.bounds
      letI : ZMod64.PrimeModulus prime.m :=
        ZMod64.primeModulusOfPrime prime.prime
      let image := mapCoeffs (ZMod64.intCast prime.m)
      (probeRun 2 prime primeCoeffHom (Rand.ofSeed 0) (image f)
          (image x)).1.toOption.isNone &&
        probedCandidate prime primeCoeffHom (image f) (image x) 1 == some true
  | none => false
#guard
  let d := sqfDecomp (C 6 : P1)
  d.content == 6 && d.factors.isEmpty
#guard
  let d := sqfDecomp (C (-6) : P1)
  d.content == -6 && d.factors.isEmpty
#guard
  let x : P1 := X 0
  !isSquarefree ((x + 1) ^ 2)
#guard
  let x : P1 := X 0
  isSquarefree ((x + 1) * (x + 2))
#guard
  let x : P1 := X 0
  let p := (x + 1) ^ 2 * (x + 2) ^ 3
  radical p == (x + 1) * (x + 2)
#guard
  let x : P1 := X 0
  let p := (C 6 : P1) * (x + 1) ^ 2 * (x + 2) ^ 3
  let d := sqfDecomp p
  d.factors.foldl
    (fun acc f => acc * f.factor ^ f.multiplicity) (C d.content) == p
#guard
  let x : P2 := X 0
  let y : P2 := X 1
  let p := (x + 1) * (y + 1) ^ 2
  let d := sqfDecomp p
  d.factors.map (fun f => f.multiplicity) == [1, 2] &&
    d.factors.foldl
      (fun acc f => acc * f.factor ^ f.multiplicity) (C d.content) == p
end Hex.MvPoly
