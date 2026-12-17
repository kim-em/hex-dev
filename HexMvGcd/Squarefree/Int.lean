/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd.Squarefree

@[expose] public section
set_option backward.proofsInPublic true

/-!
A faster integer squarefree decomposition with the same value as `sqfDecomp`.

`sqfDecomp` is generic in the coefficient ring, so the only facts available
about its gcds are the certificates the dispatcher replays. Over `Int` the
lawful coefficient instances make the canonical gcd unique: any checked
certificate names the same normalized polynomial. `intGcd` uses that to
return `1` as soon as one image coprimality certificate at a word-sized prime
replays, instead of running the dispatcher's prepasses and small-prime search
first. When the pair is not coprime, `wordGcdCert?` proposes a heuristic
candidate and certifies its cofactors' coprimality with the same image
certificate; the dispatcher would certify them by PRS, which on the
cofactors of a repeated factor costs seconds. `intGcdCof` keeps the
certificate's cofactors as the quotients, and `intQuotient` and `intYunLoop`
skip exact divisions whose value is already determined. `intContentIn` folds
`intGcd` over the nonzero coefficients, smallest first, and stops at a
unit; uniqueness of the normalized content makes the order irrelevant. `intSqfDecomp` is
`sqfDecomp` with those substitutions, and `intSqfDecomp_eq` proves the two
equal, so callers over `Int` can use it through `@[csimp]`.
-/

namespace Hex.MvPoly

attribute [local instance] Lean.Grind.Semiring.natCast

variable {n : Nat} {cmp : Mono n → Mono n → Ordering}

/-- Any replayed gcd certificate names the canonical gcd. -/
theorem gcd_eq_of_checkGcd {R : Type _} [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    {f h : MvPoly n R cmp} {cert : GcdCert n R cmp}
    (hc : checkGcd f h cert = true) : gcd f h = cert.gcd := by
  have hres := checkGcd_sound hc
  have hgreat := hres.greatest
  rcases hres with ⟨hf, hh, hnorm, _⟩
  have hcertDvd : cert.gcd ∣ gcd f h := by
    apply dvd_gcd
    · exact ⟨cert.cofL, hf.trans (MvPoly.mul_comm _ _)⟩
    · exact ⟨cert.cofR, hh.trans (MvPoly.mul_comm _ _)⟩
  have hgcdDvd : gcd f h ∣ cert.gcd :=
    hgreat _ (gcd_dvd_left f h) (gcd_dvd_right f h)
  rw [eq_polyNormalize_of_dvd _ _ (gcd_normalized f h) hgcdDvd hcertDvd, hnorm]

/-- A certificate returned by route 1 has replayed and has gcd `1`. -/
theorem tryCoprimeCert?_gcd {R : Type _} [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    {P : ZMod64.Prime} {φ : @CoeffHom R P.m _ _ _ _ P.bounds}
    {exact : Bool} {rand : Rand} {f h : MvPoly n R cmp}
    {cert : GcdCert n R cmp}
    (hc : (tryCoprimeCert? P φ exact rand f h).1 = some cert) :
    checkGcd f h cert = true ∧ cert.gcd = 1 := by
  unfold tryCoprimeCert? coprimeRun at hc
  dsimp only at hc
  split at hc
  · simp [Except.toOption] at hc
  · rename_i coprime _
    by_cases hcheck : checkGcd f h (GcdCert.mk 1 f h coprime) = true
    · simp only [hcheck, ↓reduceIte, Except.toOption, Option.some.injEq] at hc
      subst hc
      exact ⟨hcheck, rfl⟩
    · simp [hcheck, Except.toOption] at hc

/-- Replay a gcd candidate with the given cofactors. Their coprimality witness
is a route-1 image certificate at `coprimePrime`, not the PRS certificate
`checkedCandidate?` falls back to: on the cofactors of a repeated factor that
PRS costs more than the rest of the gcd. `checkGcd` is the acceptance gate.

The product identities are tested first, degrees before products: a wrong
heuristic candidate comes with arbitrary cofactors, and the coprimality search
on those can run far longer than the whole gcd. -/
def wordCertify? [IsMonomialOrder cmp] (f h g cofL cofR : MvPoly n Int cmp) :
    Option (GcdCert n Int cmp) :=
  if (f != 0 && g.totalDegree + cofL.totalDegree != f.totalDegree) ||
      (h != 0 && g.totalDegree + cofR.totalDegree != h.totalDegree) ||
      g * cofL != f || g * cofR != h then none
  else
  match wordCoprime? cofL cofR with
  | none => none
  | some coprime =>
      let cert := GcdCert.mk g cofL cofR coprime
      if checkGcd f h cert then some cert else none

/-- Certify a gcd candidate `g`. Proposed cofactors are tried first; if they
are absent or rejected, the cofactors come from exact division. -/
def wordCandidate? [IsMonomialOrder cmp] (f h g : MvPoly n Int cmp)
    (cofL? cofR? : Option (MvPoly n Int cmp)) : Option (GcdCert n Int cmp) :=
  if g == 0 then none
  else
    let proposed := match cofL?, cofR? with
      | some cofL, some cofR => wordCertify? f h g cofL cofR
      | _, _ => none
    match proposed with
    | some cert => some cert
    | none =>
        match divExact? f g, divExact? h g with
        | some cofL, some cofR => wordCertify? f h g cofL cofR
        | _, _ => none

/-- `heuristicEval` by Horner's rule over the terms in decreasing Kronecker
position: `heuristicEval` raises the base to every term's full position, while
this multiplies the running value only by the gap to the next term. -/
def kroneckerEval [IsMonomialOrder cmp] (degrees : Mono n) (base : Nat)
    (p : MvPoly n Int cmp) : Int :=
  let strides := (List.finRange n).map fun i => (i, heuristicStride degrees i)
  let position := fun (m : Mono n) =>
    strides.foldl (fun acc entry => acc + m[entry.1] * entry.2) 0
  let terms : Array (Nat × Int) :=
    (p.termsList.map fun term => (position term.1, term.2)).toArray.qsort
      fun a b => a.1 > b.1
  let b : Int := Int.ofNat base
  let state := terms.foldl
    (fun (state : Int × Nat) term => (state.1 * b ^ (state.2 - term.1) + term.2, term.1))
    (0, (terms[0]?.map (·.1)).getD 0)
  state.1 * b ^ state.2

/-- The polynomial whose Kronecker image is `value / divisor`, if that integer
division is exact. -/
def kroneckerQuotient? [IsMonomialOrder cmp] (degrees : Mono n) (base : Nat)
    (value divisor : Int) : Option (MvPoly n Int cmp) :=
  if divisor == 0 || value % divisor != 0 then none
  else some (heuristicReconstruct degrees base (value / divisor))

/-- One heuristic (GCDHEU) candidate, as `intHeuristicCandidateAt` computes
it but through `kroneckerEval`, together with both cofactors read off the
same images: the cofactor of `f` is reconstructed from `f(ξ) / g(ξ)`. -/
def kroneckerGuess [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) (base : Nat) :
    MvPoly n Int cmp × Option (MvPoly n Int cmp) × Option (MvPoly n Int cmp) :=
  let degrees := Mono.lcm f.degrees h.degrees
  let fContent := content f
  let hContent := content h
  let fValue := kroneckerEval degrees base f
  let hValue := kroneckerEval degrees base h
  let value : Int := Int.ofNat (Int.gcd (fValue / fContent) (hValue / hContent))
  let raw := heuristicReconstruct (cmp := cmp) degrees base value
  let g := polyNormalize (C (GcdOps.gcd fContent hContent) * primPart raw)
  let gValue := kroneckerEval degrees base g
  (g, kroneckerQuotient? degrees base fValue gValue,
    kroneckerQuotient? degrees base hValue gValue)

/-- Up to `tries` heuristic candidates at growing evaluation bases, each
certified by `wordCandidate?`. A base whose projected evaluation size exceeds
the default heuristic bit budget ends the search. -/
def wordHeuristicLoop [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    Nat → Nat → Option (GcdCert n Int cmp)
  | 0, _ => none
  | tries + 1, base =>
      if intHeuristicCost f h base > GcdConfig.default.heuristicBitBudget then none
      else
        let guess := kroneckerGuess f h base
        match wordCandidate? f h guess.1 guess.2.1 guess.2.2 with
        | some cert => some cert
        | none => wordHeuristicLoop f h tries (2 * base + 1)

/-- The non-coprime fast route of `intGcd`: heuristic candidates, starting
from the dispatcher's first base, certified at `coprimePrime`. -/
def wordGcdCert? [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    Option (GcdCert n Int cmp) :=
  wordHeuristicLoop f h 4
    (max 3 (2 * max (heuristicCoeffNorm f) (heuristicCoeffNorm h) + 1))

/-- A certificate returned by `wordCertify?` passes `checkGcd`. -/
theorem wordCertify?_checks [IsMonomialOrder cmp]
    {f h g cofL cofR : MvPoly n Int cmp} {cert : GcdCert n Int cmp}
    (hc : wordCertify? f h g cofL cofR = some cert) : checkGcd f h cert = true := by
  unfold wordCertify? at hc
  split at hc
  · contradiction
  split at hc
  · contradiction
  · dsimp only at hc
    split at hc
    · rename_i hcheck
      cases hc
      exact hcheck
    · contradiction

/-- A certificate returned by `wordCandidate?` passes `checkGcd`. -/
theorem wordCandidate?_checks [IsMonomialOrder cmp]
    {f h g : MvPoly n Int cmp} {cofL? cofR? : Option (MvPoly n Int cmp)}
    {cert : GcdCert n Int cmp}
    (hc : wordCandidate? f h g cofL? cofR? = some cert) : checkGcd f h cert = true := by
  unfold wordCandidate? at hc
  split at hc
  · contradiction
  · dsimp only at hc
    split at hc
    · rename_i hprop
      cases hc
      revert hprop
      split
      · exact wordCertify?_checks
      · intro h; contradiction
    · split at hc
      · exact wordCertify?_checks hc
      · contradiction

/-- A certificate returned by `wordHeuristicLoop` passes `checkGcd`. -/
theorem wordHeuristicLoop_checks [IsMonomialOrder cmp]
    {f h : MvPoly n Int cmp} {tries base : Nat} {cert : GcdCert n Int cmp}
    (hc : wordHeuristicLoop f h tries base = some cert) : checkGcd f h cert = true := by
  induction tries generalizing base with
  | zero => simp [wordHeuristicLoop] at hc
  | succ tries ih =>
      unfold wordHeuristicLoop at hc
      split at hc
      · contradiction
      · dsimp only at hc
        split at hc
        · rename_i hcand
          cases hc
          exact wordCandidate?_checks hcand
        · exact ih hc

/-- A certificate returned by `wordGcdCert?` passes `checkGcd`, so by uniqueness of the canonical
gcd over `Int` it names `gcd f h`. -/
theorem wordGcdCert?_checks [IsMonomialOrder cmp]
    {f h : MvPoly n Int cmp} {cert : GcdCert n Int cmp}
    (hc : wordGcdCert? f h = some cert) : checkGcd f h cert = true :=
  wordHeuristicLoop_checks hc

/-- `gcd` over `Int`. Zero and unit arguments are answered directly. Otherwise
one route-1 image certificate at `coprimePrime` is tried first; if it replays
the gcd is `1`. If not, `wordGcdCert?` proposes the gcd, and only if it
declines does the dispatcher run. -/
def intGcd [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) : MvPoly n Int cmp :=
  if h == 0 then polyNormalize f
  else if f == 0 then polyNormalize h
  else if polyIsUnit f || polyIsUnit h then 1
  else
    match coprimePrime with
    | none => gcd f h
    | some P =>
        match (tryCoprimeCert? P (intCoeffHom P) false (Rand.ofSeed 0) f h).1 with
        | some _ => 1
        | none =>
            match wordGcdCert? f h with
            | some cert => cert.gcd
            | none => gcd f h

/-- `intGcd` computes the canonical gcd `gcd`. -/
theorem intGcd_eq [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    intGcd f h = gcd f h := by
  unfold intGcd
  by_cases hh : h = 0
  · subst hh
    simp [gcd_zero_right]
  · have hh' : (h == 0) = false := by simpa using hh
    rw [hh']
    by_cases hf : f = 0
    · subst hf
      simp [gcd_zero_left]
    · have hf' : (f == 0) = false := by simpa using hf
      rw [hf']
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hunit : (polyIsUnit f || polyIsUnit h) = true
      · simp only [hunit, ↓reduceIte]
        rcases Bool.or_eq_true_iff.mp hunit with hu | hu
        · exact (gcd_eq_one_of_left_unit f h hu).symm
        · exact (gcd_eq_one_of_right_unit f h hu).symm
      · simp only [hunit, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · split
          · rename_i cert hcert
            rcases tryCoprimeCert?_gcd hcert with ⟨hcheck, hone⟩
            rw [gcd_eq_of_checkGcd hcheck, hone]
          · split
            · rename_i cert hcert
              exact (gcd_eq_of_checkGcd (wordGcdCert?_checks hcert)).symm
            · rfl

/-- `quotient` over `Int`, skipping the division loop when the divisor is `1`,
equal to the dividend, or the dividend is zero. -/
def intQuotient [IsMonomialOrder cmp] (f g : MvPoly n Int cmp) : MvPoly n Int cmp :=
  if g == 1 then f
  else if f == 0 then 0
  else if f == g then 1
  else quotient f g

/-- The integer polynomial `1` is nonzero. -/
private theorem one_ne_zero' [IsMonomialOrder cmp] : (1 : MvPoly n Int cmp) ≠ 0 := by
  intro h
  have := congrArg (coeff Mono.zero) h
  simp at this

/-- `intQuotient` agrees with `quotient`. -/
theorem intQuotient_eq [IsMonomialOrder cmp] (f g : MvPoly n Int cmp) :
    intQuotient f g = quotient f g := by
  unfold intQuotient
  by_cases hg : g = 1
  · subst hg
    simp only [beq_self_eq_true, ↓reduceIte]
    have hdiv : divExact? f 1 = some f :=
      (divExact?_eq one_ne_zero').mpr (MvPoly.mul_one f).symm
    rw [quotient, hdiv]
    rfl
  · have hg' : (g == 1) = false := by simpa using hg
    rw [hg']
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hf : f = 0
    · subst hf
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold quotient divExact?
      split <;> rfl
    · have hf' : (f == 0) = false := by simpa using hf
      rw [hf']
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hfg : f = g
      · subst hfg
        simp only [beq_self_eq_true, ↓reduceIte]
        have hdiv : divExact? f f = some 1 :=
          (divExact?_eq hf).mpr (MvPoly.one_mul f).symm
        rw [quotient, hdiv]
        rfl
      · have hfg' : (f == g) = false := by simpa using hfg
        rw [hfg']
        rfl

/-- `divExact?` over `Int`, answering a division by `1` directly. -/
def intDivExact? [IsMonomialOrder cmp] (f g : MvPoly n Int cmp) :
    Option (MvPoly n Int cmp) :=
  if g == 1 then some f else divExact? f g

/-- `intDivExact?` agrees with `divExact?`. -/
theorem intDivExact?_eq [IsMonomialOrder cmp] (f g : MvPoly n Int cmp) :
    intDivExact? f g = divExact? f g := by
  unfold intDivExact?
  by_cases hg : g = 1
  · subst hg
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ((divExact?_eq one_ne_zero').mpr (MvPoly.mul_one f).symm).symm
  · have hg' : (g == 1) = false := by simpa using hg
    rw [hg']
    rfl

/-- The images of `f` and `h` in variable `i` at `coprimePrime` and the first
sampled point. `some true`: the image of `f` keeps its degree in `i` and the
two images are coprime, with their Bezout identity checked rather than
trusted; with `contentIn i Mono.lex f = 1` this decides `gcd f h = 1`
(`gcd_eq_one_of_imageCoprime`) without the coefficient-content folds that a
`split` certificate replays. `some false`: the image of `f` keeps its degree
and the images share a factor, which a route-1 attempt would find again.
`none`: inconclusive. -/
def imageCoprime {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (n + 1)) (f h : MvPoly (n + 1) Int cmp) :
    Option Bool :=
  match coprimePrime with
  | none => none
  | some P =>
      letI : ZMod64.Bounds P.m := P.bounds
      letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
      match samplePoints 8 n (Rand.ofSeed 0) with
      | .error _ => none
      | .ok (points, _) =>
          let fImage := imageAt P (intCoeffHom P) points i Mono.lex f
          if decide (fImage ≠ 0) &&
              decide (fImage.degree? = (toUnivariate i Mono.lex f).degree?) then
            let hImage := imageAt P (intCoeffHom P) points i Mono.lex h
            let xg := DensePoly.xgcd fImage hImage
            let scalar := xg.gcd.coeff 0
            let alpha := DensePoly.scaleImpl scalar⁻¹ xg.left
            let beta := DensePoly.scaleImpl scalar⁻¹ xg.right
            if alpha * fImage + beta * hImage == 1 then some true
            else if 1 < xg.gcd.size then some false
            else none
          else none

/-- A primitive `f` whose image keeps its degree and is coprime to the image of
`h` is coprime to `h`. -/
theorem gcd_eq_one_of_imageCoprime {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] {i : Fin (n + 1)} {f h : MvPoly (n + 1) Int cmp}
    (hc : imageCoprime i f h = some true) (hcontent : contentIn i Mono.lex f = 1) :
    gcd f h = 1 := by
  unfold imageCoprime at hc
  split at hc
  · contradiction
  · rename_i P _
    letI : ZMod64.Bounds P.m := P.bounds
    letI : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime
    split at hc
    · contradiction
    · rename_i points _ _
      dsimp only at hc
      split at hc
      · rename_i hfacts
        split at hc
        · rename_i hbez
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfacts
          rcases hfacts with ⟨hne, hdeg⟩
          have hbez := beq_iff_eq.mp hbez
          have hprimitive : ∀ c : MvPoly n Int Mono.lex,
              (∀ k, c ∣ (toUnivariate i Mono.lex f).coeff k) → ∃ w, c * w = 1 := by
            intro c hc
            rcases (hcontent ▸ dvd_contentIn i Mono.lex f c hc) with ⟨w, hw⟩
            exact ⟨w, (MvPoly.mul_comm c w).trans hw.symm⟩
          have hcop := coprime_of_primitive_image P (intCoeffHom P) points i
            hprimitive hdeg hne hbez
          rcases hcop (gcd f h) (gcd_dvd_left f h) (gcd_dvd_right f h) with ⟨u, hu⟩
          have hunit : polyIsUnit (gcd f h) = true := (polyIsUnit_iff _).mpr ⟨u, hu⟩
          calc
            gcd f h = polyNormalize (gcd f h) := (gcd_normalized f h).symm
            _ = 1 := polyNormalize_unit _ hunit
        · split at hc <;> simp at hc
      · contradiction

/-- `intGcd` together with the quotients of both arguments by it. When a
certificate decides the gcd, the quotients are its cofactors, so they are not
divided out a second time. -/
def intGcdCof [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    MvPoly n Int cmp × MvPoly n Int cmp × MvPoly n Int cmp :=
  let divided := fun (g : MvPoly n Int cmp) => (g, intQuotient f g, intQuotient h g)
  if h == 0 || f == 0 || polyIsUnit f || polyIsUnit h then divided (intGcd f h)
  else
    match coprimePrime with
    | none => divided (gcd f h)
    | some P =>
        match (tryCoprimeCert? P (intCoeffHom P) false (Rand.ofSeed 0) f h).1 with
        | some _ => (1, f, h)
        | none =>
            match wordGcdCert? f h with
            | some cert => (cert.gcd, cert.cofL, cert.cofR)
            | none => divided (gcd f h)

/-- `intGcdCof` without its route-1 attempt, for a pair whose images are
already known to share a factor. -/
def intGcdCofCommon [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    MvPoly n Int cmp × MvPoly n Int cmp × MvPoly n Int cmp :=
  let divided := fun (g : MvPoly n Int cmp) => (g, intQuotient f g, intQuotient h g)
  if h == 0 || f == 0 || polyIsUnit f || polyIsUnit h then divided (intGcd f h)
  else
    match wordGcdCert? f h with
    | some cert => (cert.gcd, cert.cofL, cert.cofR)
    | none => divided (gcd f h)

/-- The exact quotient by `1` is the dividend. -/
private theorem quotient_one [IsMonomialOrder cmp] (f : MvPoly n Int cmp) :
    quotient f 1 = f := by
  rw [quotient, (divExact?_eq one_ne_zero').mpr (MvPoly.mul_one f).symm]
  rfl

/-- For nonzero `f = g q`, the exact quotient of `f` by `g` is `q`. -/
private theorem quotient_of_eq_mul [IsMonomialOrder cmp] {f g q : MvPoly n Int cmp}
    (hf : f ≠ 0) (hfg : f = g * q) : quotient f g = q := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hf (hfg.trans (MvPoly.zero_mul q))
  rw [quotient, (divExact?_eq hg).mpr (hfg.trans (MvPoly.mul_comm g q))]
  rfl

/-- `intGcdCof` returns the canonical gcd together with the exact quotients of both inputs by it. -/
theorem intGcdCof_eq [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    intGcdCof f h = (gcd f h, quotient f (gcd f h), quotient h (gcd f h)) := by
  unfold intGcdCof
  dsimp only
  split
  · rw [intGcd_eq, intQuotient_eq, intQuotient_eq]
  · rename_i hdeg
    have hf : f ≠ 0 := by
      intro hf; subst hf; simp at hdeg
    have hh : h ≠ 0 := by
      intro hh; subst hh; simp at hdeg
    split
    · rw [intQuotient_eq, intQuotient_eq]
    · split
      · rename_i cert hcert
        rcases tryCoprimeCert?_gcd hcert with ⟨hcheck, hone⟩
        rw [gcd_eq_of_checkGcd hcheck, hone, quotient_one, quotient_one]
      · split
        · rename_i cert hcert
          have hcheck := wordGcdCert?_checks hcert
          rcases checkGcd_sound hcheck with ⟨hfg, hhg, _, _⟩
          rw [gcd_eq_of_checkGcd hcheck, quotient_of_eq_mul hf hfg,
            quotient_of_eq_mul hh hhg]
        · rw [intQuotient_eq, intQuotient_eq]

/-- `intGcdCofCommon` returns the canonical gcd together with the exact quotients of both
inputs by it. -/
theorem intGcdCofCommon_eq [IsMonomialOrder cmp] (f h : MvPoly n Int cmp) :
    intGcdCofCommon f h = (gcd f h, quotient f (gcd f h), quotient h (gcd f h)) := by
  unfold intGcdCofCommon
  dsimp only
  split
  · rw [intGcd_eq, intQuotient_eq, intQuotient_eq]
  · rename_i hdeg
    have hf : f ≠ 0 := by
      intro hf; subst hf; simp at hdeg
    have hh : h ≠ 0 := by
      intro hh; subst hh; simp at hdeg
    split
    · rename_i cert hcert
      have hcheck := wordGcdCert?_checks hcert
      rcases checkGcd_sound hcheck with ⟨hfg, hhg, _, _⟩
      rw [gcd_eq_of_checkGcd hcheck, quotient_of_eq_mul hf hfg,
        quotient_of_eq_mul hh hhg]
    · rw [intQuotient_eq, intQuotient_eq]

/-- `intGcdCof f h` for a primitive `f`, answered by `imageCoprime` when the
images decide that `f` and `h` are coprime, and without route 1 when they
share a factor. -/
def sqfGcdCof {m : Nat} {cmp : Mono (m + 1) → Mono (m + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (m + 1)) (f h : MvPoly (m + 1) Int cmp) :
    MvPoly (m + 1) Int cmp × MvPoly (m + 1) Int cmp × MvPoly (m + 1) Int cmp :=
  match imageCoprime i f h with
  | some true => (1, f, h)
  | some false => intGcdCofCommon f h
  | none => intGcdCof f h

/-- When the content of `f` in variable `i` is `1`, `sqfGcdCof` returns the canonical gcd
together with the exact quotients of both inputs by it. -/
theorem sqfGcdCof_eq {m : Nat} {cmp : Mono (m + 1) → Mono (m + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (m + 1)) (f h : MvPoly (m + 1) Int cmp)
    (hcontent : contentIn i Mono.lex f = 1) :
    sqfGcdCof i f h = (gcd f h, quotient f (gcd f h), quotient h (gcd f h)) := by
  unfold sqfGcdCof
  split
  · rename_i hc
    rw [gcd_eq_one_of_imageCoprime hc hcontent, quotient_one, quotient_one]
  · exact intGcdCofCommon_eq f h
  · exact intGcdCof_eq f h

/-- Fold `intGcd` over `qs` from `acc`. An empty list returns `acc` unchanged; while a
coefficient remains to be folded, a unit running gcd short-circuits the fold to `1`. -/
def gcdFold [IsMonomialOrder cmp] (acc : MvPoly n Int cmp) :
    List (MvPoly n Int cmp) → MvPoly n Int cmp
  | [] => acc
  | q :: qs => if polyIsUnit acc then 1 else gcdFold (intGcd acc q) qs

/-- The size key of `sparseFirst`: term count times total degree plus one. -/
def sparseKey [IsMonomialOrder cmp] (q : MvPoly n Int cmp) : Nat :=
  q.termCount * (q.totalDegree + 1)

/-- Nonzero entries of `coeffs`, smallest `sparseKey` first. A small
coefficient makes an early running gcd small, often a unit. -/
def sparseFirst [IsMonomialOrder cmp] (coeffs : List (MvPoly n Int cmp)) :
    List (MvPoly n Int cmp) :=
  ((coeffs.filter (·.termCount != 0)).map fun q => (sparseKey q, q)).mergeSort
    (fun a b => a.1 ≤ b.1) |>.map (·.2)

/-- A polynomial with no terms is zero. -/
private theorem eq_zero_of_termCount [IsMonomialOrder cmp] {q : MvPoly n Int cmp}
    (h : q.termCount = 0) : q = 0 := by
  apply termsList_inj
  have hq : q.termsList = [] := by
    unfold termsList
    unfold termCount at h
    simp [Array.size_eq_zero_iff.mp h]
  rw [hq]
  rfl

/-- `sparseFirst` keeps exactly the nonzero entries of `coeffs`. -/
private theorem mem_sparseFirst [IsMonomialOrder cmp] (coeffs : List (MvPoly n Int cmp))
    (q : MvPoly n Int cmp) :
    q ∈ sparseFirst coeffs ↔ q ∈ coeffs ∧ q.termCount ≠ 0 := by
  simp [sparseFirst, List.mem_mergeSort, List.mem_filter]

/-- Divisibility of integer polynomials is transitive. -/
private theorem dvd_trans' [IsMonomialOrder cmp] {a b c : MvPoly n Int cmp} (hab : a ∣ b) (hbc : b ∣ c) :
    a ∣ c := by
  rcases hab with ⟨x, hx⟩
  rcases hbc with ⟨y, hy⟩
  exact ⟨y * x, by rw [hy, hx, MvPoly.mul_assoc]⟩

/-- `1` divides every integer polynomial. -/
private theorem one_dvd' [IsMonomialOrder cmp] (a : MvPoly n Int cmp) : (1 : MvPoly n Int cmp) ∣ a :=
  ⟨a, (MvPoly.mul_one a).symm⟩

/-- The result of `gcdFold` divides the start and every folded entry. -/
theorem gcdFold_dvd [IsMonomialOrder cmp] (acc : MvPoly n Int cmp)
    (qs : List (MvPoly n Int cmp)) :
    gcdFold acc qs ∣ acc ∧ ∀ q ∈ qs, gcdFold acc qs ∣ q := by
  induction qs generalizing acc with
  | nil => exact ⟨⟨1, (MvPoly.one_mul acc).symm⟩, by simp⟩
  | cons q qs ih =>
      unfold gcdFold
      split
      · exact ⟨one_dvd' acc, fun r _ => one_dvd' r⟩
      · rw [intGcd_eq]
        rcases ih (gcd acc q) with ⟨hacc, hqs⟩
        refine ⟨dvd_trans' hacc (gcd_dvd_left acc q), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact dvd_trans' hacc (gcd_dvd_right acc r)
        · exact hqs r hr

/-- A common divisor of the start and every folded entry divides `gcdFold`. -/
theorem dvd_gcdFold [IsMonomialOrder cmp] (d acc : MvPoly n Int cmp)
    (qs : List (MvPoly n Int cmp)) (hacc : d ∣ acc) (hqs : ∀ q ∈ qs, d ∣ q) :
    d ∣ gcdFold acc qs := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons q qs ih =>
      unfold gcdFold
      split
      · rename_i hunit
        rcases (polyIsUnit_iff acc).mp hunit with ⟨u, hu⟩
        rcases hacc with ⟨x, hx⟩
        refine ⟨u * x, ?_⟩
        rw [← hu, hx]
        grind
      · rw [intGcd_eq]
        apply ih
        · exact dvd_gcd acc q d hacc (hqs q List.mem_cons_self)
        · exact fun r hr => hqs r (List.mem_cons_of_mem q hr)

/-- `gcdFold` from a normalized start is normalized. -/
theorem gcdFold_normalized [IsMonomialOrder cmp] (acc : MvPoly n Int cmp)
    (qs : List (MvPoly n Int cmp)) (hacc : polyNormalize acc = acc) :
    polyNormalize (gcdFold acc qs) = gcdFold acc qs := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons q qs ih =>
      unfold gcdFold
      split
      · exact polyNormalize_unit 1 ((polyIsUnit_iff 1).mpr ⟨1, MvPoly.mul_one 1⟩)
      · exact ih _ (by rw [intGcd_eq]; exact gcd_normalized acc q)

/-- `contentIn` over `Int`: `1` when some coefficient is a unit, otherwise
`intGcd` folded over the nonzero coefficients in `sparseFirst` order, stopping
at a unit. The canonical content does not depend on the order of the fold. -/
def intContentIn {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) Int cmp) : MvPoly n Int cmp' :=
  let view := toUnivariate i cmp' p
  if (List.range view.size).any fun k => polyIsUnit (view.coeff k) then 1
  else gcdFold 0 (sparseFirst view.toArray.toList)

/-- `intContentIn` agrees with `contentIn`: both are normalized and each
divides the other. -/
theorem intContentIn_eq {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) Int cmp) :
    intContentIn i cmp' p = contentIn i cmp' p := by
  unfold intContentIn
  dsimp only
  split
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨k, _, hk⟩
    rcases (polyIsUnit_iff _).mp hk with ⟨u, hu⟩
    rcases contentIn_dvd_coeff i cmp' p k with ⟨a, ha⟩
    have hunit : polyIsUnit (contentIn i cmp' p) = true := by
      apply (polyIsUnit_iff _).mpr
      refine ⟨a * u, ?_⟩
      rw [← hu, ha]
      grind
    rw [← contentIn_normalized i cmp' p, polyNormalize_unit _ hunit]
  · let view := toUnivariate i cmp' p
    have hnorm : polyNormalize (gcdFold 0 (sparseFirst view.toArray.toList)) =
        gcdFold 0 (sparseFirst view.toArray.toList) :=
      gcdFold_normalized 0 _ polyNormalize_zero
    apply (eq_polyNormalize_of_dvd _ _ hnorm ?_ ?_).trans (contentIn_normalized i cmp' p)
    · apply dvd_contentIn
      intro k
      by_cases hk : k < view.toList.length
      · have hcoeff : view.toList[k] = view.coeff k := by
          have hget := DensePoly.toList_getD_eq_coeff view k
          exact (List.getElem_eq_getD (h := hk) 0).trans hget
        by_cases hz : (view.coeff k).termCount = 0
        · rw [eq_zero_of_termCount hz]
          exact ⟨0, (MvPoly.zero_mul _).symm⟩
        · apply (gcdFold_dvd 0 _).2
          rw [mem_sparseFirst]
          exact ⟨hcoeff ▸ List.getElem_mem _, hz⟩
      · have hsize : view.size ≤ k := by
          rw [DensePoly.length_toList] at hk
          omega
        rw [DensePoly.coeff_eq_zero_of_size_le view hsize]
        exact ⟨0, (MvPoly.zero_mul _).symm⟩
    · apply dvd_gcdFold
      · exact ⟨0, (MvPoly.zero_mul _).symm⟩
      · intro q hq
        have hq : q ∈ view.toList := ((mem_sparseFirst _ q).mp hq).1
        rw [DensePoly.toList_eq_coeff_range] at hq
        rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
        exact contentIn_dvd_coeff i cmp' p k

/-- `yunLoop` over `Int` with `intGcdCof`. -/
def intYunLoop [IsMonomialOrder cmp] (i : Fin n) (fuel k : Nat)
    (b d : MvPoly n Int cmp) (acc : List (SqfFactor n Int cmp)) :
    List (SqfFactor n Int cmp) :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
      if polyIsUnit b then acc.reverse
      else
        let step := intGcdCof b d
        let factor := step.1
        let nextB := step.2.1
        let nextC := step.2.2
        let nextD := nextC - derivative i nextB
        let acc := if polyIsUnit factor then acc else ⟨factor, k⟩ :: acc
        intYunLoop i fuel (k + 1) nextB nextD acc

/-- `intYunLoop` agrees with the generic Yun loop `yunLoop`. -/
theorem intYunLoop_eq [IsMonomialOrder cmp] (i : Fin n) (fuel k : Nat)
    (b d : MvPoly n Int cmp) (acc : List (SqfFactor n Int cmp)) :
    intYunLoop i fuel k b d acc = yunLoop i fuel k b d acc := by
  induction fuel generalizing k b d acc with
  | zero => rfl
  | succ fuel ih =>
      simp only [intYunLoop, yunLoop, intGcdCof_eq, ih]

/-- `sqfStep` over `Int` with the substitutions above. -/
def intSqfStep {m : Nat} (lower : SqfOpsAt Int m) : SqfOpsAt Int (m + 1) where
  decomp := fun cmp _ p =>
    let split := sqfPrimitiveSplit p
    let scalar := split.1
    let q := split.2
    if q == 0 || polyIsUnit q then
      ⟨scalar, []⟩
    else
      match q.vars with
      | [] => ⟨scalar, []⟩
      | i :: _ =>
          let coefficientPart := intContentIn i Mono.lex q
          let coefficientDecomp := lower.decomp Mono.lex coefficientPart
          let rawMainPart := intQuotient q (constIn i Mono.lex coefficientPart)
          let mainSplit := sqfPrimitiveSplit rawMainPart
          let mainScalar := mainSplit.1
          let mainPart := mainSplit.2
          let deriv := derivative i mainPart
          let step := sqfGcdCof i mainPart deriv
          let b := step.2.1
          let c := step.2.2
          let d := c - derivative i b
          let mainFactors :=
            intYunLoop i (mainPart.totalDegree + 1) 1 b d []
          let liftedFactors := coefficientDecomp.factors.map fun factor =>
            { factor := constIn (cmp := cmp) i Mono.lex factor.factor
              multiplicity := factor.multiplicity }
          let factors := liftedFactors.foldl
            (fun acc factor => mergeSqfFactor factor acc) mainFactors
          ⟨scalar * coefficientDecomp.content * mainScalar, factors⟩

/-- `intSqfStep` agrees with the generic recursive step `sqfStep`. -/
theorem intSqfStep_eq {m : Nat} (lower : SqfOpsAt Int m) :
    intSqfStep lower = sqfStep lower := by
  unfold intSqfStep sqfStep
  congr
  funext cmp _ p
  simp only [intContentIn_eq, intQuotient_eq, intYunLoop_eq]
  by_cases hq : ((sqfPrimitiveSplit p).2 == 0 || polyIsUnit (sqfPrimitiveSplit p).2) = true
  · simp only [hq, ↓reduceIte]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hq0 : (sqfPrimitiveSplit p).2 ≠ 0 := by
      intro hzero
      simp [hzero] at hq
    cases hvars : (sqfPrimitiveSplit p).2.vars with
    | nil => rfl
    | cons i tail =>
      have hraw := primPartIn_content i Mono.lex hq0
      have hcontent := contentIn_one_of_dvd i hraw
        ⟨_, (sqfPrimitiveSplit_product (primPartIn i Mono.lex (sqfPrimitiveSplit p).2)).symm⟩
      rw [primPartIn] at hcontent
      simp only [sqfGcdCof_eq i _ _ hcontent]

/-- `sqfOps` over `Int`. -/
def intSqfOps : (m : Nat) → SqfOpsAt Int m
  | 0 => sqfBase
  | m + 1 => intSqfStep (intSqfOps m)

/-- `intSqfOps` agrees with the generic arity-indexed decomposition `sqfOps`. -/
theorem intSqfOps_eq (m : Nat) : intSqfOps m = sqfOps m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [intSqfOps, sqfOps, ih, intSqfStep_eq]

/-- `sqfDecomp` over `Int`, computed through `intSqfOps`. -/
def intSqfDecomp [IsMonomialOrder cmp] (p : MvPoly n Int cmp) : SqfDecomp n Int cmp :=
  (intSqfOps n).decomp cmp p

/-- `intSqfDecomp` computes the same squarefree decomposition as `sqfDecomp`, which lets integer
callers use the faster implementation. -/
theorem intSqfDecomp_eq [IsMonomialOrder cmp] (p : MvPoly n Int cmp) :
    intSqfDecomp p = sqfDecomp p := by
  rw [intSqfDecomp, intSqfOps_eq]
  rfl


/-! The ticked twins below repeat the integer squarefree decomposition with a
monadic `tick` that reaches every loop of the gcd producers; each docstring
names its pure twin. Their output is not proved equal to the pure one:
callers replay what they build from it (MvFactor's `checkDecomp`). -/

/-- Ticked twin of `gcdCert` over `Int`, through `gcdCertWithM` and
`intConcreteProposalM`. The certificate has passed `checkGcd`. -/
def intGcdCertM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) : m (GcdCert n Int cmp) :=
  return (← gcdCertWithM tick (fun cfg a b => intConcreteProposalM tick cmp cfg a b)
    GcdConfig.default f h).cert

/-- Ticked twin of `wordHeuristicLoop`, running `tick` before each candidate. Each
candidate is still certified by `wordCandidate?`. -/
def wordHeuristicLoopM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) : Nat → Nat → m (Option (GcdCert n Int cmp))
  | 0, _ => pure none
  | tries + 1, base => do
      tick
      if intHeuristicCost f h base > GcdConfig.default.heuristicBitBudget then pure none
      else
        let guess := kroneckerGuess f h base
        match wordCandidate? f h guess.1 guess.2.1 guess.2.2 with
        | some cert => pure (some cert)
        | none => wordHeuristicLoopM tick f h tries (2 * base + 1)

/-- Ticked twin of `wordGcdCert?`. -/
def wordGcdCertM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) : m (Option (GcdCert n Int cmp)) :=
  wordHeuristicLoopM tick f h 4
    (max 3 (2 * max (heuristicCoeffNorm f) (heuristicCoeffNorm h) + 1))

/-- Ticked twin of `intGcd`. -/
def intGcdM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) : m (MvPoly n Int cmp) := do
  if h == 0 then pure (polyNormalize f)
  else if f == 0 then pure (polyNormalize h)
  else if polyIsUnit f || polyIsUnit h then pure 1
  else
    match coprimePrime with
    | none => return (← intGcdCertM tick f h).gcd
    | some P =>
        match (tryCoprimeCert? P (intCoeffHom P) false (Rand.ofSeed 0) f h).1 with
        | some _ => pure 1
        | none =>
            match ← wordGcdCertM tick f h with
            | some cert => pure cert.gcd
            | none => return (← intGcdCertM tick f h).gcd

/-- Ticked twin of `intGcdCof`. -/
def intGcdCofM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) :
    m (MvPoly n Int cmp × MvPoly n Int cmp × MvPoly n Int cmp) := do
  let divided := fun (g : MvPoly n Int cmp) => (g, intQuotient f g, intQuotient h g)
  if h == 0 || f == 0 || polyIsUnit f || polyIsUnit h then
    return divided (← intGcdM tick f h)
  else
    match coprimePrime with
    | none => return divided (← intGcdCertM tick f h).gcd
    | some P =>
        match (tryCoprimeCert? P (intCoeffHom P) false (Rand.ofSeed 0) f h).1 with
        | some _ => pure (1, f, h)
        | none =>
            match ← wordGcdCertM tick f h with
            | some cert => pure (cert.gcd, cert.cofL, cert.cofR)
            | none => return divided (← intGcdCertM tick f h).gcd

/-- Ticked twin of `intGcdCofCommon`. -/
def intGcdCofCommonM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) :
    m (MvPoly n Int cmp × MvPoly n Int cmp × MvPoly n Int cmp) := do
  let divided := fun (g : MvPoly n Int cmp) => (g, intQuotient f g, intQuotient h g)
  if h == 0 || f == 0 || polyIsUnit f || polyIsUnit h then
    return divided (← intGcdM tick f h)
  else
    match ← wordGcdCertM tick f h with
    | some cert => pure (cert.gcd, cert.cofL, cert.cofR)
    | none => return divided (← intGcdCertM tick f h).gcd

/-- Ticked twin of `sqfGcdCof`. -/
def sqfGcdCofM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {k : Nat} {cmp : Mono (k + 1) → Mono (k + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (k + 1)) (f h : MvPoly (k + 1) Int cmp) :
    m (MvPoly (k + 1) Int cmp × MvPoly (k + 1) Int cmp × MvPoly (k + 1) Int cmp) :=
  match imageCoprime i f h with
  | some true => pure (1, f, h)
  | some false => intGcdCofCommonM tick f h
  | none => intGcdCofM tick f h

/-- Ticked twin of `gcdFold`, through `intGcdM`. Not specialized: callers that
specialize the ticked squarefree decomposition to a concrete monad would each
clone the content fold and the ticked gcd calls inside it. -/
@[nospecialize] def gcdFoldM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (acc : MvPoly n Int cmp) : List (MvPoly n Int cmp) → m (MvPoly n Int cmp)
  | [] => pure acc
  | q :: qs => do
      if polyIsUnit acc then pure 1
      else
        tick
        gcdFoldM tick (← intGcdM tick acc q) qs

/-- Ticked twin of `intContentIn`. -/
def intContentInM {m : Type → Type v} [Monad m] (tick : m PUnit)
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) Int cmp) : m (MvPoly n Int cmp') :=
  let view := toUnivariate i cmp' p
  if (List.range view.size).any fun k => polyIsUnit (view.coeff k) then pure 1
  else gcdFoldM tick 0 (sparseFirst view.toArray.toList)

/-- Ticked twin of `intYunLoop`: `tick` runs before each Yun step. -/
def intYunLoopM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (i : Fin n) (fuel k : Nat)
    (b d : MvPoly n Int cmp) (acc : List (SqfFactor n Int cmp)) :
    m (List (SqfFactor n Int cmp)) :=
  match fuel with
  | 0 => pure acc.reverse
  | fuel + 1 =>
      if polyIsUnit b then pure acc.reverse
      else do
        tick
        let step ← intGcdCofM tick b d
        let factor := step.1
        let nextB := step.2.1
        let nextC := step.2.2
        let nextD := nextC - derivative i nextB
        let acc := if polyIsUnit factor then acc else ⟨factor, k⟩ :: acc
        intYunLoopM tick i fuel (k + 1) nextB nextD acc

/-- Ticked twin of `SqfOpsAt`. -/
structure SqfOpsAtM (m : Type → Type v) (n : Nat) where
  /-- Computes the squarefree decomposition of a polynomial at this arity under any monomial
  order. -/
  decomp : (cmp : Mono n → Mono n → Ordering) →
    [IsMonomialOrder cmp] → MvPoly n Int cmp → m (SqfDecomp n Int cmp)

/-- Ticked twin of `intSqfStep`. -/
def intSqfStepM {m : Type → Type v} [Monad m] (tick : m PUnit) {k : Nat}
    (lower : SqfOpsAtM m k) : SqfOpsAtM m (k + 1) where
  decomp := fun cmp _ p =>
    let split := sqfPrimitiveSplit p
    let scalar := split.1
    let q := split.2
    if q == 0 || polyIsUnit q then
      pure ⟨scalar, []⟩
    else
      match q.vars with
      | [] => pure ⟨scalar, []⟩
      | i :: _ => do
          let coefficientPart ← intContentInM tick i Mono.lex q
          let coefficientDecomp ← lower.decomp Mono.lex coefficientPart
          let rawMainPart := intQuotient q (constIn i Mono.lex coefficientPart)
          let mainSplit := sqfPrimitiveSplit rawMainPart
          let mainScalar := mainSplit.1
          let mainPart := mainSplit.2
          let deriv := derivative i mainPart
          let step ← sqfGcdCofM tick i mainPart deriv
          let b := step.2.1
          let c := step.2.2
          let d := c - derivative i b
          let mainFactors ←
            intYunLoopM tick i (mainPart.totalDegree + 1) 1 b d []
          let liftedFactors := coefficientDecomp.factors.map fun factor =>
            { factor := constIn (cmp := cmp) i Mono.lex factor.factor
              multiplicity := factor.multiplicity }
          let factors := liftedFactors.foldl
            (fun acc factor => mergeSqfFactor factor acc) mainFactors
          pure ⟨scalar * coefficientDecomp.content * mainScalar, factors⟩

/-- Ticked twin of `intSqfOps`. -/
def intSqfOpsM {m : Type → Type v} [Monad m] (tick : m PUnit) : (k : Nat) → SqfOpsAtM m k
  | 0 => { decomp := fun _ _ p => pure (sqfBase.decomp _ p) }
  | k + 1 => intSqfStepM tick (intSqfOpsM tick k)

/-- Ticked twin of `intSqfDecomp`. Internal proposal: nothing here proves the
result squarefree or its parts pairwise coprime. Its caller, `MvFactor.factorStepM`,
reaches users through `checkDecomp`, which replays only the product and the canonical form;
that suffices there because the factorization is checked again as a product. A caller that needs the `sqfDecomp_*` guarantees without such a
replay must use the proved `intSqfDecomp`. -/
def intSqfDecompM {m : Type → Type v} [Monad m] (tick : m PUnit) [IsMonomialOrder cmp]
    (p : MvPoly n Int cmp) : m (SqfDecomp n Int cmp) :=
  (intSqfOpsM tick n).decomp cmp p

end Hex.MvPoly
