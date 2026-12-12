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
first. `intQuotient`, `intContentIn` and `intYunLoop` skip exact divisions
and content folds whose value is already determined. `intSqfDecomp` is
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
  unfold tryCoprimeCert? at hc
  dsimp only at hc
  split at hc
  · contradiction
  · rename_i coprime _
    by_cases hcheck : checkGcd f h (GcdCert.mk 1 f h coprime) = true
    · simp only [hcheck, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      exact ⟨hcheck, rfl⟩
    · simp only [hcheck, Bool.false_eq_true, ↓reduceIte] at hc
      contradiction

/-- The word-sized prime of the integer coprimality test. -/
def coprimePrime : Option ZMod64.Prime :=
  (ZMod64.primesBelow (2 ^ 31 - 1) 1)[0]?

/-- `gcd` over `Int`. Zero and unit arguments are answered directly. Otherwise
one route-1 image certificate at `coprimePrime` is tried first; if it replays
the gcd is `1`, and if not the dispatcher runs as before. -/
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
        | none => gcd f h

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
          · rfl

/-- `quotient` over `Int`, skipping the division loop when the divisor is `1`,
equal to the dividend, or the dividend is zero. -/
def intQuotient [IsMonomialOrder cmp] (f g : MvPoly n Int cmp) : MvPoly n Int cmp :=
  if g == 1 then f
  else if f == 0 then 0
  else if f == g then 1
  else quotient f g

private theorem one_ne_zero' [IsMonomialOrder cmp] : (1 : MvPoly n Int cmp) ≠ 0 := by
  intro h
  have := congrArg (coeff Mono.zero) h
  simp at this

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

/-- `contentIn` over `Int`: a unit coefficient makes the content `1`. -/
def intContentIn {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) Int cmp) : MvPoly n Int cmp' :=
  let view := toUnivariate i cmp' p
  if (List.range view.size).any fun k => polyIsUnit (view.coeff k) then 1
  else contentIn i cmp' p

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
  · rfl

/-- `yunLoop` over `Int` with `intGcd` and `intQuotient`. -/
def intYunLoop [IsMonomialOrder cmp] (i : Fin n) (fuel k : Nat)
    (b d : MvPoly n Int cmp) (acc : List (SqfFactor n Int cmp)) :
    List (SqfFactor n Int cmp) :=
  match fuel with
  | 0 => acc.reverse
  | fuel + 1 =>
      if polyIsUnit b then acc.reverse
      else
        let factor := intGcd b d
        let nextB := intQuotient b factor
        let nextC := intQuotient d factor
        let nextD := nextC - derivative i nextB
        let acc := if polyIsUnit factor then acc else ⟨factor, k⟩ :: acc
        intYunLoop i fuel (k + 1) nextB nextD acc

theorem intYunLoop_eq [IsMonomialOrder cmp] (i : Fin n) (fuel k : Nat)
    (b d : MvPoly n Int cmp) (acc : List (SqfFactor n Int cmp)) :
    intYunLoop i fuel k b d acc = yunLoop i fuel k b d acc := by
  induction fuel generalizing k b d acc with
  | zero => rfl
  | succ fuel ih =>
      simp only [intYunLoop, yunLoop, intGcd_eq, intQuotient_eq, ih]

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
          let repeated := intGcd mainPart deriv
          let b := intQuotient mainPart repeated
          let c := intQuotient deriv repeated
          let d := c - derivative i b
          let mainFactors :=
            intYunLoop i (mainPart.totalDegree + 1) 1 b d []
          let liftedFactors := coefficientDecomp.factors.map fun factor =>
            { factor := constIn (cmp := cmp) i Mono.lex factor.factor
              multiplicity := factor.multiplicity }
          let factors := liftedFactors.foldl
            (fun acc factor => mergeSqfFactor factor acc) mainFactors
          ⟨scalar * coefficientDecomp.content * mainScalar, factors⟩

theorem intSqfStep_eq {m : Nat} (lower : SqfOpsAt Int m) :
    intSqfStep lower = sqfStep lower := by
  unfold intSqfStep sqfStep
  congr
  funext cmp _ p
  simp only [intContentIn_eq, intQuotient_eq, intGcd_eq, intYunLoop_eq]
  rfl

/-- `sqfOps` over `Int`. -/
def intSqfOps : (m : Nat) → SqfOpsAt Int m
  | 0 => sqfBase
  | m + 1 => intSqfStep (intSqfOps m)

theorem intSqfOps_eq (m : Nat) : intSqfOps m = sqfOps m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [intSqfOps, sqfOps, ih, intSqfStep_eq]

/-- `sqfDecomp` over `Int`, computed through `intSqfOps`. -/
def intSqfDecomp [IsMonomialOrder cmp] (p : MvPoly n Int cmp) : SqfDecomp n Int cmp :=
  (intSqfOps n).decomp cmp p

theorem intSqfDecomp_eq [IsMonomialOrder cmp] (p : MvPoly n Int cmp) :
    intSqfDecomp p = sqfDecomp p := by
  rw [intSqfDecomp, intSqfOps_eq]
  rfl

end Hex.MvPoly
