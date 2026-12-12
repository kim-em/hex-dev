/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.Correspondence
public import HexBerlekampZassenhausTheory.FactorSoundness

@[expose] public section

/-!
Discharge of the univariate obligations from producer provenance.

Every obligation a *produced* certificate carries is a factor returned by
`ZPoly.factorize` (up to sign), so hex-berlekamp-zassenhaus-theory's
irreducibility theorem applies.  Consequently a successful `completeWith`
run is a complete factorization with nothing left to supply.
-/

namespace HexMvFactorTheory

open Hex
open Hex.MvFactor
open MvPolynomial



noncomputable section

/-- Every factor returned by the univariate factorizer is `Irred`. -/
theorem factorize_irred (F : ZPoly) :
    ∀ x ∈ (ZPoly.factorize F).factors.toList, MvHensel.Irred x.1 := by
  intro x hx
  rw [HexMvHenselTheory.irred_iff_zpoly, HexPolyZTheory.equiv_apply]
  exact HexBerlekampZassenhausTheory.factorize_polynomialIrreducible_of_nonUnit F x
    (Array.mem_toList_iff.mp hx)

/-- `Irred` is invariant under negation of a dense integer polynomial. -/
theorem irred_neg {F : ZPoly} (h : MvHensel.Irred F) : MvHensel.Irred (-F) := by
  rw [HexMvHenselTheory.irred_iff_zpoly, HexPolyZTheory.equiv_apply,
    HexPolyZTheory.toPolynomial_neg]
  rw [HexMvHenselTheory.irred_iff_zpoly, HexPolyZTheory.equiv_apply] at h
  exact ((Associated.refl _).neg_left).irreducible_iff.mpr h

/-- A certificate replays against its subject and leaves only `Irred`
obligations. -/
def Good {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (g : MvPoly n Int cmp) (c : IrredCert n cmp) : Prop :=
  checkIrred g c = true ∧ ∀ F ∈ obligations g c, MvHensel.Irred F

/-- A certificate-producing operation is sound when every certificate it
returns is `Good`. -/
def Sound {n : Nat} (ops : IrredOpsAt n) : Prop :=
  ∀ (cmp : Mono n → Mono n → Ordering) [IsMonomialOrder cmp] (cfg : Config)
    (g : MvPoly n Int cmp) (r : Rand) (c : IrredCert n cmp) (r' : Rand),
    ops.run cmp cfg g r = .ok (c, r') → Good g c

section Step

variable {m : Nat} {cmp : Mono (m + 1) → Mono (m + 1) → Ordering}
  [IsMonomialOrder cmp]

theorem degreeOneCert?_good (g : MvPoly (m + 1) Int cmp) :
    ∀ {is : List (Fin (m + 1))} {c : IrredCert (m + 1) cmp},
      degreeOneCert? g is = some c → Good g c
  | [], _, h => by simp [degreeOneCert?] at h
  | i :: is, c, h => by
      unfold degreeOneCert? at h
      split at h
      · try dsimp only at h
        split at h
        · rename_i hcheck
          cases h
          exact ⟨hcheck, by simp [obligations]⟩
        · exact degreeOneCert?_good g h
      · exact degreeOneCert?_good g h

theorem imageCertAt?_good (i : Fin (m + 1)) (g : MvPoly (m + 1) Int cmp)
    (point : Fin m → Int) {c : IrredCert (m + 1) cmp}
    (h : imageCertAt? i g point = some c) : Good g c := by
  unfold imageCertAt? at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i factor hlist
      split at h
      · rename_i hsign
        split at h
        · rename_i hcheck
          cases h
          refine ⟨hcheck, ?_⟩
          intro F hF
          simp only [obligations, List.mem_singleton] at hF
          subst hF
          have hirr := factorize_irred (MvHensel.imageAt i Mono.lex point g) (factor, 1)
            (by rw [hlist]; simp)
          simp only [Bool.or_eq_true, beq_iff_eq] at hsign
          rcases hsign with hs | hs
          · rw [← hs]; exact hirr
          · rw [← hs]; exact irred_neg hirr
        · cases h
      · cases h
    · cases h

theorem imagePoints_good (cfg : Config) (i : Fin (m + 1))
    (g : MvPoly (m + 1) Int cmp) :
    ∀ {a s : Nat} {pts : List (Fin m → Int)} {c : IrredCert (m + 1) cmp},
      imagePoints cfg i g a s pts = some c → Good g c
  | _, _, [], _, h => by simp [imagePoints] at h
  | a, s, p :: pts, c, h => by
      unfold imagePoints at h
      split at h
      · cases h
      · simp only at h
        split at h
        · rename_i c' hc
          cases h
          exact imageCertAt?_good i g p hc
        · exact imagePoints_good cfg i g h

theorem imageCert?_good (cfg : Config) (g : MvPoly (m + 1) Int cmp) (r : Rand)
    {c : IrredCert (m + 1) cmp} (h : (imageCert? cfg g r).1 = some c) : Good g c := by
  unfold imageCert? at h
  split at h
  · cases h
  · exact imagePoints_good cfg _ g h

theorem embedCert?_good {lower : IrredOpsAt m} (hlower : Sound lower)
    (cfg : Config) (g : MvPoly (m + 1) Int cmp) :
    ∀ {is : List (Fin (m + 1))} {r r' : Rand} {c : IrredCert (m + 1) cmp},
      embedCert? lower cfg g is r = .ok (c, r') → Good g c
  | [], _, _, _, h => by simp [embedCert?] at h
  | i :: is, r, r', c, h => by
      unfold embedCert? at h
      split at h
      · try dsimp only at h
        split at h
        · rename_i c' r'' hrun
          split at h
          · rename_i hcheck
            cases h
            exact ⟨hcheck, (hlower Mono.lex cfg _ _ _ _ hrun).2⟩
          · exact embedCert?_good hlower cfg g h
        · split at h
          · cases h
          · exact embedCert?_good hlower cfg g h
      · exact embedCert?_good hlower cfg g h

end Step

theorem kronCert?_good {k : Nat} {cmp : Mono k → Mono k → Ordering}
    [IsMonomialOrder cmp] (cfg : Config) (g : MvPoly k Int cmp)
    {c : IrredCert k cmp} (h : kronCert? cfg g = some c) : Good g c := by
  unfold kronCert? at h
  split at h
  · cases h
  · unfold kronProduce? at h
    try dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · try dsimp only at h
        split at h
        · cases h
        · rename_i scalar uni hverdict
          split at h
          · rename_i hcheck
            cases h
            refine ⟨?_, ?_⟩
            · have hk : checkIrred g (IrredCert.kronecker scalar uni) =
                  checkKronecker g scalar uni := by cases k <;> rfl
              rw [hk]
              exact hcheck
            unfold kronDecideWith at hverdict
            try dsimp only at hverdict
            split at hverdict
            · cases hverdict
            · cases hverdict
              intro F hF
              have hob : obligations g
                  (IrredCert.kronecker (ZPoly.factorize (kronWith (radixWeights
                    fun i => (kronDegrees g)[i]) g)).scalar
                    (ZPoly.factorize (kronWith (radixWeights
                      fun i => (kronDegrees g)[i]) g)).factors.toList) =
                  (ZPoly.factorize (kronWith (radixWeights
                    fun i => (kronDegrees g)[i]) g)).factors.toList.map Prod.fst := by
                cases k <;> rfl
              rw [hob, List.mem_map] at hF
              obtain ⟨x, hx, rfl⟩ := hF
              exact factorize_irred _ x hx
          · cases h
        · cases h

theorem irredStep_sound {m : Nat} {lower : IrredOpsAt m} (hlower : Sound lower) :
    Sound (irredStep lower) := by
  intro cmp _ cfg g r c r' h
  simp only [irredStep] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i c' hdeg
        cases h
        exact degreeOneCert?_good g hdeg
      · split at h
        · rename_i c' himage
          cases h
          exact imageCert?_good cfg g r himage
        · split at h
          · rename_i answer hembed
            cases h
            exact embedCert?_good hlower cfg g hembed
          · split at h
            · cases h
            · split at h
              · rename_i c' hkron
                cases h
                exact kronCert?_good cfg g hkron
              · cases h

theorem irredOps_sound : ∀ n, Sound (irredOps n)
  | 0 => by
      intro cmp _ cfg g r c r' h
      simp only [irredOps, irredBase] at h
      split at h <;> cases h
  | n + 1 => irredStep_sound (irredOps_sound n)

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)

/-- Every obligation a produced certificate leaves is discharged by the
univariate factorizer's own irreducibility theorem. -/
theorem obligations_irred {cfg : Config} {g : MvPoly n Int cmp}
    {c : IrredCert n cmp} {r : Rand} (h : irredCert? cfg g = .ok (c, r)) :
    ∀ F ∈ obligations g c, MvHensel.Irred F := by
  unfold irredCert? at h
  split at h
  · rename_i answer hrun
    cases h
    exact (irredOps_sound n cmp cfg g cfg.rand c r hrun).2
  · cases h

/-- A produced certificate proves Mathlib irreducibility outright. -/
theorem irredCert?_irreducible {cfg : Config} {g : MvPoly n Int cmp}
    {c : IrredCert n cmp} {r : Rand} (h : irredCert? cfg g = .ok (c, r)) :
    Irreducible (e g) := by
  have hcheck : checkIrred g c = true := by
    unfold irredCert? at h
    split at h
    · rename_i answer hrun
      cases h
      exact (irredOps_sound n cmp cfg g cfg.rand c r hrun).1
    · cases h
  exact checkIrred_irreducible hcheck fun F hF =>
    (HexMvHenselTheory.irred_iff_zpoly F).mp (obligations_irred h F hF)

theorem certifyFactors_obligations {ops : IrredOpsAt n} (hops : Sound ops)
    (cfg : Config) :
    ∀ {fs : List (Factor n cmp)} {r r' : Rand} {cs : List (IrredCert n cmp)},
      certifyFactors ops cfg fs r = .ok (cs, r') →
      ∀ x ∈ fs.zip cs, ∀ F ∈ obligations x.1.factor x.2, MvHensel.Irred F
  | [], _, _, _, h => by
      simp only [certifyFactors, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp
  | f :: fs, r, r', cs, h => by
      unfold certifyFactors at h
      split at h
      · cases h
      · rename_i c r1 hrun
        split at h
        · cases h
        · rename_i cs' r2 hrest
          cases h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact (hops cmp cfg f.factor r c r1 hrun).2
          · exact certifyFactors_obligations hops cfg hrest x hx

/-- The obligations of a successful complete run are all discharged. -/
theorem completeWith_obligations {cfg : Config} {f : MvPoly n Int cmp}
    {K : CheckedComplete f} {r : Rand} (h : completeWith cfg f = .ok (K, r)) :
    ∀ x ∈ K.raw.decomp.factors.zip K.raw.certs,
      ∀ F ∈ obligations x.1.factor x.2, MvHensel.Irred F := by
  unfold completeWith at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i decomp r0 _ _ certs r1 hcert
        try dsimp only at h
        split at h
        · cases h
          exact certifyFactors_obligations (irredOps_sound n) cfg hcert
        · cases h

/-- A successful complete run is a factorization into irreducibles, with
nothing left for the caller to supply. -/
theorem isFactorizationOf_of_complete {cfg : Config} {f : MvPoly n Int cmp}
    {K : CheckedComplete f} {r : Rand} (h : completeWith cfg f = .ok (K, r)) :
    IsFactorizationOf f K.raw.decomp :=
  checkComplete_sound K.valid (completeWith_obligations h)

/-- The form a caller normally wants: provenance discharges the obligations,
so a successful `completeWith` run is a Mathlib factorization of `e f` into
nonconstant irreducibles up to the integer content. -/
theorem factorization_spec_of_complete {cfg : Config} {f : MvPoly n Int cmp}
    {K : CheckedComplete f} {r : Rand} (h : completeWith cfg f = .ok (K, r)) :
    IsFactorization (e f) K.raw.decomp.content (factorList K.raw.decomp) :=
  isFactorization_of (isFactorizationOf_of_complete h)

/-! # The total irreducibility decision -/

/-- The Kronecker verdict's irreducible branch leaves only factorizer
obligations. -/
theorem kronDecide_obligations {g : MvPoly n Int cmp} {c : IrredCert n cmp}
    (h : kronDecide g = .irreducible c) :
    ∀ F ∈ obligations g c, MvHensel.Irred F := by
  unfold kronDecide kronDecideWith at h
  try dsimp only at h
  split at h
  · cases h
  · cases h
    intro F hF
    have hob : obligations g
        (IrredCert.kronecker (ZPoly.factorize (kronWith (radixWeights
          fun i => (kronDegrees g)[i]) g)).scalar
          (ZPoly.factorize (kronWith (radixWeights
            fun i => (kronDegrees g)[i]) g)).factors.toList) =
        (ZPoly.factorize (kronWith (radixWeights
          fun i => (kronDegrees g)[i]) g)).factors.toList.map Prod.fst := by
      cases n <;> rfl
    rw [hob, List.mem_map] at hF
    obtain ⟨x, hx, rfl⟩ := hF
    exact factorize_irred _ x hx

/-- Total Boolean irreducibility decision.  Zero is reducible, constants are
irreducible exactly at integer primes, a nonconstant polynomial with
nonunit content splits off that content, and a primitive nonconstant
polynomial is decided by a produced certificate or, failing that, by the
exhaustive Kronecker sweep. -/
def isIrreducible (g : MvPoly n Int cmp) : Bool :=
  if g == 0 then false
  else if g.vars.isEmpty then decide (Nat.Prime (MvPoly.coeff Mono.zero g).natAbs)
  else if MvPoly.content g ≠ 1 then false
  else
    match irredCert? Config.default g with
    | .ok _ => true
    | .error _ =>
        match kronDecide g with
        | .irreducible _ => true
        | .reducible _ => false

theorem content_nonneg (g : MvPoly n Int cmp) : 0 ≤ MvPoly.content g := by
  have h := MvPoly.normalize_scalarContent g
  change MvPoly.scalarContent g * (if MvPoly.scalarContent g < 0 then -1 else 1) =
    MvPoly.scalarContent g at h
  change 0 ≤ MvPoly.scalarContent g
  split at h <;> omega

theorem isUnit_C_iff (c : ℤ) :
    IsUnit (C c : MvPolynomial (Fin n) ℤ) ↔ IsUnit c := by
  constructor
  · intro h
    obtain ⟨u, hu, hc⟩ := (isUnit_iff _).mp h
    rw [C_inj] at hc
    rw [hc, Int.isUnit_iff]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> simp [h]
  · exact fun h => h.map C

theorem irreducible_C_iff (c : ℤ) :
    Irreducible (C c : MvPolynomial (Fin n) ℤ) ↔ Nat.Prime c.natAbs := by
  rw [UniqueFactorizationMonoid.irreducible_iff_prime, MvPolynomial.prime_C_iff,
    Int.prime_iff_natAbs_prime]

theorem isIrreducible_iff (g : MvPoly n Int cmp) :
    isIrreducible g = true ↔ Irreducible (e g) := by
  unfold isIrreducible
  by_cases h0 : g = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, Bool.false_eq_true, false_iff, map_zero]
    exact not_irreducible_zero
  rw [ite_eq_right (by simpa using h0)]
  by_cases hc : g.vars.isEmpty = true
  · rw [ite_eq_left hc, decide_eq_true_iff]
    have hconst : MvPoly.IsConst g := List.isEmpty_iff.mp hc
    have htd := (isConst_iff g).mp hconst
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, irreducible_C_iff, HexMvPolyTheory.equiv_apply, ← HexMvPolyTheory.monoEquiv_zero,
      HexMvPolyTheory.coeff_toMvPolynomial]
  rw [ite_eq_right hc]
  have hnc : ¬ MvPoly.IsConst g := fun h => hc (List.isEmpty_iff.mpr h)
  have hsplit := MvPoly.content_mul_primPart g
  by_cases hcont : MvPoly.content g = 1
  · rw [ite_eq_right (not_not.mpr hcont)]
    split
    · rename_i c r hcert
      simp only [true_iff]
      exact irredCert?_irreducible hcert
    · split
      · rename_i c hk
        simp only [true_iff]
        rw [← HexMvHenselTheory.irred_iff]
        exact kronDecide_irreducible hcont hnc hk (kronDecide_obligations hk)
      · rename_i S hk
        simp only [Bool.false_eq_true, false_iff]
        exact checkSplit_not_irreducible (kronDecide_reducible hk)
  · rw [ite_eq_left hcont]
    simp only [Bool.false_eq_true, false_iff]
    intro hirr
    have hpos := content_nonneg g
    have hne : MvPoly.content g ≠ 0 := by
      intro hz
      apply h0
      rw [← hsplit, hz]
      apply (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective
      rw [map_mul, HexMvPolyTheory.equiv_apply (MvPoly.C 0), HexMvPolyTheory.toMvPolynomial_C,
        C_0, zero_mul, map_zero]
    have heq : e g = C (MvPoly.content g) * e (MvPoly.primPart g) := by
      conv_lhs => rw [← hsplit]
      rw [map_mul, HexMvPolyTheory.equiv_apply (MvPoly.C _), HexMvPolyTheory.toMvPolynomial_C]
    rw [heq] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · rw [isUnit_C_iff, Int.isUnit_iff] at hu
      omega
    · apply hnc
      rw [isConst_iff, heq]
      have hpp : e (MvPoly.primPart g) ≠ 0 := hu.ne_zero
      rw [MvPolynomial.totalDegree_mul_of_isDomain (C_ne_zero.mpr hne) hpp, totalDegree_C,
        zero_add]
      obtain ⟨u, -, hu'⟩ := (isUnit_iff _).mp hu
      rw [hu', totalDegree_C]

/-- Irreducibility in `MvPolynomial (Fin n) ℤ` is decidable, by running the
total decision on the lexicographic executable representation.  This is for
case analysis and elaboration-time use, not for kernel `decide`: the search
is kept out of the kernel closure on purpose. -/
instance instDecidableIrreducible {n : Nat} :
    DecidablePred (Irreducible : MvPolynomial (Fin n) ℤ → Prop) := fun P =>
  decidable_of_iff
    (isIrreducible (HexMvPolyTheory.ofMvPolynomial (cmp := Mono.lex) P) = true) (by
      rw [isIrreducible_iff, HexMvPolyTheory.equiv_apply,
        HexMvPolyTheory.toMvPolynomial_ofMvPolynomial])

end

end HexMvFactorTheory
