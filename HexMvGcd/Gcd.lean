/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module


public import HexMvGcd.Gauss
public import HexMvGcd.Brown
public import HexMvGcd.ZPoly
import Batteries.Linter.Misc

@[expose] public section
set_option backward.proofsInPublic true

/-!
Public multivariate gcd, content, and primitive-part API.

A `GcdProducer` instance for the coefficient ring may propose certificates
from fast routes (over the integers: the heuristic gcd, Brown's modular gcd
and Zippel's sparse interpolation); the dispatcher in `HexMvGcd.Fast` accepts
a proposal only after the certificate checker replays it. Otherwise it returns
the certificate of the checked PRS route in `HexMvGcd.Prs`, which passes the
same checker by `prsCert_checks`.
-/

namespace Hex.MvPoly

universe u

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}

/-- A certificate restored by `restoreStructural?` passes `checkGcd` against the original
inputs `f` and `h`. -/
private theorem restore_checks [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R]
    {f h : MvPoly n R cmp} {reduced : StructuralReduction n R cmp}
    {cert restored : GcdCert n R cmp}
    (hr : restoreStructural? f h reduced cert = some restored) :
    checkGcd f h restored = true := by
  unfold restoreStructural? at hr
  dsimp only at hr
  split at hr
  · next hc =>
      cases hr
      exact hc
  · contradiction

/-- Every branch of the dispatcher `gcdCertWith` returns a certificate that passes `checkGcd`
against its inputs: a checked route-0 certificate, a certificate restored through
`restoreStructural?`, or the PRS certificate `prsCert f h`. -/
private theorem gcdCertWith_checksCore [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (cfg : GcdConfig) (f h : MvPoly n R cmp) :
    checkGcd f h (gcdCertWith cfg f h).cert = true := by
  unfold gcdCertWith
  split
  · split
    · assumption
    · exact prsCert_checks f h
  · split
    · exact prsCert_checks f h
    · dsimp only
      split
      · split
        · apply restore_checks
          assumption
        · split
          · apply restore_checks
            assumption
          · exact prsCert_checks f h
      · split
        · apply restore_checks
          assumption
        · exact prsCert_checks f h

/-- Canonical checked gcd certificate. -/
def gcdCert [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : GcdCert n R cmp :=
  (gcdCertWith GcdConfig.default f h).cert

/-- The certificate computed by `gcdCert` passes `checkGcd` for the inputs. -/
theorem gcdCert_checks [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : checkGcd f h (gcdCert f h) = true := by
  exact gcdCertWith_checksCore GcdConfig.default f h

/-- The certificate produced by `gcdCertWith` under any configuration passes `checkGcd`: speculative
routes are always guarded by replay, with the PRS certificate as the fallback. -/
theorem gcdCertWith_checks [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (cfg : GcdConfig) (f h : MvPoly n R cmp) :
    checkGcd f h (gcdCertWith cfg f h).cert = true := by
  exact gcdCertWith_checksCore cfg f h

/-- Certified coefficient content in a named main variable. -/
def contentInCert {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    ContentCert n R cmp' :=
  let coeffs := (toUnivariate i cmp' p).toArray.toList
  contentCertWith (fun f h => gcdCert f h) coeffs

/-- Content in a named main variable. -/
def contentIn {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    MvPoly n R cmp' :=
  (contentInCert i cmp' p).value

/-- Primitive part in a named main variable. -/
def primPartIn {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    MvPoly (n + 1) R cmp :=
  quotient p (constIn i cmp' (contentIn i cmp' p))

/-- The content certificate in variable `i` passes `checkContent` for the coefficients of the
univariate view. -/
theorem contentInCert_checks
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    checkContent (toUnivariate i cmp' p).toArray.toList
      (contentInCert i cmp' p) = true := by
  unfold contentInCert
  apply contentCertWith_checks
  intro f h
  exact gcdCert_checks f h

/-- The content in variable `i` divides every coefficient of the univariate view in that
variable. -/
theorem contentIn_dvd_coeff
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) (k : Nat) :
    contentIn i cmp' p ∣ (toUnivariate i cmp' p).coeff k := by
  let view := toUnivariate i cmp' p
  let cert := contentInCert i cmp' p
  have hs := checkContent_sound (contentInCert_checks i cmp' p)
  change cert.value ∣ view.coeff k
  by_cases hk : k < view.toList.length
  · have hmem : view.toList[k] ∈ view.toList := List.getElem_mem _
    have hd := hs.1 view.toList[k] hmem
    have hcoeff : view.toList[k] = view.coeff k := by
      have hget := DensePoly.toList_getD_eq_coeff view k
      exact (List.getElem_eq_getD (h := hk) 0).trans hget
    exact hcoeff ▸ hd
  · have hsize : view.size ≤ k := by
      rw [DensePoly.length_toList] at hk
      omega
    rw [DensePoly.coeff_eq_zero_of_size_le view hsize]
    refine ⟨0, ?_⟩
    exact (MvPoly.zero_mul cert.value).symm

/-- Universal property of named-variable content. -/
theorem dvd_contentIn
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp)
    (d : MvPoly n R cmp')
    (hd : ∀ k, d ∣ (toUnivariate i cmp' p).coeff k) :
    d ∣ contentIn i cmp' p := by
  let view := toUnivariate i cmp' p
  let cert := contentInCert i cmp' p
  have hs := checkContent_sound (contentInCert_checks i cmp' p)
  change d ∣ cert.value
  apply hs.2 d
  intro q hq
  change q ∈ view.toList at hq
  rw [DensePoly.toList_eq_coeff_range] at hq
  rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
  exact hd k

/-- The content of the zero polynomial in any variable is zero. -/
@[simp] theorem contentIn_zero
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] :
    contentIn (R := R) (cmp := cmp) i cmp' 0 = 0 := by
  have hd : ∀ k, (0 : MvPoly n R cmp') ∣
      (toUnivariate i cmp' (0 : MvPoly (n + 1) R cmp)).coeff k := by
    intro k
    have hcoeff :
        (toUnivariate i cmp' (0 : MvPoly (n + 1) R cmp)).coeff k = 0 := by
      apply ext
      intro m
      rw [toUnivariate_coeff, coeff_zero, coeff_zero]
    refine ⟨0, ?_⟩
    exact hcoeff.trans (MvPoly.zero_mul 0).symm
  rcases dvd_contentIn i cmp' 0 0 hd with ⟨q, hq⟩
  exact hq.trans (MvPoly.mul_zero q)

/-- Named-variable content is the normalized final gcd of its recursive
coefficient fold. -/
theorem contentIn_normalized
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    polyNormalize (contentIn i cmp' p) = contentIn i cmp' p := by
  unfold contentIn contentInCert
  apply contentCertWith_normalized
  intro f h
  exact gcdCert_checks f h

/-- Named-variable content times primitive part reconstructs the input. -/
theorem contentIn_mul_primPartIn
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p : MvPoly (n + 1) R cmp) :
    constIn i cmp' (contentIn i cmp' p) * primPartIn i cmp' p = p := by
  have hd : constIn i cmp' (contentIn i cmp' p) ∣ p :=
    constIn_dvd i (contentIn i cmp' p) p (contentIn_dvd_coeff i cmp' p)
  by_cases hp : p = 0
  · subst p
    rw [contentIn_zero, constIn_zero, MvPoly.zero_mul]
  · have hc :
        constIn (cmp := cmp) i cmp' (contentIn i cmp' p) ≠
          (0 : MvPoly (n + 1) R cmp) := by
      intro hc
      rcases hd with ⟨q, hq⟩
      rw [hc, MvPoly.mul_zero] at hq
      exact hp hq
    rw [MvPoly.mul_comm]
    exact quotient_mul_of_dvd hc hd

/-- The primitive part of the zero polynomial in any variable is zero. -/
@[simp] theorem primPartIn_zero
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] :
    primPartIn (R := R) (cmp := cmp) i cmp' 0 = 0 := by
  unfold primPartIn quotient
  rw [contentIn_zero, constIn_zero]
  simp [divExact?]

/-- The primitive part in variable `i` of a nonzero polynomial has content `1` in that variable. -/
theorem primPartIn_content
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] {p : MvPoly (n + 1) R cmp} (hp : p ≠ 0) :
    contentIn i cmp' (primPartIn i cmp' p) = 1 := by
  let c := contentIn i cmp' p
  let q := primPartIn i cmp' p
  let d := contentIn i cmp' q
  have hrec : constIn (cmp := cmp) i cmp' c * q = p :=
    contentIn_mul_primPartIn i cmp' p
  have hc : c ≠ 0 := by
    intro hzero
    apply hp
    rw [← hrec, hzero, constIn_zero, MvPoly.zero_mul]
  have hcoeff : ∀ k,
      (toUnivariate i cmp' p).coeff k =
        c * (toUnivariate i cmp' q).coeff k := by
    intro k
    rw [← hrec]
    exact coeff_constIn_mul i c q k
  have hcd : c * d ∣ c := by
    apply dvd_contentIn i cmp' p (c * d)
    intro k
    have hd := contentIn_dvd_coeff i cmp' q k
    change d ∣ (toUnivariate i cmp' q).coeff k at hd
    rcases (GcdDomainLaws.dvd_iff d
      ((toUnivariate i cmp' q).coeff k)).mp hd with ⟨a, ha⟩
    apply (GcdDomainLaws.dvd_iff (c * d)
      ((toUnivariate i cmp' p).coeff k)).mpr
    refine ⟨a, ?_⟩
    rw [hcoeff, ha, MvPoly.mul_assoc]
  rcases (GcdDomainLaws.dvd_iff (c * d) c).mp hcd with ⟨u, hu⟩
  have hunit : d * u = 1 := by
    have hzero : c * (1 - d * u) = 0 := by
      calc
        c * (1 - d * u) = c - (c * d) * u := by grind
        _ = 0 := by rw [← hu]; grind
    rcases GcdDomainLaws.no_zero_div c (1 - d * u) hzero with
      hzero | hrest
    · exact False.elim (hc hzero)
    · grind
  have hisUnit : polyIsUnit d = true :=
    (polyIsUnit_iff d).mpr ⟨u, hunit⟩
  have hnorm : polyNormalize d = d := contentIn_normalized i cmp' q
  calc
    contentIn i cmp' (primPartIn i cmp' p) = d := rfl
    _ = polyNormalize d := hnorm.symm
    _ = 1 := polyNormalize_unit d hisUnit

/-- Gauss's lemma in variable `i`: the content of a product is the product of the contents. -/
theorem contentIn_mul
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p q : MvPoly (n + 1) R cmp) :
    contentIn i cmp' (p * q) = contentIn i cmp' p * contentIn i cmp' q := by
  let pv := toUnivariate i cmp' p
  let qv := toUnivariate i cmp' q
  let pqv := toUnivariate i cmp' (p * q)
  let cp := contentIn i cmp' p
  let cq := contentIn i cmp' q
  let cpq := contentIn i cmp' (p * q)
  let dp := denseContent pv
  let dq := denseContent qv
  let dpq := denseContent pqv
  have hcpdp : cp ∣ dp := by
    apply dvd_denseContent pv cp
    intro k
    exact contentIn_dvd_coeff i cmp' p k
  have hdpcp : dp ∣ cp := by
    apply dvd_contentIn i cmp' p dp
    intro k
    exact denseContent_dvd_coeff pv k
  have hcqdq : cq ∣ dq := by
    apply dvd_denseContent qv cq
    intro k
    exact contentIn_dvd_coeff i cmp' q k
  have hdqcq : dq ∣ cq := by
    apply dvd_contentIn i cmp' q dq
    intro k
    exact denseContent_dvd_coeff qv k
  have hcpqdpq : cpq ∣ dpq := by
    apply dvd_denseContent pqv cpq
    intro k
    exact contentIn_dvd_coeff i cmp' (p * q) k
  have hdpqcpq : dpq ∣ cpq := by
    apply dvd_contentIn i cmp' (p * q) dpq
    intro k
    exact denseContent_dvd_coeff pqv k
  have hview : pqv = pv * qv := toUnivariate_mul i p q
  have hdense := denseContent_mul_assoc pv qv
  rw [← hview] at hdense
  have hforward : cpq ∣ cp * cq :=
    dvdTrans (dvdTrans hcpqdpq hdense.1) (Hex.dvdMul hdpcp hdqcq)
  have hback : cp * cq ∣ cpq :=
    dvdTrans (Hex.dvdMul hcpdp hcqdq) (dvdTrans hdense.2 hdpqcpq)
  have hcanon := eq_polyNormalize_of_dvd cpq (cp * cq)
    (contentIn_normalized i cmp' (p * q)) hforward hback
  rw [polyNormalize_mul, contentIn_normalized, contentIn_normalized] at hcanon
  exact hcanon

/-- The primitive part in variable `i` is multiplicative, a consequence of Gauss's lemma
`contentIn_mul`. -/
theorem primPartIn_mul
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (p q : MvPoly (n + 1) R cmp) :
    primPartIn i cmp' (p * q) = primPartIn i cmp' p * primPartIn i cmp' q := by
  by_cases hp : p = 0
  · subst p
    rw [MvPoly.zero_mul, primPartIn_zero, MvPoly.zero_mul]
  by_cases hq : q = 0
  · subst q
    rw [MvPoly.mul_zero, primPartIn_zero, MvPoly.mul_zero]
  let cp := constIn (cmp := cmp) i cmp' (contentIn i cmp' p)
  let cq := constIn (cmp := cmp) i cmp' (contentIn i cmp' q)
  let pp := primPartIn i cmp' p
  let pq := primPartIn i cmp' q
  have hrecp : cp * pp = p := contentIn_mul_primPartIn i cmp' p
  have hrecq : cq * pq = q := contentIn_mul_primPartIn i cmp' q
  have hcp : cp ≠ 0 := by
    intro hzero
    rw [hzero, MvPoly.zero_mul] at hrecp
    exact hp hrecp.symm
  have hcq : cq ≠ 0 := by
    intro hzero
    rw [hzero, MvPoly.zero_mul] at hrecq
    exact hq hrecq.symm
  have hcpcq : cp * cq ≠ 0 := by
    intro hzero
    rcases GcdDomainLaws.no_zero_div cp cq hzero with hzero | hzero
    · exact hcp hzero
    · exact hcq hzero
  have hleft :
      (cp * cq) * primPartIn i cmp' (p * q) = p * q := by
    calc
      (cp * cq) * primPartIn i cmp' (p * q) =
          constIn i cmp'
              (contentIn i cmp' p * contentIn i cmp' q) *
            primPartIn i cmp' (p * q) := by rw [constIn_mul]
      _ = constIn i cmp' (contentIn i cmp' (p * q)) *
            primPartIn i cmp' (p * q) := by rw [contentIn_mul]
      _ = p * q := contentIn_mul_primPartIn i cmp' (p * q)
  have hright : p * q = (cp * cq) * (pp * pq) := by
    calc
      p * q = (cp * pp) * (cq * pq) := by rw [hrecp, hrecq]
      _ = (cp * cq) * (pp * pq) := by grind
  have heq :
      (cp * cq) * primPartIn i cmp' (p * q) =
        (cp * cq) * (pp * pq) := hleft.trans hright
  have hzero :
      (cp * cq) * (primPartIn i cmp' (p * q) - pp * pq) = 0 := by
    grind
  rcases GcdDomainLaws.no_zero_div (cp * cq)
      (primPartIn i cmp' (p * q) - pp * pq) hzero with hzero | hzero
  · exact False.elim (hcpcq hzero)
  · change primPartIn i cmp' (p * q) = pp * pq
    grind

/-- Canonically normalized gcd. -/
def gcd [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : MvPoly n R cmp :=
  (gcdCert f h).gcd

/-- The exact left and right cofactors accompanying the canonical gcd. -/
def cofactors [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : MvPoly n R cmp × MvPoly n R cmp :=
  let cert := gcdCert f h
  (cert.cofL, cert.cofR)

/-- The normalized gcd computed under an explicit configuration, together with the advanced
pseudorandom state. -/
def gcdWith [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (cfg : GcdConfig) (f h : MvPoly n R cmp) : MvPoly n R cmp × Rand :=
  let run := gcdCertWith cfg f h
  (run.cert.gcd, run.rand)

/-- Decides whether two polynomials are coprime, i.e. whether their gcd is a unit. -/
def isCoprime [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : Bool :=
  polyIsUnit (gcd f h)

/-- Fold `gcd` over `qs` from `acc`. An empty list returns `acc` unchanged; while an entry
remains to be folded, a unit running gcd short-circuits the fold to `1`. The term count
test rejects a large running gcd without listing its terms. -/
def gcdFold [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (acc : MvPoly n R cmp) : List (MvPoly n R cmp) → MvPoly n R cmp
  | [] => acc
  | q :: qs => if acc.termCount == 1 && polyIsUnit acc then 1 else gcdFold (gcd acc q) qs

/-- The size key of `sparseFirst`: term count times total degree plus one. -/
def sparseKey [Zero R] [IsMonomialOrder cmp] (q : MvPoly n R cmp) : Nat :=
  q.termCount * (q.totalDegree + 1)

/-- Nonzero entries of `ps`, smallest `sparseKey` first. A small entry makes an early
running gcd small, often a unit. -/
def sparseFirst [Zero R] [IsMonomialOrder cmp] (ps : List (MvPoly n R cmp)) : List (MvPoly n R cmp) :=
  ((ps.filter (·.termCount != 0)).map fun q => (sparseKey q, q)).mergeSort
    (fun a b => a.1 ≤ b.1) |>.map (·.2)

/-- The normalized gcd of a list of polynomials; the gcd of the empty list is `0`. It is `1`
when some entry is a unit (one term, a unit constant), and otherwise `gcd` folded over the nonzero entries in
`sparseFirst` order, stopping at a unit. The result equals `ps.foldl gcd 0`
(`gcdList_eq_foldl`). -/
def gcdList [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (ps : List (MvPoly n R cmp)) : MvPoly n R cmp :=
  if ps.any (fun q => q.termCount == 1 && polyIsUnit q) then 1 else gcdFold 0 (sparseFirst ps)

/-- The normalized least common multiple, computed as `gcd * cofL * cofR` from the gcd
certificate. -/
def lcm [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : MvPoly n R cmp :=
  let cert := gcdCert f h
  polyNormalize (cert.gcd * cert.cofL * cert.cofR)

/-! Install the executable operations before stating contracts that use the
polynomial `GcdOps.isUnit` spelling.  The lawful instance is assembled from
those contracts below. -/

/-- Executable `GcdOps` on `MvPoly`: `gcd` is the checked dispatcher, `exactDiv` is
`quotient`, and units and unit normalization are `polyIsUnit` and `polyNormUnit`. -/
instance instGcdOpsMvPoly [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R] :
    GcdOps (MvPoly n R cmp) where
  gcd := gcd
  exactDiv := quotient
  isUnit := polyIsUnit
  normUnit := polyNormUnit

/-- The canonical gcd and cofactors of `f` and `h` satisfy `CheckedGcdResult`. -/
private theorem checkedResult [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) :
    CheckedGcdResult f h (gcd f h) (cofactors f h).1 (cofactors f h).2 := by
  simpa [gcd, cofactors] using
    (checkGcd_sound (gcdCert_checks f h))

/-- The canonical gcd divides its left input. -/
theorem gcd_dvd_left [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : gcd f h ∣ f := by
  rcases checkedResult f h with ⟨hf, _, _, _⟩
  refine ⟨(cofactors f h).1, ?_⟩
  exact hf.trans (MvPoly.mul_comm (gcd f h) (cofactors f h).1)

/-- The canonical gcd divides its right input. -/
theorem gcd_dvd_right [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : gcd f h ∣ h := by
  rcases checkedResult f h with ⟨_, hh, _, _⟩
  refine ⟨(cofactors f h).2, ?_⟩
  exact hh.trans (MvPoly.mul_comm (gcd f h) (cofactors f h).2)

/-- Every common divisor divides the canonical gcd. -/
theorem dvd_gcd [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h d : MvPoly n R cmp) (hf : d ∣ f) (hh : d ∣ h) : d ∣ gcd f h := by
  exact (checkedResult f h).greatest d hf hh

/-- The gcd is its own canonical associate. -/
theorem gcd_normalized [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : polyNormalize (gcd f h) = gcd f h := by
  exact (checkedResult f h).2.2.1

/-- The gcd of two zero polynomials is zero. -/
theorem gcd_zero_zero [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] :
    gcd (0 : MvPoly n R cmp) 0 = 0 := by
  have hzero : (0 : MvPoly n R cmp) ∣ 0 := by
    refine ⟨0, ?_⟩
    exact (MvPoly.mul_zero 0).symm
  rcases dvd_gcd 0 0 0 hzero hzero with ⟨q, hq⟩
  exact hq.trans (MvPoly.mul_zero q)

/-- The gcd of `f` and `0` is the normalization of `f`. -/
@[simp] theorem gcd_zero_right [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f : MvPoly n R cmp) : gcd f 0 = polyNormalize f := by
  let g := gcd f 0
  let a := (cofactors f 0).1
  let b := (cofactors f 0).2
  change g = polyNormalize f
  have hfa : f = g * a := (checkedResult f 0).1
  have hzero : (0 : MvPoly n R cmp) = g * b := (checkedResult f 0).2.1
  by_cases hg : g = 0
  · have hf : f = 0 := by
      calc
        f = g * a := hfa
        _ = 0 := by rw [hg, MvPoly.zero_mul]
    rw [hg, hf, polyNormalize_zero]
  · have hb : b = 0 := by
      rcases GcdDomainLaws.no_zero_div g b hzero.symm with hgz | hbz
      · exact False.elim (hg hgz)
      · exact hbz
    have haunit : polyIsUnit a = true := by
      apply (polyIsUnit_iff a).mpr
      apply (checkedResult f 0).2.2.2 a
      · refine ⟨1, ?_⟩
        exact (MvPoly.one_mul a).symm
      · refine ⟨0, ?_⟩
        exact hb.trans (MvPoly.zero_mul a).symm
    symm
    calc
      polyNormalize f = polyNormalize (g * a) :=
        congrArg polyNormalize hfa
      _ = polyNormalize g * polyNormalize a := polyNormalize_mul g a
      _ = g * 1 := by rw [gcd_normalized, polyNormalize_unit a haunit]
      _ = g := MvPoly.mul_one g

/-- The gcd of `0` and `f` is the normalization of `f`. -/
@[simp] theorem gcd_zero_left [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f : MvPoly n R cmp) : gcd 0 f = polyNormalize f := by
  let g := gcd 0 f
  let a := (cofactors 0 f).1
  let b := (cofactors 0 f).2
  change g = polyNormalize f
  have hzero : (0 : MvPoly n R cmp) = g * a := (checkedResult 0 f).1
  have hfb : f = g * b := (checkedResult 0 f).2.1
  by_cases hg : g = 0
  · have hf : f = 0 := by
      calc
        f = g * b := hfb
        _ = 0 := by rw [hg, MvPoly.zero_mul]
    rw [hg, hf, polyNormalize_zero]
  · have ha : a = 0 := by
      rcases GcdDomainLaws.no_zero_div g a hzero.symm with hgz | haz
      · exact False.elim (hg hgz)
      · exact haz
    have hbunit : polyIsUnit b = true := by
      apply (polyIsUnit_iff b).mpr
      apply (checkedResult 0 f).2.2.2 b
      · refine ⟨0, ?_⟩
        exact ha.trans (MvPoly.zero_mul b).symm
      · refine ⟨1, ?_⟩
        exact (MvPoly.one_mul b).symm
    symm
    calc
      polyNormalize f = polyNormalize (g * b) :=
        congrArg polyNormalize hfb
      _ = polyNormalize g * polyNormalize b := polyNormalize_mul g b
      _ = g * 1 := by rw [gcd_normalized, polyNormalize_unit b hbunit]
      _ = g := MvPoly.mul_one g

/-- If the left input is a unit, the gcd is `1`. -/
theorem gcd_eq_one_of_left_unit [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) (hf : polyIsUnit f = true) : gcd f h = 1 := by
  rcases (polyIsUnit_iff f).mp hf with ⟨u, hu⟩
  rcases gcd_dvd_left f h with ⟨q, hq⟩
  have hunit : polyIsUnit (gcd f h) = true := by
    apply (polyIsUnit_iff (gcd f h)).mpr
    refine ⟨q * u, ?_⟩
    calc
      gcd f h * (q * u) = (q * gcd f h) * u := by
        rw [← MvPoly.mul_assoc, MvPoly.mul_comm (gcd f h) q]
      _ = f * u := by rw [← hq]
      _ = 1 := hu
  calc
    gcd f h = polyNormalize (gcd f h) := (gcd_normalized f h).symm
    _ = 1 := polyNormalize_unit _ hunit

/-- If the right input is a unit, the gcd is `1`. -/
theorem gcd_eq_one_of_right_unit [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) (hh : polyIsUnit h = true) : gcd f h = 1 := by
  rcases (polyIsUnit_iff h).mp hh with ⟨u, hu⟩
  rcases gcd_dvd_right f h with ⟨q, hq⟩
  have hunit : polyIsUnit (gcd f h) = true := by
    apply (polyIsUnit_iff (gcd f h)).mpr
    refine ⟨q * u, ?_⟩
    calc
      gcd f h * (q * u) = (q * gcd f h) * u := by
        rw [← MvPoly.mul_assoc, MvPoly.mul_comm (gcd f h) q]
      _ = h * u := by rw [← hq]
      _ = 1 := hu
  calc
    gcd f h = polyNormalize (gcd f h) := (gcd_normalized f h).symm
    _ = 1 := polyNormalize_unit _ hunit

/-- Both inputs factor as the gcd times their cofactors. -/
theorem cofactors_spec [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) :
    f = gcd f h * (cofactors f h).1 ∧
      h = gcd f h * (cofactors f h).2 := by
  exact ⟨(checkedResult f h).1, (checkedResult f h).2.1⟩

/-- The two cofactors are coprime: every common divisor is a unit. -/
theorem cofactors_coprime [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) :
    ∀ d, d ∣ (cofactors f h).1 → d ∣ (cofactors f h).2 →
      GcdOps.isUnit d = true := by
  intro d hdL hdR
  apply (polyIsUnit_iff d).mpr
  exact (checkedResult f h).2.2.2 d hdL hdR

/-- `isCoprime` decides that every common divisor of the inputs is a unit. -/
theorem isCoprime_iff [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) :
    isCoprime f h = true ↔
      ∀ d, d ∣ f → d ∣ h → GcdOps.isUnit d = true := by
  unfold isCoprime
  rw [polyIsUnit_iff]
  constructor
  · rintro ⟨u, hu⟩ d hdf hdh
    rcases dvd_gcd f h d hdf hdh with ⟨q, hq⟩
    apply (polyIsUnit_iff d).mpr
    refine ⟨q * u, ?_⟩
    calc
      d * (q * u) = (d * q) * u := (mul_assoc d q u).symm
      _ = (q * d) * u := congrArg (fun p => p * u)
        (Lean.Grind.CommSemiring.mul_comm d q)
      _ = gcd f h * u := by rw [← hq]
      _ = 1 := hu
  · intro hcop
    exact (polyIsUnit_iff (gcd f h)).mp
      (hcop (gcd f h) (gcd_dvd_left f h) (gcd_dvd_right f h))

/-- A polynomial with no terms is zero. -/
theorem eq_zero_of_termCount [Zero R] [IsMonomialOrder cmp] {q : MvPoly n R cmp}
    (h : q.termCount = 0) : q = 0 := by
  apply termsList_inj
  have hq : q.termsList = [] := by
    unfold termsList
    unfold termCount at h
    simp [Array.size_eq_zero_iff.mp h]
  rw [hq]
  rfl

/-- `sparseFirst` keeps exactly the nonzero entries of `ps`. -/
theorem mem_sparseFirst [Zero R] [IsMonomialOrder cmp] (ps : List (MvPoly n R cmp)) (q : MvPoly n R cmp) :
    q ∈ sparseFirst ps ↔ q ∈ ps ∧ q.termCount ≠ 0 := by
  simp [sparseFirst, List.mem_mergeSort, List.mem_filter]

section GcdFold

variable [IsMonomialOrder cmp]
  [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
  [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
  [GcdProducer R]

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R] [GcdProducer R] in
private theorem dvd_trans' {a b c : MvPoly n R cmp} (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  rcases hab with ⟨x, hx⟩
  rcases hbc with ⟨y, hy⟩
  exact ⟨y * x, by rw [hy, hx, MvPoly.mul_assoc]⟩

omit [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R] [GcdProducer R] in
private theorem one_dvd' (a : MvPoly n R cmp) : (1 : MvPoly n R cmp) ∣ a :=
  ⟨a, (MvPoly.mul_one a).symm⟩

omit [LawfulBezoutOps R] [GcdProducer R] in
/-- A divisor of a unit divides every polynomial. -/
private theorem dvd_of_dvd_unit {d u : MvPoly n R cmp} (hu : polyIsUnit u = true) (hd : d ∣ u)
    (a : MvPoly n R cmp) : d ∣ a := by
  rcases (polyIsUnit_iff u).mp hu with ⟨v, hv⟩
  rcases hd with ⟨x, hx⟩
  refine ⟨a * v * x, ?_⟩
  calc
    a = a * (u * v) := by rw [hv, MvPoly.mul_one]
    _ = a * v * x * d := by rw [hx]; grind

/-- The result of `gcdFold` divides the start and every folded entry. -/
theorem gcdFold_dvd (acc : MvPoly n R cmp) (qs : List (MvPoly n R cmp)) :
    gcdFold acc qs ∣ acc ∧ ∀ q ∈ qs, gcdFold acc qs ∣ q := by
  induction qs generalizing acc with
  | nil => exact ⟨⟨1, (MvPoly.one_mul acc).symm⟩, by simp⟩
  | cons q qs ih =>
      unfold gcdFold
      split
      · exact ⟨one_dvd' acc, fun r _ => one_dvd' r⟩
      · rcases ih (gcd acc q) with ⟨hacc, hqs⟩
        refine ⟨dvd_trans' hacc (gcd_dvd_left acc q), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact dvd_trans' hacc (gcd_dvd_right acc r)
        · exact hqs r hr

/-- A common divisor of the start and every folded entry divides `gcdFold`. -/
theorem dvd_gcdFold (d acc : MvPoly n R cmp) (qs : List (MvPoly n R cmp)) (hacc : d ∣ acc)
    (hqs : ∀ q ∈ qs, d ∣ q) : d ∣ gcdFold acc qs := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons q qs ih =>
      unfold gcdFold
      split
      · rename_i hunit
        simp only [Bool.and_eq_true] at hunit
        exact dvd_of_dvd_unit hunit.2 hacc 1
      · apply ih
        · exact dvd_gcd acc q d hacc (hqs q List.mem_cons_self)
        · exact fun r hr => hqs r (List.mem_cons_of_mem q hr)

/-- `gcdFold` from a normalized start is normalized. -/
theorem gcdFold_normalized (acc : MvPoly n R cmp) (qs : List (MvPoly n R cmp))
    (hacc : polyNormalize acc = acc) : polyNormalize (gcdFold acc qs) = gcdFold acc qs := by
  induction qs generalizing acc with
  | nil => exact hacc
  | cons q qs ih =>
      unfold gcdFold
      split
      · exact polyNormalize_unit 1 ((polyIsUnit_iff 1).mpr ⟨1, MvPoly.mul_one 1⟩)
      · exact ih _ (gcd_normalized acc q)

end GcdFold

/-- The gcd of the empty list is zero. -/
@[simp] theorem gcdList_nil [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R]
    [GcdProducer R] :
    gcdList ([] : List (MvPoly n R cmp)) = 0 := by
  simp [gcdList, sparseFirst, gcdFold]

/-- The gcd of a list divides each of its members. -/
theorem gcdList_dvd [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    {p : MvPoly n R cmp} {ps : List (MvPoly n R cmp)} (hp : p ∈ ps) :
    gcdList ps ∣ p := by
  unfold gcdList
  split
  · exact one_dvd' p
  · by_cases hz : p.termCount = 0
    · rw [eq_zero_of_termCount hz]
      exact ⟨0, (MvPoly.zero_mul _).symm⟩
    · exact (gcdFold_dvd 0 _).2 p ((mem_sparseFirst ps p).mpr ⟨hp, hz⟩)

/-- Every common divisor of a list divides its gcd. -/
theorem dvd_gcdList [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    {d : MvPoly n R cmp} {ps : List (MvPoly n R cmp)}
    (hd : ∀ p ∈ ps, d ∣ p) : d ∣ gcdList ps := by
  unfold gcdList
  split
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨u, hu, hunit⟩
    simp only [Bool.and_eq_true] at hunit
    exact dvd_of_dvd_unit hunit.2 (hd u hu) 1
  · apply dvd_gcdFold d 0 _ ⟨0, (MvPoly.zero_mul d).symm⟩
    intro q hq
    exact hd q ((mem_sparseFirst ps q).mp hq).1

/-- The gcd of a list is normalized. -/
theorem gcdList_normalized [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (ps : List (MvPoly n R cmp)) : polyNormalize (gcdList ps) = gcdList ps := by
  unfold gcdList
  split
  · exact polyNormalize_unit 1 ((polyIsUnit_iff 1).mpr ⟨1, MvPoly.mul_one 1⟩)
  · exact gcdFold_normalized 0 _ polyNormalize_zero

/-- `gcdList` is the left fold of `gcd` from `0`: both are normalized and each divides the
other. -/
theorem gcdList_eq_foldl [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (ps : List (MvPoly n R cmp)) : gcdList ps = ps.foldl gcd 0 := by
  have foldNorm : ∀ (xs : List (MvPoly n R cmp)) (acc : MvPoly n R cmp),
      polyNormalize acc = acc → polyNormalize (xs.foldl gcd acc) = xs.foldl gcd acc := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons a xs ih => intro acc _; exact ih _ (gcd_normalized acc a)
  have foldDvd : ∀ (xs : List (MvPoly n R cmp)) (acc : MvPoly n R cmp),
      xs.foldl gcd acc ∣ acc ∧ ∀ q ∈ xs, xs.foldl gcd acc ∣ q := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨⟨1, (MvPoly.one_mul acc).symm⟩, by simp⟩
    | cons a xs ih =>
        intro acc
        rcases ih (gcd acc a) with ⟨hacc, hqs⟩
        refine ⟨dvd_trans' hacc (gcd_dvd_left acc a), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact dvd_trans' hacc (gcd_dvd_right acc r)
        · exact hqs r hr
  have foldGreatest : ∀ (d : MvPoly n R cmp) (xs : List (MvPoly n R cmp)) (acc : MvPoly n R cmp),
      d ∣ acc → (∀ q ∈ xs, d ∣ q) → d ∣ xs.foldl gcd acc := by
    intro d xs
    induction xs with
    | nil => intro acc h _; exact h
    | cons a xs ih =>
        intro acc hacc hxs
        exact ih _ (dvd_gcd acc a d hacc (hxs a List.mem_cons_self))
          (fun q hq => hxs q (List.mem_cons_of_mem a hq))
  have h := eq_polyNormalize_of_dvd (gcdList ps) (ps.foldl gcd 0) (gcdList_normalized ps)
    (foldGreatest _ ps 0 ⟨0, (MvPoly.zero_mul _).symm⟩ (fun q hq => gcdList_dvd hq))
    (dvd_gcdList (foldDvd ps 0).2)
  rw [h, foldNorm ps 0 polyNormalize_zero]

/-- The lcm of `0` and `f` is zero. -/
@[simp] theorem lcm_zero_left [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f : MvPoly n R cmp) : lcm 0 f = 0 := by
  change polyNormalize
    (gcd 0 f * (cofactors 0 f).1 * (cofactors 0 f).2) = 0
  rw [← (checkedResult 0 f).1]
  rw [MvPoly.zero_mul, polyNormalize_zero]

/-- The lcm of `f` and `0` is zero. -/
@[simp] theorem lcm_zero_right [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f : MvPoly n R cmp) : lcm f 0 = 0 := by
  change polyNormalize
    (gcd f 0 * (cofactors f 0).1 * (cofactors f 0).2) = 0
  have hswap :
      gcd f 0 * (cofactors f 0).1 * (cofactors f 0).2 =
        (gcd f 0 * (cofactors f 0).2) * (cofactors f 0).1 := by
    calc
      gcd f 0 * (cofactors f 0).1 * (cofactors f 0).2 =
          gcd f 0 * ((cofactors f 0).1 * (cofactors f 0).2) :=
        MvPoly.mul_assoc _ _ _
      _ = gcd f 0 * ((cofactors f 0).2 * (cofactors f 0).1) :=
        congrArg (fun p => gcd f 0 * p)
          (MvPoly.mul_comm (cofactors f 0).1 (cofactors f 0).2)
      _ = (gcd f 0 * (cofactors f 0).2) * (cofactors f 0).1 :=
        (MvPoly.mul_assoc _ _ _).symm
  rw [hswap, ← (checkedResult f 0).2.1]
  rw [MvPoly.zero_mul, polyNormalize_zero]

/-- The left input divides the lcm. -/
theorem dvd_lcm_left [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : f ∣ lcm f h := by
  change f ∣ polyNormalize
    (gcd f h * (cofactors f h).1 * (cofactors f h).2)
  let raw := gcd f h * (cofactors f h).1 * (cofactors f h).2
  refine ⟨(cofactors f h).2 * polyNormUnit raw, ?_⟩
  change raw * polyNormUnit raw =
    ((cofactors f h).2 * polyNormUnit raw) * f
  calc
    raw * polyNormUnit raw =
        (gcd f h * (cofactors f h).1) *
          ((cofactors f h).2 * polyNormUnit raw) :=
      MvPoly.mul_assoc _ _ _
    _ = ((cofactors f h).2 * polyNormUnit raw) *
          (gcd f h * (cofactors f h).1) := MvPoly.mul_comm _ _
    _ = ((cofactors f h).2 * polyNormUnit raw) * f :=
      congrArg (fun p => ((cofactors f h).2 * polyNormUnit raw) * p)
        (checkedResult f h).1.symm

/-- The right input divides the lcm. -/
theorem dvd_lcm_right [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : h ∣ lcm f h := by
  change h ∣ polyNormalize
    (gcd f h * (cofactors f h).1 * (cofactors f h).2)
  let raw := gcd f h * (cofactors f h).1 * (cofactors f h).2
  refine ⟨(cofactors f h).1 * polyNormUnit raw, ?_⟩
  change raw * polyNormUnit raw =
    ((cofactors f h).1 * polyNormUnit raw) * h
  calc
    raw * polyNormUnit raw =
        (gcd f h * (cofactors f h).2 * (cofactors f h).1) *
          polyNormUnit raw := by
      congr 2
      calc
        gcd f h * (cofactors f h).1 * (cofactors f h).2 =
            gcd f h * ((cofactors f h).1 * (cofactors f h).2) :=
          MvPoly.mul_assoc _ _ _
        _ = gcd f h * ((cofactors f h).2 * (cofactors f h).1) :=
          congrArg (fun p => gcd f h * p)
            (MvPoly.mul_comm (cofactors f h).1 (cofactors f h).2)
        _ = gcd f h * (cofactors f h).2 * (cofactors f h).1 :=
          (MvPoly.mul_assoc _ _ _).symm
    _ = (gcd f h * (cofactors f h).2) *
          ((cofactors f h).1 * polyNormUnit raw) :=
      MvPoly.mul_assoc _ _ _
    _ = ((cofactors f h).1 * polyNormUnit raw) *
          (gcd f h * (cofactors f h).2) := MvPoly.mul_comm _ _
    _ = ((cofactors f h).1 * polyNormUnit raw) * h :=
      congrArg (fun p => ((cofactors f h).1 * polyNormUnit raw) * p)
        (checkedResult f h).2.1.symm

/-- The lcm divides every common multiple, so it is a least common multiple. -/
theorem lcm_dvd [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h m : MvPoly n R cmp) (hf : f ∣ m) (hh : h ∣ m) :
    lcm f h ∣ m := by
  let g := gcd f h
  let a := (cofactors f h).1
  let b := (cofactors f h).2
  let raw := g * a * b
  change polyNormalize raw ∣ m
  have hfa : f = g * a := (checkedResult f h).1
  have hhb : h = g * b := (checkedResult f h).2.1
  by_cases hg : g = 0
  · have hfzero : f = 0 := by
      calc
        f = g * a := hfa
        _ = 0 := by rw [hg, MvPoly.zero_mul]
    rcases hf with ⟨q, hqm⟩
    have hm : m = 0 := by
      calc
        m = q * f := hqm
        _ = 0 := by rw [hfzero, MvPoly.mul_zero]
    refine ⟨0, ?_⟩
    calc
      m = 0 := hm
      _ = 0 * polyNormalize raw := (MvPoly.zero_mul _).symm
  · rcases hf with ⟨x, hxm⟩
    rcases hh with ⟨y, hym⟩
    have hcancel : x * a = y * b := by
      have heq : g * (x * a) = g * (y * b) := by
        calc
          g * (x * a) = (g * x) * a := (MvPoly.mul_assoc g x a).symm
          _ = (x * g) * a :=
            congrArg (fun p => p * a) (MvPoly.mul_comm g x)
          _ = x * (g * a) := MvPoly.mul_assoc x g a
          _ = m := (hxm.trans (congrArg (fun p => x * p) hfa)).symm
          _ = y * (g * b) := hym.trans (congrArg (fun p => y * p) hhb)
          _ = (y * g) * b := (MvPoly.mul_assoc y g b).symm
          _ = (g * y) * b :=
            congrArg (fun p => p * b) (MvPoly.mul_comm y g)
          _ = g * (y * b) := MvPoly.mul_assoc g y b
      have hzero : g * (x * a - y * b) = 0 := by grind
      rcases GcdDomainLaws.no_zero_div g (x * a - y * b) hzero with
        hgz | hrest
      · exact False.elim (hg hgz)
      · grind
    have hcop : CoprimeCofactors a b := by
      exact (checkedResult f h).2.2.2
    have hbxa : b ∣ x * a := ⟨y, hcancel⟩
    have hbxb : b ∣ x * b := ⟨x, rfl⟩
    have hbx : b ∣ x :=
      CoprimeCancelLaws.cancel_coprime x a b b hcop hbxa hbxb
    rcases hbx with ⟨z, hx⟩
    have hraw : raw ∣ m := by
      refine ⟨z, ?_⟩
      calc
        m = x * f := hxm
        _ = (z * b) * (g * a) := by rw [hx, hfa]
        _ = z * (b * (g * a)) := MvPoly.mul_assoc _ _ _
        _ = z * ((g * a) * b) :=
          congrArg (fun p => z * p) (MvPoly.mul_comm b (g * a))
        _ = z * raw := rfl
    rcases hraw with ⟨z, hzm⟩
    rcases (polyIsUnit_iff (polyNormUnit raw)).mp
        (polyNormUnit_isUnit raw) with ⟨v, hv⟩
    refine ⟨z * v, ?_⟩
    change m = (z * v) * (raw * polyNormUnit raw)
    calc
      m = z * raw := hzm
      _ = (z * v) * (raw * polyNormUnit raw) := by grind

/-- The lcm is its own canonical associate. Its hypotheses match `lcm_dvd`. -/
@[nolint unusedArguments]
theorem lcm_normalized [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : polyNormalize (lcm f h) = lcm f h := by
  exact polyNormalize_idem _

/-- Reordering to `cmp'` and back to `cmp` returns the original polynomial. -/
private theorem reorder_reorder
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] [IsMonomialOrder cmp']
    [Lean.Grind.CommRing R] [DecidableEq R]
    (p : MvPoly n R cmp) : reorder cmp (reorder cmp' p) = p := by
  apply ext
  intro m
  rw [coeff_reorder, coeff_reorder]

/-- Changing the monomial order preserves divisibility. -/
private theorem reorder_dvd
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] [IsMonomialOrder cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    {p q : MvPoly n R cmp} (hpq : p ∣ q) :
    reorder cmp' p ∣ reorder cmp' q := by
  rcases hpq with ⟨a, ha⟩
  refine ⟨reorder cmp' a, ?_⟩
  calc
    reorder cmp' q = reorder cmp' (a * p) := congrArg (reorder cmp') ha
    _ = reorder cmp' a * reorder cmp' p := reorder_mul a p

/-- Changing the monomial order changes the gcd only by a unit scalar, so gcds are independent of
the chosen order up to associates. -/
theorem gcd_reorder
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] [IsMonomialOrder cmp']
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) :
    ∃ u v : R, u * v = 1 ∧
      gcd (reorder cmp' f) (reorder cmp' h) =
        reorder cmp' (gcd f h) * C u := by
  let g := gcd f h
  let g' := gcd (reorder cmp' f) (reorder cmp' h)
  let r := reorder cmp' g
  have hrdvd : r ∣ g' := by
    apply dvd_gcd
    · exact reorder_dvd (gcd_dvd_left f h)
    · exact reorder_dvd (gcd_dvd_right f h)
  have hg'dvd : g' ∣ r := by
    have hleft : reorder cmp g' ∣ f := by
      have := reorder_dvd (cmp := cmp') (cmp' := cmp)
        (gcd_dvd_left (reorder cmp' f) (reorder cmp' h))
      simpa [reorder_reorder] using this
    have hright : reorder cmp g' ∣ h := by
      have := reorder_dvd (cmp := cmp') (cmp' := cmp)
        (gcd_dvd_right (reorder cmp' f) (reorder cmp' h))
      simpa [reorder_reorder] using this
    have hback : reorder cmp g' ∣ g := dvd_gcd f h _ hleft hright
    have := reorder_dvd (cmp := cmp) (cmp' := cmp') hback
    simpa [reorder_reorder] using this
  have hcanon : g' = polyNormalize r :=
    eq_polyNormalize_of_dvd g' r (gcd_normalized _ _) hg'dvd hrdvd
  cases hlead : r.leadingTerm with
  | none =>
      refine ⟨1, 1, Lean.Grind.Semiring.mul_one 1, ?_⟩
      change g' = r * C 1
      rw [hcanon]
      unfold polyNormalize polyNormUnit
      rw [hlead]
      rfl
  | some term =>
      rcases term with ⟨m, c⟩
      rcases LawfulGcdOps.normUnit_unit c with ⟨v, hv⟩
      refine ⟨GcdOps.normUnit c, v, hv, ?_⟩
      change g' = r * C (GcdOps.normUnit c)
      rw [hcanon]
      unfold polyNormalize polyNormUnit
      rw [hlead]

/-- The multivariate `GcdOps` instance satisfies the gcd-domain laws, so multivariate polynomials
can themselves be coefficients of a gcd computation. -/
instance instLawfulGcdOpsMvPoly [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R] :
    LawfulGcdOps (MvPoly n R cmp) := by
  refine {
    dvd_iff := ?_
    one_ne_zero := ?_
    no_zero_div := ?_
    gcd_dvd_left := gcd_dvd_left
    gcd_dvd_right := gcd_dvd_right
    dvd_gcd := dvd_gcd
    gcd_normalized := gcd_normalized
    exactDiv_cancel := ?_
    isUnit_iff := polyIsUnit_iff
    normUnit_unit := ?_
    normalize_mul := polyNormalize_mul
    normalize_idem := polyNormalize_idem
    normalize_unit := polyNormalize_unit }
  · intro a b
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, hq.trans (MvPoly.mul_comm q a)⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq.trans (MvPoly.mul_comm a q)⟩
  · intro hone
    have hcoeff := congrArg (coeff (Mono.zero : Mono n)) hone
    rw [coeff_one, coeff_zero, ite_eq_left rfl] at hcoeff
    exact LawfulGcdOps.one_ne_zero hcoeff
  · intro a b hab
    exact MvPoly.zero_product LawfulGcdOps.no_zero_div hab
  · intro a b hb
    change quotient (a * b) b = a
    unfold quotient
    have hdiv : divExact? (a * b) b = some a :=
      (divExact?_eq hb).mpr rfl
    simp [hdiv]
  · intro a
    exact (polyIsUnit_iff (polyNormUnit a)).mp
      (polyNormUnit_isUnit a)

end Hex.MvPoly
