/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import Init.Data.List.Lemmas
public import HexRCF.Syntax
public import HexRCF.SturmCheck

public section

/-!
# Multiplication-checkable RCF carriers

The carrier checker recomputes the distinct nonconstant atom polynomials and
their product from the reflected sentence; repeated atoms enter the product
once. A certificate supplies a proposed
square-free carrier, two factor witnesses, two nonzero integer scales, and a
multiplication-only Sturm replay for the carrier. Checking uses only exact
polynomial arithmetic, differentiation, coefficient equality, and the replay
checker. Real-polynomial consequences live in `HexRCF.Carrier`.
-/

namespace Hex.RCF

/-- Coefficient-equality membership test for literal polynomials. This avoids
the derived array equality that does not kernel-reduce through modules. -/
@[expose]
def containsPoly (p : ZPoly) : List ZPoly → Bool
  | [] => false
  | q :: qs => CoeffList.beqPoly p q || containsPoly p qs

/-- Coefficient-based polynomial membership agrees with list membership. -/
theorem containsPoly_iff {p : ZPoly} {ps : List ZPoly} :
    containsPoly p ps = true ↔ p ∈ ps := by
  induction ps with
  | nil => simp [containsPoly]
  | cons q qs ih =>
      simp [containsPoly, Bool.or_eq_true, CoeffList.beqPoly_iff, ih]

/-- The coefficient-equality membership test is false exactly on
nonmembership. -/
theorem containsPoly_eq_false_iff {p : ZPoly} {ps : List ZPoly} :
    containsPoly p ps = false ↔ p ∉ ps := by
  rw [Bool.eq_false_iff]
  exact not_congr containsPoly_iff

/-- First-occurrence-preserving duplicate removal with an explicit seen set. -/
@[expose]
def dedupPolysAux (seen : List ZPoly) : List ZPoly → List ZPoly
  | [] => []
  | p :: ps =>
      if containsPoly p seen then dedupPolysAux seen ps
      else p :: dedupPolysAux (p :: seen) ps

/-- Deterministic first-occurrence-preserving duplicate removal using only
coefficient equality. -/
@[expose]
def dedupPolys (ps : List ZPoly) : List ZPoly := dedupPolysAux [] ps

/-- A polynomial survives duplicate removal exactly when it occurs in the
input and has not already occurred in `seen`. -/
theorem mem_dedupPolysAux {p : ZPoly} {seen ps : List ZPoly} :
    p ∈ dedupPolysAux seen ps ↔ p ∈ ps ∧ p ∉ seen := by
  classical
  induction ps generalizing seen p with
  | nil => simp [dedupPolysAux]
  | cons q qs ih =>
      simp only [dedupPolysAux]
      split <;> rename_i hq
      · have hqmem : q ∈ seen := containsPoly_iff.mp hq
        simp only [ih, List.mem_cons]
        by_cases hpq : p = q
        · subst p
          simp [hqmem]
        · simp [hpq]
      · have hqmem : q ∉ seen := by
          apply containsPoly_eq_false_iff.mp
          cases h : containsPoly q seen <;> simp_all
        simp only [List.mem_cons, ih]
        by_cases hpq : p = q
        · subst p
          simp [hqmem]
        · simp [hpq]

/-- Duplicate removal preserves polynomial membership. -/
theorem mem_dedupPolys {p : ZPoly} {ps : List ZPoly} :
    p ∈ dedupPolys ps ↔ p ∈ ps := by
  simp [dedupPolys, mem_dedupPolysAux]

/-- Duplicate removal with an initial seen list produces no duplicate entries. -/
theorem dedupPolysAux_nodup (seen ps : List ZPoly) :
    (dedupPolysAux seen ps).Nodup := by
  induction ps generalizing seen with
  | nil => simp [dedupPolysAux]
  | cons p ps ih =>
      simp only [dedupPolysAux]
      split
      · exact ih seen
      · apply List.nodup_cons.mpr
        exact ⟨by simp [mem_dedupPolysAux], ih (p :: seen)⟩

/-- Duplicate removal produces no duplicate entries. -/
theorem dedupPolys_nodup (ps : List ZPoly) : (dedupPolys ps).Nodup :=
  dedupPolysAux_nodup [] ps

/-- The product of the distinct nonconstant atom polynomials. Repeated atoms
contribute their roots once, so the product, and the carrier identities
checked against it, grow with the distinct atoms rather than with every
occurrence. -/
@[expose]
def Sentence.product (s : Sentence) : ZPoly := (dedupPolys s.polys).prod

/-- Multiplication-checkable witnesses that a polynomial is a square-free
carrier for the atom product of a sentence. -/
structure CarrierCert where
  /-- Proposed square-free carrier `P`. -/
  carrier : ZPoly
  /-- Repeated-factor witness `R`. -/
  repeated : ZPoly
  /-- Derivative quotient witness `S`. -/
  derivPart : ZPoly
  /-- Nonzero scale `k` in `Q = scale k (P * R)`. -/
  factorScale : Int
  /-- Nonzero scale `d` in `scale d Q' = R * S`. -/
  derivScale : Int
  /-- Generalized Sturm replay proving the carrier squarefree. -/
  replay : SturmReplay

namespace CarrierCert

/-- Carrier validation against a supplied distinct atom list. Callers pass
`dedupPolys s.polys`, computed once and shared with the sign-matrix layer. -/
@[expose]
def checkWith (s : Sentence) (distinct : List ZPoly) (cert : CarrierCert) : Bool :=
  let q := CoeffList.prod (distinct.map CoeffList.of)
  -- `Sentence.polys` filters by this predicate. Retaining this redundant
  -- re-check states the certificate condition where it is checked.
  s.polys.all (fun p => decide (0 < p.natDegree)) &&
  CoeffList.posDegree q &&
  !cert.repeated.isZero &&
  decide (cert.factorScale ≠ 0) &&
  decide (cert.derivScale ≠ 0) &&
  CoeffList.eq q
    (CoeffList.scale cert.factorScale
      (CoeffList.mul (CoeffList.of cert.carrier) (CoeffList.of cert.repeated))) &&
  CoeffList.eq (CoeffList.scale cert.derivScale (CoeffList.deriv q))
    (CoeffList.mul (CoeffList.of cert.repeated) (CoeffList.of cert.derivPart)) &&
  cert.replay.check cert.carrier

/-- Executable carrier validation. The atom product is recomputed from the
sentence and is never supplied by the certificate. -/
@[expose]
def check (s : Sentence) (cert : CarrierCert) : Bool :=
  cert.checkWith s (dedupPolys s.polys)

/-- Proposition-level facts recovered from the Boolean carrier checker. -/
@[expose]
def Valid (s : Sentence) (cert : CarrierCert) : Prop :=
  let q := s.product
  (∀ p ∈ s.polys, 0 < p.natDegree) ∧
  0 < q.natDegree ∧
  cert.repeated ≠ 0 ∧
  cert.factorScale ≠ 0 ∧
  cert.derivScale ≠ 0 ∧
  q = DensePoly.scale cert.factorScale (cert.carrier * cert.repeated) ∧
  DensePoly.scale cert.derivScale (DensePoly.derivative q) =
    cert.repeated * cert.derivPart ∧
  cert.replay.check cert.carrier = true

/-- Soundness of the executable carrier checker. -/
theorem check_sound {s : Sentence} {cert : CarrierCert}
    (h : cert.check s = true) : cert.Valid s := by
  simp only [check, checkWith, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hdegrees, hqdeg⟩, hr0⟩, hk0⟩, hd0⟩, hfactor⟩,
    hderiv⟩, hreplay⟩ := h
  have hq : CoeffList.denote (CoeffList.prod ((dedupPolys s.polys).map CoeffList.of)) =
      s.product :=
    CoeffList.denote_prod (dedupPolys s.polys)
  have hqdeg := CoeffList.natDegree_pos_of_posDegree hqdeg
  rw [hq] at hqdeg
  have hdegrees' : ∀ p ∈ s.polys, 0 < p.natDegree := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hdegrees
  refine ⟨hdegrees', hqdeg, ?_, hk0, hd0, ?_, ?_, hreplay⟩
  · simp only [Bool.not_eq_true'] at hr0
    have hr := (DensePoly.isZero_eq_false_iff cert.repeated).mp hr0
    intro hzero
    rw [hzero] at hr
    simp at hr
  · exact CoeffList.eq_sound hq (by coeff_list_denote)
      hfactor
  · exact CoeffList.eq_sound (by coeff_list_denote; rw [hq])
      (by coeff_list_denote) hderiv

/-- The carrier replay component recovered from the combined checker. -/
theorem replay_of_check {s : Sentence} {cert : CarrierCert}
    (h : cert.check s = true) : cert.replay.check cert.carrier = true :=
  (check_sound h).2.2.2.2.2.2.2

/-- An accepted carrier certificate has a nonzero carrier polynomial. -/
theorem carrier_ne_zero {s : Sentence} {cert : CarrierCert}
    (h : cert.check s = true) : cert.carrier ≠ 0 := by
  obtain ⟨_hdegrees, _hqdeg, _hr0, _hk0, _hd0, _hfactor, _hderiv, hreplay⟩ :=
    check_sound h
  exact SturmReplay.head_ne_zero hreplay

/-- A positive literal degree implies a nonzero executable polynomial. -/
private theorem ne_zero_of_degree_pos {p : ZPoly}
    (h : 0 < p.natDegree) : p ≠ 0 := by
  intro hp
  subst p
  simp [DensePoly.natDegree, DensePoly.degree?] at h

/-- The recomputed atom product is nonzero for an accepted certificate. -/
theorem product_ne_zero {s : Sentence} {cert : CarrierCert}
    (h : cert.check s = true) : s.product ≠ 0 :=
  ne_zero_of_degree_pos (check_sound h).2.1

end CarrierCert

end Hex.RCF
