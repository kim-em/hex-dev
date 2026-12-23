/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cover
public import HexCoverings.Covering

/-!
The required projection of a covering-characterization certificate.

The Collins projection of a pair `{f, g}` lists, up to sign, members of the projections of `{f}`
and `{g}` and the principal subresultant coefficients of a reductum of `f` with a reductum of `g`
(`mem_collinsProjectionWith_pair`). So the checked product identities of
`Covering.requiredProjection` make the Collins projection of every required family sign-invariant
on the base (`requiredProjection_signInvariant`), which is the hypothesis of the delineation of
that family.
-/

@[expose] public section

open Hex Hex.Coverings Hex.RealFormula TauCeti

namespace HexCoveringsTheory

section Pair

variable {R : Type*} [CommRing R] [DecidableEq R]
  {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R}

/-- A member of the principal subresultant coefficients of two members of a family's reducta is,
up to sign, a member of the family's Collins projection. -/
theorem exists_mem_collinsProjectionWith_of_pscs
    (hdet : DensePoly.Subresultant.LawfulDet det)
    {F : List (DensePoly R)} {r s : DensePoly R} (hr : r ∈ F.flatMap DensePoly.reducta)
    (hs : s ∈ F.flatMap DensePoly.reducta) {a : R}
    (ha : a ∈ DensePoly.Subresultant.pscsWith det r s) :
    ∃ b ∈ DensePoly.collinsProjectionWith det F, a = b ∨ a = -b := by
  have hT {t : DensePoly R} (ht : t ∈ F.flatMap DensePoly.reducta) :
      t ∈ (F.flatMap DensePoly.reducta).eraseDups := List.mem_eraseDups.2 ht
  have hpair {b : R} (hb : b ∈ DensePoly.pairPscsWith det (F.flatMap DensePoly.reducta).eraseDups) :
      b ∈ DensePoly.collinsProjectionWith det F := by
    simp only [DensePoly.collinsProjectionWith, List.mem_append]
    exact .inr hb
  rcases DensePoly.pscsWith_subset_pairPscsWith (det := det) hdet (hT hr) (hT hs) with h | h
  · exact ⟨a, hpair (h a ha), .inl rfl⟩
  · obtain ⟨q, hq, hpm⟩ := DensePoly.exists_mem_pscsWith_swap hdet r s ha
    exact ⟨q, hpair (h q hq), hpm⟩

/-- **The Collins projection of a pair.** Every member of the Collins projection of `{f, g}` is,
up to sign, a member of the projection of `{f}` or of `{g}`, or a principal subresultant
coefficient of a reductum of `f` with a reductum of `g`. -/
theorem mem_collinsProjectionWith_pair (hdet : DensePoly.Subresultant.LawfulDet det)
    {f g : DensePoly R} {a : R} (ha : a ∈ DensePoly.collinsProjectionWith det [f, g]) :
    (∃ b ∈ DensePoly.collinsProjectionWith det [f], a = b ∨ a = -b) ∨
      (∃ b ∈ DensePoly.collinsProjectionWith det [g], a = b ∨ a = -b) ∨
      ∃ r ∈ (DensePoly.reducta f).eraseDups, ∃ s ∈ (DensePoly.reducta g).eraseDups,
        ∃ b ∈ DensePoly.Subresultant.pscsWith det r s, a = b ∨ a = -b := by
  have hsingle {h : DensePoly R} {b : R}
      (hb : b ∈ DensePoly.collinsProjectionWith det [h]) :
      ∃ b' ∈ DensePoly.collinsProjectionWith det [h], b = b' ∨ b = -b' := ⟨b, hb, .inl rfl⟩
  have hred {h : DensePoly R} {t : DensePoly R} (ht : t ∈ DensePoly.reducta h) :
      t ∈ [h].flatMap DensePoly.reducta := by simpa using ht
  have hmem {t : DensePoly R} (ht : t ∈ ([f, g].flatMap DensePoly.reducta).eraseDups) :
      t ∈ DensePoly.reducta f ∨ t ∈ DensePoly.reducta g := by
    simpa using List.mem_eraseDups.1 ht
  simp only [DensePoly.collinsProjectionWith, List.mem_append, List.mem_flatMap] at ha
  rcases ha with (⟨r, hr, ha⟩ | ⟨r, hr, ha⟩) | ha
  · rcases hmem hr with hr | hr
    · refine .inl (hsingle ?_)
      simp only [DensePoly.collinsProjectionWith, List.mem_append, List.mem_flatMap]
      exact .inl (.inl ⟨r, List.mem_eraseDups.2 (hred hr), ha⟩)
    · refine .inr (.inl (hsingle ?_))
      simp only [DensePoly.collinsProjectionWith, List.mem_append, List.mem_flatMap]
      exact .inl (.inl ⟨r, List.mem_eraseDups.2 (hred hr), ha⟩)
  · rcases hmem hr with hr | hr
    · refine .inl (hsingle ?_)
      simp only [DensePoly.collinsProjectionWith, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨r, List.mem_eraseDups.2 (hred hr), ha⟩)
    · refine .inr (.inl (hsingle ?_))
      simp only [DensePoly.collinsProjectionWith, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨r, List.mem_eraseDups.2 (hred hr), ha⟩)
  · obtain ⟨r, hr, s, hs, ha⟩ := DensePoly.mem_pairPscsWith hdet ha
    rcases hmem hr with hr | hr <;> rcases hmem hs with hs | hs
    · exact .inl (exists_mem_collinsProjectionWith_of_pscs hdet (hred hr) (hred hs) ha)
    · exact .inr (.inr ⟨r, List.mem_eraseDups.2 hr, s, List.mem_eraseDups.2 hs, a, ha, .inl rfl⟩)
    · obtain ⟨q, hq, hpm⟩ := DensePoly.exists_mem_pscsWith_swap hdet r s ha
      exact .inr (.inr ⟨s, List.mem_eraseDups.2 hs, r, List.mem_eraseDups.2 hr, q, hq, hpm⟩)
    · exact .inr (.inl (exists_mem_collinsProjectionWith_of_pscs hdet (hred hr) (hred hs) ha))

end Pair

section Required

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} {fams : List (List ℕ)}

/-- If the singleton `[q]` is a required family and `fam[q]? = some f`, every member of the
projection `Cert.projection k [f]` of `f` belongs to the required projection of `fam`. -/
private theorem mem_requiredProjection_single {q : ℕ} {f : KPoly} (hF : [q] ∈ fams)
    (hf : fam[q]? = some f) {p : KPoly} (hp : p ∈ Cert.projection k [f]) :
    p ∈ Covering.requiredProjection k fam fams := by
  unfold Covering.requiredProjection
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨[q], hF, by simpa [hf] using hp⟩

/-- If the pair `[q, d]` is a required family with `fam[q]? = some f` and `fam[d]? = some g`,
every member of the cross terms `Covering.cross k f g` belongs to the required projection of
`fam`. -/
private theorem mem_requiredProjection_pair {q d : ℕ} {f g : KPoly} (hF : [q, d] ∈ fams)
    (hf : fam[q]? = some f) (hg : fam[d]? = some g) {p : KPoly} (hp : p ∈ Covering.cross k f g) :
    p ∈ Covering.requiredProjection k fam fams := by
  unfold Covering.requiredProjection
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨[q, d], hF, by simpa [hf, hg] using hp⟩

/-- Let `r` be a reductum of the dense view of `f` and `s` one of the dense view of `g`. Every
principal subresultant coefficient `b` of `r` and `s` is zero or has its kernel list in
`Covering.cross k f g`. -/
private theorem mem_cross {f g : KPoly} {r s : DensePoly (RealFormula.Poly k)}
    (hr : r ∈ (DensePoly.reducta (Covering.view k f)).eraseDups)
    (hs : s ∈ (DensePoly.reducta (Covering.view k g)).eraseDups) {b : RealFormula.Poly k}
    (hb : b ∈ DensePoly.Subresultant.pscsWith Poly.detSquare r s) :
    b = 0 ∨ MvPoly.Kernel.toList b ∈ Covering.cross k f g := by
  by_cases h : (MvPoly.Kernel.toList b).isEmpty
  · left
    rw [List.isEmpty_iff] at h
    rw [← MvPoly.Kernel.denote_toList (cmp := Mono.lex) b, h]
    rfl
  · right
    unfold Covering.cross
    simp only [List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_flatMap]
    exact ⟨⟨b, ⟨r, List.mem_eraseDups.1 hr, s, List.mem_eraseDups.1 hs, hb⟩, rfl⟩, by simpa using h⟩

/-- Every member of the cross terms `Covering.cross k f g` is a term list in the `k` base
variables: all its exponent lists have length `k`. -/
private theorem arity_of_mem_cross {f g : KPoly} {p : KPoly} (hp : p ∈ Covering.cross k f g) :
    Arity k p := by
  unfold Covering.cross at hp
  simp only [List.mem_eraseDups, List.mem_filter, List.mem_map] at hp
  obtain ⟨⟨b, -, rfl⟩, -⟩ := hp
  exact (MvPoly.Kernel.toList_canonical (cmp := Mono.lex) b).1

/-- Every member of the required projection of `fam`, the projections of the required singletons
together with the cross terms of the required pairs, is a term list in the `k` base variables:
all its exponent lists have length `k`. -/
private theorem arity_of_mem_requiredProjection {p : KPoly}
    (hp : p ∈ Covering.requiredProjection k fam fams) : Arity k p := by
  unfold Covering.requiredProjection at hp
  rw [List.mem_eraseDups, List.mem_flatMap] at hp
  obtain ⟨F, -, hp⟩ := hp
  rcases F with _ | ⟨q, _ | ⟨d, _ | ⟨_, _⟩⟩⟩
  · simp at hp
  · cases hfq : fam[q]? <;> simp [hfq] at hp
    exact arity_of_mem_projection hp
  · cases hfq : fam[q]? <;> cases hfd : fam[d]? <;> simp [hfq, hfd] at hp
    exact arity_of_mem_cross hp
  · simp at hp

/-- A stored kernel list together with a scaling relation is a stored representative. -/
private theorem stored_of_toList {stored : List KPoly} {a b : RealFormula.Poly k}
    (hab : a = b ∨ a = -b)
    (hb : b = 0 ∨ MvPoly.Kernel.toList b ∈ stored) :
    a = 0 ∨ ∃ c : Int, c ≠ 0 ∧
      MvPoly.C c * a ∈ stored.map fun l ↦ (MvPoly.Kernel.denote l : RealFormula.Poly k) := by
  rcases hb with rfl | hb
  · left
    rcases hab with rfl | rfl <;> simp
  · right
    have hden : (MvPoly.Kernel.denote (MvPoly.Kernel.toList b) : RealFormula.Poly k) = b :=
      MvPoly.Kernel.denote_toList b
    rcases hab with rfl | rfl
    · refine ⟨1, one_ne_zero, List.mem_map.2 ⟨_, hb, ?_⟩⟩
      rw [hden]
      apply HexMvPolyTheory.toMvPolynomial_injective
      simp
    · refine ⟨-1, by decide, List.mem_map.2 ⟨_, hb, ?_⟩⟩
      rw [hden]
      apply HexMvPolyTheory.toMvPolynomial_injective
      simp

/-- The checked identities make every stored member sign-invariant on the base. -/
private theorem requiredProjection_stored (hgood : PathGood path k) {req : List Cert.Prod}
    (h : ((Covering.requiredProjection k fam fams).length == req.length &&
      ((Covering.requiredProjection k fam fams).zip req).all fun ((q, pr) : KPoly × Cert.Prod) ↦
        pr.check path k q) = true) :
    ∀ q' ∈ (Covering.requiredProjection k fam fams).map
        fun l ↦ (MvPoly.Kernel.denote l : RealFormula.Poly k),
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x
        (HexMvPolyTheory.toMvPolynomial q')) (pathSet path k) := by
  intro q' hq'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq'
  obtain ⟨pr, hpr⟩ := exists_prod_of_check h l hl
  obtain ⟨hc, -, fs, hfs, hid⟩ :=
    Prod.check_sound hpr hgood.arity (arity_of_mem_requiredProjection hl)
  have := signInvariant_of_identity hc (fun x hx ↦ hgood.sign x (hfs x hx))
    (fun z ↦ hid _ (by simp))
  convert this using 2 with z
  rw [HexMvPolyTheory.eval₂_toMvPolynomial]
  exact (evalPoly_ofFn (arity_of_mem_requiredProjection hl) z).symm

/-- **A required singleton.** The checked identities make the Collins projection of a required
singleton sign-invariant on the base. -/
theorem requiredProjection_signInvariant_single (hgood : PathGood path k) {req : List Cert.Prod}
    (h : ((Covering.requiredProjection k fam fams).length == req.length &&
      ((Covering.requiredProjection k fam fams).zip req).all fun ((q, pr) : KPoly × Cert.Prod) ↦
        pr.check path k q) = true)
    {q : ℕ} {f : KPoly} (hF : [q] ∈ fams) (hf : fam[q]? = some f) :
    ∀ p ∈ ([f].map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) (pathSet path k) := by
  have key := signInvariant_collinsProjection_of_scaled lawfulDet_detSquare
    ([f].map fun f ↦ MvPoly.rename Mono.lex (Cert.toFront k)
      (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
    (pathSet path k) ((Covering.requiredProjection k fam fams).map
      fun l ↦ (MvPoly.Kernel.denote l : RealFormula.Poly k))
    (fun a ha ↦ ?_) (requiredProjection_stored hgood h)
  · intro p hp
    apply key
    convert hp using 3
    rw [List.map_map]
    rfl
  · rw [List.map_map] at ha
    rcases mem_projection (fam := [f]) ha with h0 | hmem
    · exact .inl h0
    · exact stored_of_toList (.inl rfl) (.inr (mem_requiredProjection_single hF hf hmem))

/-- **A required pair.** The checked identities make the Collins projection of a required pair
whose singletons are required sign-invariant on the base. -/
theorem requiredProjection_signInvariant_pair (hgood : PathGood path k) {req : List Cert.Prod}
    (h : ((Covering.requiredProjection k fam fams).length == req.length &&
      ((Covering.requiredProjection k fam fams).zip req).all fun ((q, pr) : KPoly × Cert.Prod) ↦
        pr.check path k q) = true)
    {q d : ℕ} {f g : KPoly} (hF : [q, d] ∈ fams) (hq : [q] ∈ fams) (hd : [d] ∈ fams)
    (hf : fam[q]? = some f) (hg : fam[d]? = some g) :
    ∀ p ∈ ([f, g].map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) (pathSet path k) := by
  have key := signInvariant_collinsProjection_of_scaled lawfulDet_detSquare
    ([f, g].map fun f ↦ MvPoly.rename Mono.lex (Cert.toFront k)
      (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
    (pathSet path k) ((Covering.requiredProjection k fam fams).map
      fun l ↦ (MvPoly.Kernel.denote l : RealFormula.Poly k))
    (fun a ha ↦ ?_) (requiredProjection_stored hgood h)
  · intro p hp
    apply key
    convert hp using 3
    rw [List.map_map]
    rfl
  · rw [List.map_map] at ha
    rcases mem_collinsProjectionWith_pair lawfulDet_detSquare ha with
      ⟨b, hb, hab⟩ | ⟨b, hb, hab⟩ | ⟨r, hr, s, hs, b, hb, hab⟩
    · rcases mem_projection (fam := [f]) hb with h0 | hmem
      · exact stored_of_toList hab (.inl h0)
      · exact stored_of_toList hab (.inr (mem_requiredProjection_single hq hf hmem))
    · rcases mem_projection (fam := [g]) hb with h0 | hmem
      · exact stored_of_toList hab (.inl h0)
      · exact stored_of_toList hab (.inr (mem_requiredProjection_single hd hg hmem))
    · rcases mem_cross hr hs hb with h0 | hmem
      · exact stored_of_toList hab (.inl h0)
      · exact stored_of_toList hab (.inr (mem_requiredProjection_pair hF hf hg hmem))

end Required

end HexCoveringsTheory
