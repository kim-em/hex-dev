/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Final.Order
public import HexGroebnerTheory.Reduced

@[expose] public section

/-! The reduced Gröbner basis assembled by final interreduction.

`Built T g r y` says `y` is the monic normalization of the leading term of `g`
followed by the full reduction `r` of the tail of `g`; `built_of_monic` proves
it for a successful `Polynomial.monic` of `prependLead`. `reduced_basis` is the
mathematical core of finalization: if the basis `B` is a Gröbner basis of `I`,
`minimal` keeps one member for each minimal leading monomial of `B`, and each
member of `minimal` is rebuilt from its leading term and a full reduction of
its tail, then the rebuilt members form a reduced Gröbner basis of `I`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner Solve Rows

variable {context : Context}

/-- `y` is the monic normalization of the leading term of `g` followed by `r`. -/
structure Built (context : Context) (T : MonomialTable) (g : BasisElement)
    (r : Hex.Groebner.Polynomial) (y : BasisElement) : Prop where
  canonical : Canonical context T y.polynomial
  size : y.polynomial.size = r.size + 1
  lead : y.polynomial.monomial 0 = g.polynomial.monomial 0
  terms : ∀ i < y.polynomial.size, y.polynomial.monomial i = g.polynomial.monomial 0 ∨
    ∃ j < r.size, y.polynomial.monomial i = r.monomial j
  denote : ∃ u : K context.field, u ≠ 0 ∧ denotePoly context T y.polynomial =
    u • (MvPolynomial.monomial (mono T context.variables (g.polynomial.monomial 0))
      ((g.polynomial.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) +
      denotePoly context T r)
  monic : (order context).leadingCoeff (denotePoly context T y.polynomial) = 1

/-- Every term of a full reduction of the tail of `g` lies below the leading
monomial of `g`. -/
theorem Remainder.below {T : MonomialTable} (hT : T.arity = context.variables)
    {basis : Array BasisElement} {g : BasisElement} {r : Hex.Groebner.Polynomial}
    (hg : Canonical context T g.polynomial)
    (h : Remainder context T basis (extractTail context.field g.polynomial) r) :
    ∀ j < r.size, (order context).toSyn (mono T context.variables (r.monomial j)) <
      (order context).toSyn (mono T context.variables (g.polynomial.monomial 0)) := by
  intro j hj
  have hμ : mono T context.variables (r.monomial j) ∈ (denotePoly context T r).support := by
    rw [h.canonical.denote_support hT]
    exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨hpos, hle⟩ := h.bound _ hμ
  exact lt_of_le_of_lt hle (extractTail_bound hT hg hpos)

/-- A successful `monic` of the leading term of `g` followed by a full reduction
`r` of its tail is `Built`. -/
theorem built_of_monic {limits : Limits} {T : MonomialTable}
    (hT : TableValid T context.variables) {basis : Array BasisElement} {g : BasisElement}
    {r y : Hex.Groebner.Polynomial} {sugar : Nat}
    (hg : Canonical context T g.polynomial) (hg0 : 0 < g.polynomial.size)
    (hr : Remainder context T basis (extractTail context.field g.polynomial) r) {s s' : Workspace}
    (h : (Hex.Groebner.Polynomial.monic context limits (prependLead context.field g.polynomial r)).run s =
      (.ok y, s')) :
    Built context T g r ⟨y, sugar⟩ ∧ Frame s s' := by
  have hTa := hT.arity
  have hJ := prependLead_canonical hT hg hg0 hr.canonical (hr.below hTa hg)
  obtain ⟨hN, hf⟩ := monic_ok context limits hTa hJ h
  obtain ⟨hc, hsz, ⟨u, hu, hd⟩, hlc⟩ := hN.denote hTa
  obtain ⟨-, hsm, hm0, -, -⟩ := prependLead_spec hT hg hg0 hr.canonical
  obtain ⟨_, _, _, hsc⟩ := hN.scaled
  refine ⟨⟨hc, by rw [hsz, hsm], by rw [hsc.monomial, hm0], fun i hi => ?_, ⟨u, hu, ?_⟩,
    hlc (by rw [hsz, hsm]; omega)⟩, hf⟩
  · rw [hsc.monomial]
    exact prependLead_monomial hT hg hg0 hr.canonical (by rw [← hsz]; exact hi)
  · rw [hd, prependLead_denote hT hg hg0 hr.canonical]

/-- The degree of a `Built` member is the leading monomial of its source. -/
theorem Built.degree {T : MonomialTable} (hT : T.arity = context.variables) {g : BasisElement}
    {r : Hex.Groebner.Polynomial} {y : BasisElement} (h : Built context T g r y) :
    (order context).degree (denotePoly context T y.polynomial) =
      mono T context.variables (g.polynomial.monomial 0) := by
  rw [h.canonical.degree hT (by rw [h.size]; omega), h.lead]

/-- The support of a `Built` member: the leading monomial of its source and the
support of the reduced tail. -/
theorem Built.support {T : MonomialTable} (hT : T.arity = context.variables) {g : BasisElement}
    {r : Hex.Groebner.Polynomial} {y : BasisElement} (h : Built context T g r y)
    (hr : Canonical context T r) {c : Fin context.variables →₀ ℕ}
    (hc : c ∈ (denotePoly context T y.polynomial).support) :
    c = mono T context.variables (g.polynomial.monomial 0) ∨ c ∈ (denotePoly context T r).support := by
  rw [h.canonical.denote_support hT, Finset.mem_image] at hc
  obtain ⟨i, -, rfl⟩ := hc
  rcases h.terms i i.isLt with he | ⟨j, hj, he⟩
  · exact .inl (by rw [he])
  · refine .inr ?_
    rw [hr.denote_support hT, he]
    exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

/-- **Final interreduction, mathematically.** From a Gröbner basis `B` of `I`,
a subfamily `minimal` covering the leading monomials of `B` with pairwise
incomparable leading monomials, and, for each member of `minimal`, a monic
member rebuilt from its leading term and a full reduction of its tail by
`minimal`, the rebuilt members form a reduced Gröbner basis of `I`. -/
theorem reduced_basis {T : MonomialTable} (hT : TableValid T context.variables)
    {B minimal tails reduced : Array BasisElement}
    {I : Ideal (MvPolynomial (Fin context.variables) (K context.field))}
    (hB : ∀ g ∈ B, Canonical context T g.polynomial ∧ 0 < g.polynomial.size)
    (hG : IsGroebnerBasis (order context) {x | x ∈ denotes context T B} I)
    (hsub : ∀ g ∈ minimal, g ∈ B)
    (hcover : ∀ g ∈ B, ∃ m ∈ minimal, mono T context.variables (m.polynomial.monomial 0) ≤
      mono T context.variables (g.polynomial.monomial 0))
    (hinc : minimal.toList.Pairwise fun a b =>
      ¬ mono T context.variables (a.polynomial.monomial 0) ≤
          mono T context.variables (b.polynomial.monomial 0) ∧
      ¬ mono T context.variables (b.polynomial.monomial 0) ≤
          mono T context.variables (a.polynomial.monomial 0))
    (htsize : tails.size = minimal.size)
    (htails : ∀ i (hi : i < tails.size), Remainder context T minimal
      (extractTail context.field (minimal[i]'(htsize ▸ hi)).polynomial) tails[i].polynomial)
    (hrsize : reduced.size = minimal.size)
    (hred : ∀ i (hi : i < reduced.size), Built context T (minimal[i]'(hrsize ▸ hi))
      (tails[i]'(htsize ▸ hrsize ▸ hi)).polynomial reduced[i]) :
    IsGroebnerBasis (order context) {x | x ∈ denotes context T reduced} I ∧
      IsReduced (order context) {x | x ∈ denotes context T reduced} := by
  have hTa := hT.arity
  have hmin : ∀ g ∈ minimal, Canonical context T g.polynomial ∧ 0 < g.polynomial.size :=
    fun g hg => hB g (hsub g hg)
  have hBI : ∀ g ∈ B, denotePoly context T g.polynomial ∈ I := fun g hg =>
    hG.1 (by simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff]; exact ⟨g, hg, rfl⟩)
  have hspan : Ideal.span {x | x ∈ denotes context T minimal} ≤ I := by
    rw [Ideal.span_le]
    intro x hx
    simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact hBI g (hsub g hg)
  have hmem : ∀ q, q ∈ {x | x ∈ denotes context T reduced} ↔
      ∃ i, ∃ hi : i < reduced.size, q = denotePoly context T reduced[i].polynomial := by
    intro q
    simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hy
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, Array.getElem_mem hi, rfl⟩
  have hdeg : ∀ g ∈ B, (order context).degree (denotePoly context T g.polynomial) =
      mono T context.variables (g.polynomial.monomial 0) := fun g hg =>
    (hB g hg).1.degree hTa (hB g hg).2
  have hne : ∀ i (hi : i < reduced.size), denotePoly context T reduced[i].polynomial ≠ 0 := by
    intro i hi hz
    have := ((hred i hi).canonical.size_eq_zero hTa).mpr hz
    rw [(hred i hi).size] at this; omega
  refine ⟨⟨fun q hq => ?_, fun f hf hf0 => ?_⟩, fun q hq => ?_⟩
  · -- Each rebuilt member is a nonzero multiple of its source minus a member of the ideal.
    obtain ⟨i, hi, rfl⟩ := (hmem q).mp hq
    have hi' : i < minimal.size := hrsize ▸ hi
    have hg := Array.getElem_mem hi'
    obtain ⟨u, -, hd⟩ := (hred i hi).denote
    have hc := extractTail_denote hTa (hmin _ hg).2 (p := minimal[i].polynomial)
    have ht := (htails i (htsize ▸ hi')).ideal
    rw [hd]
    have : MvPolynomial.monomial (mono T context.variables (minimal[i].polynomial.monomial 0))
        ((minimal[i].polynomial.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) +
        denotePoly context T tails[i].polynomial =
        denotePoly context T minimal[i].polynomial -
          (denotePoly context T (extractTail context.field minimal[i].polynomial) -
            denotePoly context T tails[i].polynomial) := by
      rw [hc]; ring
    rw [this]
    exact I.smul_of_tower_mem u (I.sub_mem (hBI _ (hsub _ hg)) (hspan ht))
  · obtain ⟨b, hb, hb0, hble⟩ := hG.2 f hf hf0
    simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff] at hb
    obtain ⟨g, hgB, rfl⟩ := hb
    obtain ⟨m, hm, hmle⟩ := hcover g hgB
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hm
    have hi : i < reduced.size := hrsize ▸ hi'
    refine ⟨_, (hmem _).mpr ⟨i, hi, rfl⟩, hne i hi, ?_⟩
    rw [(hred i hi).degree hTa]
    exact le_trans hmle (hdeg g hgB ▸ hble)
  · obtain ⟨i, hi, rfl⟩ := (hmem q).mp hq
    have hi' : i < minimal.size := hrsize ▸ hi
    have hR := htails i (htsize ▸ hi')
    refine ⟨hne i hi, (hred i hi).monic, fun c hc h hh hle => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hmem h).mp hh
    have hj' : j < minimal.size := hrsize ▸ hj
    rw [(hred j hj).degree hTa] at hle
    have hdj := (hmin _ (Array.getElem_mem hj')).1.degree hTa (hmin _ (Array.getElem_mem hj')).2
    rcases (hred i hi).support hTa hR.canonical hc with rfl | hct
    · -- `c` is the leading monomial of `minimal[i]`, so `i = j` by incomparability.
      have hij : j = i := by
        by_contra hij
        rcases Nat.lt_or_gt_of_ne hij with h1 | h1
        · exact (List.pairwise_iff_getElem.mp hinc j i (by simpa using hj') (by simpa using hi') h1).1
            (by simpa using hle)
        · exact (List.pairwise_iff_getElem.mp hinc i j (by simpa using hi') (by simpa using hj') h1).2
            (by simpa using hle)
      subst hij
      exact ⟨rfl, ((hred j hj).degree hTa).symm⟩
    · exact absurd (hdj ▸ hle) (hR.irreducible c hct _ (Array.getElem_mem hj')
        (hmin _ (Array.getElem_mem hj')).2)

end HexGroebnerTheory.Refines.Final
