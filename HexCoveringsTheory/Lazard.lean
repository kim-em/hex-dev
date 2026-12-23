/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.McCallum
public import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Lifting

/-!
# Lazard lifting

What `Hex.CAD.Cert.lzProjection` accepts, and Lazard's lifting over a set on which the checked
projection members have constant Lazard valuation.

* `ValConst`: constant Lazard valuation on a set, in the order `x₀, x₁, …` of the coordinates.
  It passes through product witnesses (`valConst_of_check`) and gives sign-invariance on a
  preconnected set (`ValConst.signInvariant`).
* `LzSpec`, `lzSpec_of`: what `Hex.CAD.Cert.lzProjection` accepts. Besides the basis checks
  shared with McCallum's projection (`BasisSpec`), the leading and trailing coefficients of every
  member are projection members.
* `LzSpec.valConst_lazardProjection`: every member of Tau Ceti's Lazard projection of the basis
  has constant Lazard valuation where the checked projection members do. Contents are `1`,
  `Res(f, f′) = ±lc(f) · disc(f)` with `lc(f) ≠ 0`, a linear member's discriminant is `1`, and
  swapped pairs differ by a sign.
* `LzSpec.nonempty_lazardDelineation`: over a preconnected analytic submanifold on which the
  checked projection members have constant Lazard valuation, the family, indexed by list
  position, has a Lazard delineation (`nonempty_lazardDelineation_of_lazardProjection`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCoveringsTheory.LazardDelineation

variable {n : ℕ} {ι ι' : Type*} {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}

/-- A family with the same members as `F`, apart from zero ones, has the Lazard delineation of
`F`. This reindexes a Lazard delineation of a `Finset` family by list positions. -/
noncomputable def ofMembers (D : LazardDelineation F S) (G : ι' → MvPolynomial (Fin (n + 1)) ℝ)
    (hG : ∀ k, G k = 0 ∨ ∃ i, G k = F i) (hF : ∀ i, ∃ k, G k = F i) : LazardDelineation G S :=
  open Classical in
  { nonempty := D.nonempty
    count := D.count
    root := D.root
    continuous_root := D.continuous_root
    strictMono_root := D.strictMono_root
    exponent := fun k ↦ if h : ∃ i, G k = F i then D.exponent h.choose else 0
    lazardExponent_eq := fun k x ↦ by
      split
      · rename_i h
        have e := D.lazardExponent_eq h.choose x
        rwa [← h.choose_spec] at e
      · rcases hG k with h' | h'
        · simp [h']
        · contradiction
    multiplicity := fun k i ↦ if h : ∃ j, G k = F j then D.multiplicity h.choose i else 0
    rootMultiplicity_root := fun k i x ↦ by
      split
      · rename_i h
        have e := D.rootMultiplicity_root h.choose i x
        rwa [← h.choose_spec] at e
      · rcases hG k with h' | h'
        · simp [h']
        · contradiction
    exists_root_eq := fun k x hk t ht ↦ by
      rcases hG k with h | ⟨j, h⟩
      · exact absurd h hk
      · rw [h] at hk ht
        exact D.exists_root_eq j x hk t ht
    exists_multiplicity_pos := fun i ↦ by
      obtain ⟨j, hj⟩ := D.exists_multiplicity_pos i
      obtain ⟨k, hk⟩ := hF j
      have h : ∃ j, G k = F j := ⟨j, hk⟩
      refine ⟨k, ?_⟩
      obtain ⟨x, hx⟩ := D.nonempty
      have e : F h.choose = F j := h.choose_spec.symm.trans hk
      rw [dite_eq_left h, ← D.rootMultiplicity_root _ i ⟨x, hx⟩, e, D.rootMultiplicity_root]
      exact hj }

end HexCoveringsTheory.LazardDelineation

namespace HexCoveringsTheory

variable {k : ℕ}

/-! ## Constant Lazard valuation -/

/-- `p` has constant Lazard valuation on `S`. -/
def ValConst (S : Set (Fin k → ℝ)) (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, p.lazardValuation x = p.lazardValuation y

variable {S : Set (Fin k → ℝ)} {p q : MvPolynomial (Fin k) ℝ}

/-- The Lazard valuation is additive under multiplication, so a product of polynomials of constant
Lazard valuation on `S` has constant Lazard valuation on `S`. -/
theorem ValConst.mul (hp : ValConst S p) (hq : ValConst S q) : ValConst S (p * q) :=
  fun x hx y hy ↦ by
    rw [MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_mul, hp x hx y hy,
      hq x hx y hy]

/-- The Lazard valuation of `p ^ n` at each point is `n` times that of `p`, so it is constant on `S`
whenever the Lazard valuation of `p` is. -/
theorem ValConst.pow (hp : ValConst S p) (n : ℕ) : ValConst S (p ^ n) :=
  fun x hx y hy ↦ by
    rw [MvPolynomial.lazardValuation_pow, MvPolynomial.lazardValuation_pow, hp x hx y hy]

/-- A constant polynomial has constant Lazard valuation on every set: `0` everywhere if it is
nonzero, `⊤` everywhere if it is zero. -/
theorem valConst_C (c : ℝ) : ValConst S (MvPolynomial.C c) := by
  intro x _ y _
  by_cases hc : c = 0
  · simp [hc, MvPolynomial.lazardValuation_zero]
  · rw [MvPolynomial.lazardValuation_C_of_ne_zero hc, MvPolynomial.lazardValuation_C_of_ne_zero hc]

/-- The polynomial `1` has Lazard valuation `0` at every point, so its valuation is constant. -/
theorem valConst_one : ValConst S 1 := by
  simpa using valConst_C (S := S) 1

/-- The valuation of `p` is constant where those of `q` and `q * p` are, when `q ≠ 0`. -/
theorem ValConst.of_mul_left (hq0 : q ≠ 0) (hq : ValConst S q) (h : ValConst S (q * p)) :
    ValConst S p := by
  intro x hx y hy
  have e := h x hx y hy
  rw [MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_mul, hq x hx y hy] at e
  have htop : q.lazardValuation y ≠ ⊤ := fun h ↦
    hq0 (MvPolynomial.lazardValuation_eq_top_iff.1 h)
  exact WithTop.add_left_cancel htop e

private theorem ValConst.of_C_mul {c : ℝ} (hc : c ≠ 0) (h : ValConst S (MvPolynomial.C c * p)) :
    ValConst S p :=
  ValConst.of_mul_left (MvPolynomial.C_ne_zero.2 hc) (valConst_C c) h

/-- Associated polynomials differ by a nonzero constant factor, so constant Lazard valuation passes
from `q` to `p`. -/
theorem ValConst.of_associated (h : Associated p q) (hq : ValConst S q) : ValConst S p := by
  obtain ⟨u, rfl⟩ := h.symm
  obtain ⟨c, hc, hu⟩ : ∃ c : ℝ, c ≠ 0 ∧ (u : MvPolynomial (Fin k) ℝ) = MvPolynomial.C c := by
    obtain ⟨c, hc, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    exact ⟨c, hc.ne_zero, e⟩
  rw [hu]
  exact hq.mul (valConst_C c)

/-- If every factor `kpoly k f` of the list `fs` has constant Lazard valuation on `S`, so does the
product `∏ (kpoly k f) ^ e` over `(f, e) ∈ fs`, the shape of a checked product witness. -/
private theorem valConst_prod {fs : List (KPoly × ℕ)} (h : ∀ x ∈ fs, ValConst S (kpoly k x.1)) :
    ValConst S (fs.map fun x ↦ kpoly k x.1 ^ x.2).prod := by
  induction fs with
  | nil => simpa using valConst_one
  | cons x fs ih =>
    rw [List.map_cons, List.prod_cons]
    exact ((h x (List.mem_cons_self ..)).pow _).mul (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- **Valuation through a product witness.** A term list with a checked product witness over path
factors of constant Lazard valuation has constant Lazard valuation. -/
theorem valConst_of_check {path : Cert.Path} {q : KPoly} {pr : Cert.Prod}
    (h : pr.check path k q = true) (hpath : ∀ l ∈ path, ∀ f ∈ l.family, ∀ t ∈ f, t.1.length ≤ k)
    (hq : Arity k q) (hval : ∀ x, IsFactor path x → ValConst S (kpoly k x.1)) :
    ValConst S (kpoly k q) := by
  obtain ⟨hc, -, fs, hfs, hid⟩ := Prod.check_sound h hpath hq
  have hfar (x : KPoly × ℕ) (hx : x ∈ fs) : ∀ t ∈ x.1, t.1.length ≤ k := by
    obtain ⟨l, hl, hf⟩ := (hfs x hx).mem
    exact hpath l hl x.1 hf
  have e : MvPolynomial.C (pr.c : ℝ) * kpoly k q =
      MvPolynomial.C (pr.d : ℝ) * (fs.map fun x ↦ kpoly k x.1 ^ x.2).prod := by
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
    rw [eval_kpoly (fun t ht ↦ (hq t ht).le) z, hid _ List.length_ofFn]
    congr 2
    refine List.map_congr_left fun x hx ↦ ?_
    simp only [Function.comp_apply, map_pow, eval_kpoly (hfar x hx) z]
  refine ValConst.of_C_mul (Int.cast_ne_zero.2 hc) ?_
  rw [e]
  exact (valConst_C _).mul (valConst_prod fun x hx ↦ hval x (hfs x hx))

/-- **Signs from valuations.** A polynomial of constant Lazard valuation on a preconnected set
vanishes everywhere or nowhere on it, so it is sign-invariant there. -/
theorem ValConst.signInvariant (hS : IsPreconnected S) (hp : ValConst S p) :
    SignInvariant (fun x ↦ MvPolynomial.eval x p) S :=
  hS.signInvariant_of_eq_zero_iff (MvPolynomial.continuous_eval p).continuousOn
    fun x hx y hy ↦ by
      rw [← MvPolynomial.lazardValuation_pos_iff, ← MvPolynomial.lazardValuation_pos_iff,
        hp x hx y hy]

/-- Reading a polynomial in one more coordinate appends a zero to its Lazard valuation. -/
theorem lazardValuation_rename_castSucc (p : MvPolynomial (Fin k) ℝ) (ρ : Fin (k + 1) → ℝ) :
    (MvPolynomial.rename Fin.castSucc p).lazardValuation ρ =
      (p.lazardValuation (Fin.init ρ)).map
        fun v ↦ toLex (Finsupp.mapDomain Fin.castSucc (ofLex v)) :=
  MvPolynomial.lazardValuation_rename Fin.strictMono_castSucc p ρ

/-! ## What `lzProjection` accepts -/

/-- What the checked Lazard projection `qs` of a level family `fam` provides: besides the basis
checks, the leading and trailing coefficients of every member are projection members. -/
structure LzSpec (k : ℕ) (fam qs : List KPoly) : Prop extends BasisSpec k fam qs where
  /-- The leading coefficient in the main variable of every member is the real polynomial of a
  projection member. -/
  lead : ∀ f ∈ fam, ∃ q ∈ qs, kpoly k q = (rmember k f).leadingCoeff
  /-- The trailing coefficient in the main variable (its lowest nonzero coefficient) of every member
  is the real polynomial of a projection member. -/
  trail : ∀ f ∈ fam, ∃ q ∈ qs, kpoly k q = (rmember k f).trailingCoeff

/-- The `i`-th entry of the full coefficient list `Chain.coeffLists (view k f)` of the checker
denotes the `i`-th coefficient of the real member `rmember k f` in its main variable. -/
private theorem kpoly_getElem_coeffLists {f : KPoly} {i : ℕ}
    (hi : i < (Chain.coeffLists (view k f)).length) :
    kpoly k (Chain.coeffLists (view k f))[i] = (rmember k f).coeff i := by
  have hi' : i < (view k f).coeffs.size := by simpa [Chain.coeffLists] using hi
  have e : (Chain.coeffLists (view k f))[i] = MvPoly.Kernel.toList ((view k f).coeff i) := by
    simp [Chain.coeffLists, DensePoly.coeff, Array.getD, hi']
  rw [e, kpoly_toList, coeff_rmember]

/-- At each index of the full coefficient list `Chain.coeffLists (view k f)`, the term list is empty
exactly when the corresponding coefficient of the real member is zero. -/
private theorem isEmpty_getElem_coeffLists {f : KPoly} {i : ℕ}
    (hi : i < (Chain.coeffLists (view k f)).length) :
    (Chain.coeffLists (view k f))[i].isEmpty = true ↔ (rmember k f).coeff i = 0 := by
  rw [← kpoly_getElem_coeffLists hi, List.isEmpty_iff]
  refine ⟨fun h ↦ by
    rw [h, show ([] : KPoly) = MvPoly.Kernel.toList (0 : RealFormula.Poly k) from rfl,
      kpoly_toList, map_zero], fun h ↦ ?_⟩
  by_contra hne
  exact (mem_coeffLists (f := f) (q := (Chain.coeffLists (view k f))[i])
    (List.mem_filter.2 ⟨List.getElem_mem hi, by simpa using hne⟩)).2.1 h

/-- If the `i`-th coefficient of the real member `rmember k f` is nonzero, the checker's `i`-th
coefficient term list is nonempty, so it survives the filter that forms `coeffLists k f`. -/
private theorem not_isEmpty_getElem_coeffLists {f : KPoly} {i : ℕ}
    (hi : i < (Chain.coeffLists (view k f)).length) (h : (rmember k f).coeff i ≠ 0) :
    (!(Chain.coeffLists (view k f))[i].isEmpty) = true := by
  cases he : (Chain.coeffLists (view k f))[i].isEmpty
  · rfl
  · exact absurd ((isEmpty_getElem_coeffLists hi).1 he) h

/-- If the checker's dense view of `f` has positive degree in the main variable, its full
coefficient list has one entry per coefficient of the real member: its length is
`(rmember k f).natDegree + 1`. -/
private theorem length_coeffLists_rmember {f : KPoly} (hpos : 0 < (view k f).natDegree) :
    (Chain.coeffLists (view k f)).length = (rmember k f).natDegree + 1 := by
  rw [Chain.length_coeffLists, natDegree_rmember]
  rw [DensePoly.natDegree_eq_size_sub_one] at *
  omega

/-- If the checker's dense view of `f` has positive degree in the main variable, the real member
`rmember k f` is nonzero. -/
private theorem rmember_ne_zero {f : KPoly} (hpos : 0 < (view k f).natDegree) : rmember k f ≠ 0 :=
  fun h ↦ by
    have : (rmember k f).natDegree = 0 := by simp [h]
    rw [natDegree_rmember] at this
    omega

/-- The first entry of the nonzero coefficient lists is the trailing coefficient. -/
private theorem trailingCoeff_mem_coeffLists {f : KPoly} (hpos : 0 < (view k f).natDegree) :
    ∃ q ∈ (coeffLists k f).head?.toList, kpoly k q = (rmember k f).trailingCoeff := by
  have hlen := length_coeffLists_rmember (k := k) hpos
  have hi : (rmember k f).natTrailingDegree < (Chain.coeffLists (view k f)).length := by
    rw [hlen]
    exact Nat.lt_succ_of_le (natTrailingDegree_le_natDegree _)
  have hne : (rmember k f).coeff (rmember k f).natTrailingDegree ≠ 0 :=
    trailingCoeff_ne_zero.2 (rmember_ne_zero hpos)
  refine ⟨_, ?_, by rw [kpoly_getElem_coeffLists hi]; rfl⟩
  rw [Option.mem_toList, coeffLists, List.head?_filter, List.find?_eq_some_iff_getElem]
  refine ⟨not_isEmpty_getElem_coeffLists hi hne, _, hi, rfl, fun j hj ↦ ?_⟩
  have hj0 : (rmember k f).coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree hj
  simpa using (isEmpty_getElem_coeffLists (k := k) (by omega)).2 hj0

/-- The last entry of the nonzero coefficient lists is the leading coefficient. -/
private theorem leadingCoeff_mem_coeffLists {f : KPoly} (hpos : 0 < (view k f).natDegree) :
    ∃ q ∈ (coeffLists k f).getLast?.toList, kpoly k q = (rmember k f).leadingCoeff := by
  have hlen := length_coeffLists_rmember (k := k) hpos
  have hm : (rmember k f).natDegree < (Chain.coeffLists (view k f)).length := by omega
  have hne : (rmember k f).coeff (rmember k f).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.2 (rmember_ne_zero hpos)
  refine ⟨_, ?_, by rw [kpoly_getElem_coeffLists hm]; rfl⟩
  have hL : ∀ L : List KPoly, (hm : (rmember k f).natDegree < L.length) →
      L.length = (rmember k f).natDegree + 1 →
      L = L.take (rmember k f).natDegree ++ [L[(rmember k f).natDegree]] := by
    intro L hm hlen
    conv_lhs => rw [← List.take_append_drop (rmember k f).natDegree L]
    rw [List.drop_eq_getElem_cons hm, List.drop_eq_nil_of_le (by omega)]
  have hx := not_isEmpty_getElem_coeffLists hm hne
  rw [Option.mem_toList, coeffLists]
  generalize Chain.coeffLists (view k f) = L at hm hlen hx ⊢
  conv_lhs => rw [hL L hm hlen]
  rw [List.filter_append, List.filter_singleton]
  simp [hx]

/-- **Soundness of `lzProjection`.** If `Hex.CAD.Cert.lzProjection k fam` returns `qs`, then `qs`
passes the basis checks (`BasisSpec`) and contains term lists for the leading and trailing
coefficients, in the main variable, of every member of `fam`. -/
theorem lzSpec_of {fam qs : List KPoly} (h : Hex.CAD.Cert.lzProjection k fam = some qs) :
    LzSpec k fam qs := by
  unfold Hex.CAD.Cert.lzProjection at h
  obtain ⟨rs, rfl, hall, harg, hrs⟩ := exists_of_projection (G := fun cs rs ↦
    ((cs.flatMap fun c ↦ (c.filter (!·.isEmpty)).head?.toList ++
      (c.filter (!·.isEmpty)).getLast?.toList) ++ rs).eraseDups) h
  set cs := (fam.map (view k)).map Chain.coeffLists
  set ends := cs.flatMap fun c ↦
    let c := c.filter (!·.isEmpty); c.head?.toList ++ c.getLast?.toList
  have hend {f : KPoly} (hf : f ∈ fam) {q : KPoly}
      (hq : q ∈ (coeffLists k f).head?.toList ++ (coeffLists k f).getLast?.toList) :
      q ∈ (ends ++ rs).eraseDups :=
    List.mem_eraseDups.2 (List.mem_append_left _
      (List.mem_flatMap.2 ⟨Chain.coeffLists (view k f),
        List.mem_map.2 ⟨view k f, List.mem_map.2 ⟨f, hf, rfl⟩, rfl⟩, hq⟩))
  refine ⟨basisSpec_of (fun q hq ↦ ?_) hall fun fg hfg ↦
      ⟨(harg fg hfg).1, List.mem_eraseDups.2 (List.mem_append_right _ (harg fg hfg).2)⟩,
    fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · rw [List.mem_eraseDups, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
      simp only [cs, List.mem_map] at hc
      obtain ⟨v, -, rfl⟩ := hc
      have hmem : q ∈ Chain.coeffLists v := by
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_of_mem_filter (List.mem_of_mem_head? (Option.mem_toList.1 hq))
        · exact List.mem_of_mem_filter (List.mem_of_mem_getLast? (Option.mem_toList.1 hq))
      exact (Chain.canonical_coeffLists hmem).1
    · exact hrs q hq
  · obtain ⟨q, hq, e⟩ := leadingCoeff_mem_coeffLists (hall f hf).1
    exact ⟨q, hend hf (List.mem_append_right _ hq), e⟩
  · obtain ⟨q, hq, e⟩ := trailingCoeff_mem_coeffLists (hall f hf).1
    exact ⟨q, hend hf (List.mem_append_left _ hq), e⟩

variable {fam qs : List KPoly}

/-- If every checked projection member has constant Lazard valuation on `S`, then so does the
discriminant of every member. A linear member has discriminant `1`; in degree at least two,
`Res(f, f′) = ±lc(f) · disc(f)`, and the nonzero leading coefficient `lc(f)` has constant Lazard
valuation, so it cancels. -/
private theorem LzSpec.valConst_discr (hs : LzSpec k fam qs)
    (hval : ∀ q ∈ qs, ValConst S (kpoly k q)) {f : KPoly} (hf : f ∈ fam) :
    ValConst S (rmember k f).discr := by
  set b := rmember k f
  have hd : 0 < b.natDegree := hs.natDegree_pos hf
  rcases Nat.lt_or_ge b.natDegree 2 with h1 | h2
  · rw [discr_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 (by omega))]
    exact valConst_one
  · have hR : ValConst S (resultant b (derivative b)) := by
      rw [resultant_derivative_rmember]
      exact hval _ (hs.discr f hf (by rw [← natDegree_rmember]; exact h2)).2
    have e := resultant_deriv (f := b) (natDegree_pos_iff_degree_pos.1 hd)
    rw [← natDegree_derivative] at e
    rw [e, mul_assoc] at hR
    have hlc0 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hd)
    obtain ⟨q, hq, hql⟩ := hs.lead f hf
    refine ValConst.of_mul_left hlc0 (hql ▸ hval q hq) (ValConst.of_associated ?_ hR)
    exact (associated_unit_mul_left _ _ (isUnit_neg_one.pow _)).symm

/-- If every checked projection member has constant Lazard valuation on `S`, then so does the
resultant of the members at any two distinct list indices: for `i < j` it is represented by a
projection member, and reversing the arguments multiplies it by a sign. -/
private theorem LzSpec.valConst_resultant (hs : LzSpec k fam qs)
    (hval : ∀ q ∈ qs, ValConst S (kpoly k q)) {i j : ℕ} (hi : i < fam.length)
    (hj : j < fam.length) (hij : i ≠ j) :
    ValConst S (resultant (rmember k fam[i]) (rmember k fam[j])) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [resultant_rmember]
    exact hval _ (hs.pair i j h hj).2
  · rw [resultant_comm]
    refine ValConst.of_associated (associated_unit_mul_left _ _ (isUnit_neg_one.pow _)) ?_
    rw [resultant_rmember]
    exact hval _ (hs.pair j i h hi).2

/-- Every element of Tau Ceti's Lazard projection of `mcBasis k fam` has constant Lazard valuation
on `S` when every checked projection member does: contents are `1`, and leading and trailing
coefficients, discriminants and pairwise resultants are covered by the checks. -/
theorem LzSpec.valConst_lazardProjection [NormalizedGCDMonoid (MvPolynomial (Fin k) ℝ)]
    (hs : LzSpec k fam qs) (hval : ∀ q ∈ qs, ValConst S (kpoly k q)) :
    ∀ q ∈ (mcBasis k fam).lazardProjection (mcBasis k fam), ValConst S q := by
  intro q hq
  rcases Finset.mem_lazardProjection.1 hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ |
    ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    rw [isPrimitive_iff_content_eq_one.1 (hs.isPrimitive (List.getElem_mem hi))]
    exact valConst_one
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    obtain ⟨q, hq, hql⟩ := hs.lead _ (List.getElem_mem hi)
    exact hql ▸ hval q hq
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    obtain ⟨q, hq, hql⟩ := hs.trail _ (List.getElem_mem hi)
    exact hql ▸ hval q hq
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    exact hs.valConst_discr hval (List.getElem_mem hi)
  · obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    obtain ⟨j, hj, rfl⟩ := mem_mcBasis.1 hb'
    exact hs.valConst_resultant hval hi hj (by rintro rfl; exact hne rfl)

/-! ## Lazard lifting -/

/-- A level member in Tau Ceti's Lazard form, its main variable last, is the term list read in
`k + 1` variables. -/
private theorem rename_optionEquivLeft_rmember {f : KPoly} (hf : ∀ u ∈ f, u.1.length = k + 1) :
    MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin k)).symm (rmember k f)) = kpoly (k + 1) f := by
  have e : (MvPolynomial.optionEquivLeft ℝ (Fin k)).symm (rmember k f) =
      MvPolynomial.rename (_root_.finSuccEquiv k)
        ((MvPolynomial.finSuccEquiv ℝ k).symm (rmember k f)) := by
    apply (MvPolynomial.optionEquivLeft ℝ (Fin k)).injective
    rw [AlgEquiv.apply_symm_apply]
    conv_lhs => rw [← (MvPolynomial.finSuccEquiv ℝ k).apply_symm_apply (rmember k f)]
    rfl
  rw [e, symm_rmember hf, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have hid : (finSuccEquivLast.symm ∘ (_root_.finSuccEquiv k)) ∘ finRotate (k + 1) = id := by
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hid, MvPolynomial.rename_id_apply]

/-- **Lazard lifting** at a checked level. Over a preconnected analytic submanifold on which the
checked projection members have constant Lazard valuation, the family, indexed by list position
and read in `k + 1` variables with the main variable last, has a Lazard delineation. -/
theorem LzSpec.nonempty_lazardDelineation (hs : LzSpec k fam qs)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {d : ℕ} (hS : IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) (hval : ∀ q ∈ qs, ValConst S (kpoly k q)) :
    Nonempty (LazardDelineation (fun i ↦ kpoly (k + 1) (fam.getD i [])) S) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin k) ℝ) := Classical.arbitrary _
  obtain ⟨D⟩ := nonempty_lazardDelineation_of_lazardProjection hs.isSquarefreeBasis hS hconn
    fun q hq x hx y hy ↦ hs.valConst_lazardProjection hval q hq x hx y hy
  have hget (i : ℕ) (hi : i < fam.length) : fam.getD i [] = fam[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨LazardDelineation.ofMembers D _ (fun i ↦ ?_) (fun b ↦ ?_)⟩
  · by_cases hi : i < fam.length
    · refine Or.inr ⟨⟨rmember k fam[i], mem_mcBasis.2 ⟨i, hi, rfl⟩⟩, ?_⟩
      rw [hget i hi, rename_optionEquivLeft_rmember (hfam _ (List.getElem_mem hi))]
    · refine Or.inl ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
      simp [kpoly, Cert.pad, MvPoly.Kernel.denote]
  · obtain ⟨b, hb⟩ := b
    obtain ⟨i, hi, rfl⟩ := mem_mcBasis.1 hb
    refine ⟨i, ?_⟩
    rw [hget i hi, rename_optionEquivLeft_rmember (hfam _ (List.getElem_mem hi))]

end HexCoveringsTheory
