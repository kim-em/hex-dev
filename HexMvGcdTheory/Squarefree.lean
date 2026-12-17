/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcdTheory.Gcd
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

public section

/-!
Correspondence between the relative squarefree predicate of `HexMvGcd` and
Mathlib's `Squarefree`.

The relative predicate only forbids repeated *nonconstant* divisors, so over
`ℤ` it corresponds to Mathlib's `Squarefree` of the primitive part; over a
field the content is a unit and the two predicates agree outright.  The
squarefree decomposition and the radical are transported in the same terms.
-/

namespace HexMvGcdTheory

open Hex
open Hex.MvPoly
open MvPolynomial

universe u

noncomputable section

section Generic

open scoped HexMvPolyTheory

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [CommRing R] [IsDomain R] [DecidableEq R] [BEq R] [LawfulBEq R]

/-- A polynomial whose image is a unit is constant. -/
theorem isConst_of_isUnit {d : MvPoly n R cmp}
    (h : IsUnit (HexMvPolyTheory.equiv d)) : MvPoly.IsConst d := by
  rw [isConst_iff]
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp h
  rw [hr, totalDegree_C]

omit [IsDomain R] [DecidableEq R] [BEq R] [LawfulBEq R] in
/-- A constant is a unit exactly when its coefficient is. -/
theorem isUnit_C_iff {σ : Type*} {r : R} :
    IsUnit (MvPolynomial.C r : MvPolynomial σ R) ↔ IsUnit r := by
  refine ⟨fun h => ?_, fun h => h.map MvPolynomial.C⟩
  simpa only [constantCoeff_C] using h.map (constantCoeff (σ := σ) (R := R))

/-- Mathlib squarefreeness of the image implies the relative predicate. -/
theorem squarefree_of_squarefree {p : MvPoly n R cmp}
    (h : _root_.Squarefree (HexMvPolyTheory.equiv p)) : MvPoly.Squarefree p := by
  refine ⟨fun h0 => h.ne_zero (by rw [h0, map_zero]), fun d hd => ?_⟩
  apply isConst_of_isUnit
  apply h
  rw [← map_mul]
  exact (dvd_iff _ _).mp hd

end Generic

section Field

open scoped HexMvPolyTheory

variable {n : Nat} {K : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [Field K] [DecidableEq K] [BEq K] [LawfulBEq K]

/-- Over a field the relative squarefree predicate is Mathlib's. -/
theorem squarefree_iff_field (p : MvPoly n K cmp) :
    MvPoly.Squarefree p ↔ _root_.Squarefree (HexMvPolyTheory.equiv p) := by
  refine ⟨fun h x hx => ?_, squarefree_of_squarefree⟩
  have hd : HexMvPolyTheory.equiv ((HexMvPolyTheory.equiv (cmp := cmp)).symm x) = x :=
    RingEquiv.apply_symm_apply _ x
  rw [← hd] at hx ⊢
  have hconst := h.2 _ ((dvd_iff _ _).mpr (by rw [map_mul]; exact hx))
  rw [isConst_iff, totalDegree_eq_zero_iff_eq_C] at hconst
  rw [hconst] at hx ⊢
  apply isUnit_C_iff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro h0
  rw [h0, C_0, MulZeroClass.zero_mul, zero_dvd_iff] at hx
  exact h.1 (HexMvPolyTheory.equiv.injective (hx.trans (map_zero _).symm))

end Field

section Unique

/-! Uniqueness of squarefree decompositions in a unique factorization monoid.
A decomposition is a list of `(factor, multiplicity)` pairs; the multiplicity of
a prime `π` in the product is the multiplicity of the unique factor that `π`
divides. -/

variable {α : Type*} [CommMonoidWithZero α]

/-- The product of the prescribed powers. -/
private def powProd (L : List (α × ℕ)) : α := (L.map fun x => x.1 ^ x.2).prod

/-- The bases of two entries are relatively prime. -/
private abbrev RelPrime (x y : α × ℕ) : Prop := IsRelPrime x.1 y.1

/-- `powProd` of a cons is the head power times the product of the tail. -/
private theorem powProd_cons (x : α × ℕ) (L : List (α × ℕ)) :
    powProd (x :: L) = x.1 ^ x.2 * powProd L := by
  simp [powProd]

/-- A prime dividing `powProd L` divides the base of some entry of `L`. -/
private theorem prime_dvd {π : α} (hπ : Prime π) {L : List (α × ℕ)}
    (h : π ∣ powProd L) : ∃ y ∈ L, π ∣ y.1 := by
  obtain ⟨a, ha, hd⟩ := (hπ.dvd_prod_iff).mp h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact ⟨y, hy, hπ.dvd_of_dvd_pow hd⟩

/-- Each prescribed power divides `powProd L`. -/
private theorem pow_dvd_powProd {L : List (α × ℕ)} {x : α × ℕ} (hx : x ∈ L) :
    x.1 ^ x.2 ∣ powProd L :=
  List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)

omit [CommMonoidWithZero α] in
/-- In a list with pairwise distinct multiplicities, two entries with the same multiplicity are
equal. -/
private theorem eq_of_snd :
    ∀ {L : List (α × ℕ)}, L.Pairwise (·.2 ≠ ·.2) →
      ∀ {y y' : α × ℕ}, y ∈ L → y' ∈ L → y.2 = y'.2 → y = y'
  | [], _, _, _, hy, _, _ => by simp at hy
  | z :: L, hp, y, y', hy, hy', h => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp hy with rfl | h1 <;>
        rcases List.mem_cons.mp hy' with rfl | h2
      · rfl
      · exact absurd h (hp.1 _ h2)
      · exact absurd h.symm (hp.1 _ h1)
      · exact eq_of_snd hp.2 h1 h2 h

/-- Every base of `L` is a squarefree nonunit with positive multiplicity, and none of its primes
divides the scalar `u` or `v`: the entrywise conditions on a squarefree decomposition. -/
private abbrev SqfFactors (u v : α) (L : List (α × ℕ)) : Prop :=
  ∀ x ∈ L, _root_.Squarefree x.1 ∧ ¬ IsUnit x.1 ∧ 0 < x.2 ∧
    ∀ π, Prime π → π ∣ x.1 → ¬ π ∣ u ∧ ¬ π ∣ v

/-- `SqfFactors u v L` is symmetric in the scalars `u` and `v`. -/
private theorem SqfFactors.swap {u v : α} {L : List (α × ℕ)} (h : SqfFactors u v L) :
    SqfFactors v u L :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2.1,
    fun π hπ hd => ((h x hx).2.2.2 π hπ hd).symm⟩

/-- A prime dividing a squarefree factor splits off exactly that factor's
multiplicity. -/
private theorem split {π : α} (hπ : Prime π) :
    ∀ {L : List (α × ℕ)}, L.Pairwise RelPrime →
      ∀ {x : α × ℕ}, x ∈ L → _root_.Squarefree x.1 → π ∣ x.1 →
        ∃ w, ¬ π ∣ w ∧ powProd L = π ^ x.2 * w
  | [], _, _, hx, _, _ => by simp at hx
  | z :: L, hp, x, hx, hsq, hd => by
      rw [List.pairwise_cons] at hp
      by_cases hz : π ∣ z.1
      · have hxz : x = z := by
          rcases List.mem_cons.mp hx with h | h
          · exact h
          · exact absurd ((hp.1 x h) hz hd) hπ.not_isUnit
        subst hxz
        obtain ⟨s, hs⟩ := hd
        have hns : ¬ π ∣ s := fun ⟨t, ht⟩ =>
          hπ.not_isUnit (hsq π ⟨t, by rw [hs, ht, _root_.mul_assoc]⟩)
        have hr : ¬ π ∣ powProd L := fun h => by
          obtain ⟨y, hy, hdy⟩ := prime_dvd hπ h
          exact hπ.not_isUnit ((hp.1 y hy) (hs ▸ dvd_mul_right π s) hdy)
        refine ⟨s ^ x.2 * powProd L, fun h => ?_, ?_⟩
        · rcases hπ.dvd_or_dvd h with h | h
          · exact hns (hπ.dvd_of_dvd_pow h)
          · exact hr h
        · rw [powProd_cons, hs, _root_.mul_pow, _root_.mul_assoc]
      · have hx' : x ∈ L := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd (h ▸ hd) hz
          · exact h
        obtain ⟨w, hw, hL⟩ := split hπ hp.2 hx' hsq hd
        refine ⟨z.1 ^ z.2 * w, fun h => ?_, ?_⟩
        · rcases hπ.dvd_or_dvd h with h | h
          · exact hz (hπ.dvd_of_dvd_pow h)
          · exact hw h
        · rw [powProd_cons, hL, _root_.mul_left_comm]

variable [UniqueFactorizationMonoid α]

/-- The multiplicity of a prime in `u * powProd L` is the multiplicity of the
factor it divides. -/
private theorem pow_dvd_iff {π : α} (hπ : Prime π) {L : List (α × ℕ)}
    (hp : L.Pairwise RelPrime) {x : α × ℕ} (hx : x ∈ L) (hsq : _root_.Squarefree x.1)
    (hd : π ∣ x.1) {u : α} (hu : ¬ π ∣ u) (k : ℕ) :
    π ^ k ∣ u * powProd L ↔ k ≤ x.2 := by
  obtain ⟨w, hw, hL⟩ := split hπ hp hx hsq hd
  rw [hL, _root_.mul_left_comm]
  have huw : ¬ π ∣ u * w := fun h => (hπ.dvd_or_dvd h).elim hu hw
  constructor
  · intro h
    exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp (hπ.pow_dvd_of_dvd_mul_right k huw h)
  · intro h
    exact (pow_dvd_pow π h).mul_right _

/-- A prime of a factor on one side divides a factor of the same multiplicity on
the other. -/
private theorem exists_same_mult {u v : α} {L M : List (α × ℕ)}
    (heq : u * powProd L = v * powProd M) (hLp : L.Pairwise RelPrime)
    (hMp : M.Pairwise RelPrime) (hM : ∀ y ∈ M, _root_.Squarefree y.1) {x : α × ℕ} (hx : x ∈ L)
    (hsq : _root_.Squarefree x.1) (hpos : 0 < x.2) {π : α} (hπ : Prime π) (hd : π ∣ x.1)
    (hu : ¬ π ∣ u) (hv : ¬ π ∣ v) : ∃ y ∈ M, π ∣ y.1 ∧ x.2 = y.2 := by
  have hk := (pow_dvd_iff hπ hLp hx hsq hd hu x.2).mpr le_rfl
  rw [heq] at hk
  obtain ⟨y, hy, hdy⟩ := prime_dvd hπ
    ((hπ.dvd_or_dvd ((dvd_pow_self π hpos.ne').trans hk)).resolve_left hv)
  refine ⟨y, hy, hdy, le_antisymm ((pow_dvd_iff hπ hMp hy (hM y hy) hdy hv _).mp hk) ?_⟩
  have h := (pow_dvd_iff hπ hMp hy (hM y hy) hdy hv y.2).mpr le_rfl
  rw [← heq] at h
  exact (pow_dvd_iff hπ hLp hx hsq hd hu _).mp h

/-- An element relatively prime to every base of `L` is relatively prime to `powProd L`. -/
private theorem isRelPrime_powProd {a : α} :
    ∀ {L : List (α × ℕ)}, (∀ y ∈ L, IsRelPrime a y.1) → IsRelPrime a (powProd L)
  | [], _ => by simpa [powProd] using isRelPrime_one_right
  | y :: L, h => by
      rw [powProd_cons]
      exact (h y List.mem_cons_self).pow_right.mul_right
        (isRelPrime_powProd fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- For pairwise relatively prime bases, `powProd L` divides every element that each prescribed
power divides. -/
private theorem powProd_dvd :
    ∀ {L : List (α × ℕ)}, L.Pairwise RelPrime → ∀ {r : α},
      (∀ x ∈ L, x.1 ^ x.2 ∣ r) → powProd L ∣ r
  | [], _, _, _ => by simp [powProd]
  | x :: L, hp, r, h => by
      rw [List.pairwise_cons] at hp
      rw [powProd_cons]
      exact (isRelPrime_powProd fun y hy => hp.1 y hy).pow_left.mul_dvd
        (h x List.mem_cons_self)
        (powProd_dvd hp.2 fun y hy => h y (List.mem_cons_of_mem _ hy))

variable [Nontrivial α]

/-- A squarefree element divides every element its primes divide. -/
private theorem dvd_of_primes (a : α) {b : α} (hsq : _root_.Squarefree a)
    (h : ∀ π, Prime π → π ∣ a → π ∣ b) : a ∣ b := by
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing b with
  | h₁ => exact absurd rfl hsq.ne_zero
  | h₂ x hx => exact hx.dvd
  | h₃ a p _ hp ih =>
      obtain ⟨c, rfl⟩ := h p hp (dvd_mul_right p a)
      apply mul_dvd_mul_left
      refine ih hsq.of_mul_right fun q hq hqa => ?_
      rcases hq.dvd_or_dvd (h q hq (dvd_mul_of_dvd_right hqa p)) with h' | h'
      · exact absurd (hsq q (mul_dvd_mul h' hqa)) hq.not_isUnit
      · exact h'

/-- Uniqueness of squarefree decompositions, one factor at a time: if `u · powProd L` equals
`v · powProd M` for two lists with pairwise relatively prime bases and pairwise distinct multiplicities
satisfying `SqfFactors u v`, then each entry of `L` has an entry of `M`
with the same multiplicity and an associated base. -/
private theorem exists_assoc {u v : α} {L M : List (α × ℕ)}
    (heq : u * powProd L = v * powProd M) (hLp : L.Pairwise RelPrime)
    (hMp : M.Pairwise RelPrime) (hLm : L.Pairwise (·.2 ≠ ·.2)) (hMm : M.Pairwise (·.2 ≠ ·.2))
    (hL : SqfFactors u v L)
    (hM : SqfFactors u v M) {x : α × ℕ}
    (hx : x ∈ L) : ∃ y ∈ M, x.2 = y.2 ∧ Associated x.1 y.1 := by
  obtain ⟨hsq, hnu, hpos, hfree⟩ := hL x hx
  obtain ⟨π, hπ, hπx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hsq.ne_zero
  replace hπ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  obtain ⟨y, hy, -, hxy⟩ := exists_same_mult heq hLp hMp (fun y hy => (hM y hy).1) hx hsq hpos
    hπ hπx (hfree π hπ hπx).1 (hfree π hπ hπx).2
  obtain ⟨hsq', -, hpos', hfree'⟩ := hM y hy
  refine ⟨y, hy, hxy, associated_of_dvd_dvd ?_ ?_⟩
  · refine dvd_of_primes x.1 hsq fun ρ hρ hρx => ?_
    obtain ⟨y', hy', hρy', hxy'⟩ := exists_same_mult heq hLp hMp (fun y hy => (hM y hy).1) hx
      hsq hpos hρ hρx (hfree ρ hρ hρx).1 (hfree ρ hρ hρx).2
    rwa [eq_of_snd hMm hy hy' (hxy.symm.trans hxy')]
  · refine dvd_of_primes y.1 hsq' fun ρ hρ hρy => ?_
    obtain ⟨x', hx', hρx', hyx'⟩ := exists_same_mult heq.symm hMp hLp
      (fun x hx => (hL x hx).1) hy hsq' hpos' hρ hρy (hfree' ρ hρ hρy).2 (hfree' ρ hρ hρy).1
    rwa [eq_of_snd hLm hx hx' (hxy.trans hyx')]

/-- A product of powers of nonzero bases is nonzero. -/
private theorem powProd_ne_zero {L : List (α × ℕ)} (hL : ∀ x ∈ L, x.1 ≠ 0) :
    powProd L ≠ 0 := by
  intro h
  obtain ⟨a, ha, h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
  exact pow_ne_zero _ (hL a ha) h0

/-- Two squarefree decompositions of the same element agree up to associates. -/
private theorem unique {u v : α} {L M : List (α × ℕ)}
    (heq : u * powProd L = v * powProd M) (hLp : L.Pairwise RelPrime)
    (hMp : M.Pairwise RelPrime) (hLm : L.Pairwise (·.2 ≠ ·.2)) (hMm : M.Pairwise (·.2 ≠ ·.2))
    (hL : SqfFactors u v L) (hM : SqfFactors u v M) :
    Associated u v ∧ (∀ x ∈ L, ∃ y ∈ M, x.2 = y.2 ∧ Associated x.1 y.1) ∧
      (∀ y ∈ M, ∃ x ∈ L, x.2 = y.2 ∧ Associated x.1 y.1) := by
  have hLM := fun x (hx : x ∈ L) => exists_assoc heq hLp hMp hLm hMm hL hM hx
  have hML : ∀ y ∈ M, ∃ x ∈ L, x.2 = y.2 ∧ Associated x.1 y.1 := fun y hy => by
    obtain ⟨x, hx, h1, h2⟩ := exists_assoc heq.symm hMp hLp hMm hLm hM.swap hL.swap hy
    exact ⟨x, hx, h1.symm, h2.symm⟩
  refine ⟨?_, hLM, hML⟩
  have h1 : powProd L ∣ powProd M := powProd_dvd hLp fun x hx => by
    obtain ⟨y, hy, h2, h3⟩ := hLM x hx
    rw [h2]
    exact h3.pow_pow.dvd_iff_dvd_left.mpr (pow_dvd_powProd hy)
  have h2 : powProd M ∣ powProd L := powProd_dvd hMp fun y hy => by
    obtain ⟨x, hx, h2, h3⟩ := hML y hy
    rw [← h2]
    exact h3.symm.pow_pow.dvd_iff_dvd_left.mpr (pow_dvd_powProd hx)
  have h : Associated (u * powProd L) (v * powProd M) := by rw [heq]
  exact h.of_mul_right (associated_of_dvd_dvd h1 h2)
    (powProd_ne_zero fun x hx => (hL x hx).1.ne_zero)

end Unique

section Int

/-! The executable coefficient laws for `Int` are stated against Lean core's
`Lean.Grind.CommRing Int`, so this section stays outside the
`HexMvPolyTheory` scope. -/

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)

/-- A constant dividing a polynomial divides its content. -/
private theorem dvd_content {p : MvPoly n Int cmp} {c : Int}
    (h : C c ∣ e p) : c ∣ MvPoly.content p := by
  apply dvd_scalarContent
  intro m
  have := (C_dvd_iff_dvd_coeff _ _).mp h (HexMvPolyTheory.monoEquiv m)
  rwa [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.coeff_toMvPolynomial] at this

/-- The content, as a constant, times the primitive part is the input. -/
private theorem C_content_mul_primPart (p : MvPoly n Int cmp) :
    MvPolynomial.C (MvPoly.content p) * e (primPart p) = e p := by
  have h := congrArg e (content_mul_primPart p)
  rwa [map_mul, HexMvPolyTheory.equiv_apply (MvPoly.C _),
    HexMvPolyTheory.toMvPolynomial_C] at h

/-- For primitive `q`, the relative squarefree predicate is Mathlib's. -/
theorem squarefree_iff_primitive {q : MvPoly n Int cmp} (hq : MvPoly.content q = 1) :
    MvPoly.Squarefree q ↔ _root_.Squarefree (e q) := by
  refine ⟨fun h x hx => ?_, squarefree_of_squarefree⟩
  have hd : e ((e).symm x) = x := RingEquiv.apply_symm_apply _ x
  rw [← hd] at hx ⊢
  have hconst := h.2 _ ((dvd_iff _ _).mpr (by rw [map_mul]; exact hx))
  rw [isConst_iff, totalDegree_eq_zero_iff_eq_C] at hconst
  rw [hconst] at hx ⊢
  rw [← C_mul] at hx
  have hc := dvd_content hx
  rw [hq] at hc
  exact isUnit_C_iff.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one hc))

/-- The relative squarefree predicate over `ℤ` is Mathlib's `Squarefree` of
the primitive part. -/
theorem squarefree_spec (p : MvPoly n Int cmp) :
    MvPoly.Squarefree p ↔ _root_.Squarefree (e (primPart p)) := by
  rw [← squarefree_primPart]
  by_cases hp : p = 0
  · subst p
    rw [primPart_zero, map_zero]
    exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.ne_zero⟩
  · exact squarefree_iff_primitive (content_primPart hp)

/-- Mathlib squarefreeness over `ℤ` splits into squarefreeness of the integer
content and the relative predicate. -/
theorem squarefree_iff (p : MvPoly n Int cmp) :
    _root_.Squarefree (e p) ↔
      _root_.Squarefree (MvPoly.content p) ∧ MvPoly.Squarefree p := by
  have hsplit := C_content_mul_primPart p
  rw [squarefree_spec]
  constructor
  · intro h
    refine ⟨fun r hr => ?_, h.squarefree_of_dvd ⟨_, hsplit.symm.trans (_root_.mul_comm _ _)⟩⟩
    have hC : MvPolynomial.C r * MvPolynomial.C r ∣ e p := by
      rw [← hsplit, ← MvPolynomial.C_mul]
      exact (map_dvd MvPolynomial.C hr).mul_right _
    exact isUnit_C_iff.mp (h _ hC)
  · rintro ⟨hc, hq⟩ x hx
    have hd : e ((e).symm x) = x := RingEquiv.apply_symm_apply _ x
    rw [← hd] at hx ⊢
    set d := (e).symm x
    obtain ⟨a, ha⟩ := (dvd_iff (d * d) p).mpr (by rw [map_mul]; exact hx)
    have hcont := congrArg MvPoly.content ha
    rw [content_mul, content_mul] at hcont
    have hprim := congrArg primPart ha
    rw [primPart_mul, primPart_mul] at hprim
    have hcu : IsUnit (MvPoly.content d) :=
      hc _ ⟨MvPoly.content a, by rw [hcont, _root_.mul_comm]⟩
    have hpu : IsUnit (e (primPart d)) := by
      apply hq
      rw [← map_mul]
      exact (dvd_iff _ _).mp ⟨primPart a, hprim⟩
    rw [← C_content_mul_primPart d]
    exact (isUnit_C_iff.mpr hcu).mul hpu

/-- The radical divides its input. -/
theorem radical_dvd (p : MvPoly n Int cmp) : e (radical p) ∣ e p :=
  (dvd_iff _ _).mp (MvPoly.radical_dvd p)

/-- The radical divides the normalized primitive part of its input. -/
private theorem radical_dvd_split (p : MvPoly n Int cmp) :
    e (radical p) ∣ e (sqfPrimitiveSplit p).2 := by
  change e (if polyNormalize (primPart p) == 0 then 0 else
      quotient (polyNormalize (primPart p))
        (gcdList (polyNormalize (primPart p) :: derivatives (polyNormalize (primPart p))))) ∣
    e (polyNormalize (primPart p))
  generalize polyNormalize (primPart p) = q
  by_cases hq : q = 0
  · subst hq
    split <;> simp
  · rw [ite_eq_right (by simpa only [beq_iff_eq] using hq)]
    have hd : gcdList (q :: derivatives q) ∣ q := gcdList_dvd (List.mem_cons_self ..)
    have hd0 : gcdList (q :: derivatives q) ≠ 0 := by
      rintro h0
      obtain ⟨a, ha⟩ := hd
      rw [h0, MvPoly.mul_zero] at ha
      exact hq ha
    conv_rhs => rw [← quotient_mul_of_dvd hd0 hd]
    rw [map_mul]
    exact dvd_mul_right _ _

/-- The radical of a nonzero input is squarefree. -/
theorem radical_squarefree {p : MvPoly n Int cmp} (hp : p ≠ 0) :
    _root_.Squarefree (e (radical p)) := by
  have hq0 : (sqfPrimitiveSplit p).2 ≠ 0 := fun h0 => by
    have h := sqfPrimitiveSplit_product p
    rw [h0, MvPoly.mul_zero] at h
    exact hp h.symm
  have hunit : ∀ c : ℤ, MvPolynomial.C c ∣ e (radical p) → IsUnit c := fun c hc => by
    have h := dvd_content (hc.trans (radical_dvd_split p))
    rw [sqfPrimitiveSplit_primitive p hq0] at h
    exact isUnit_of_dvd_one h
  rw [squarefree_iff]
  refine ⟨fun x hx => hunit x ?_, MvPoly.radical_squarefree p hp⟩
  rw [← C_content_mul_primPart (radical p)]
  exact ((map_dvd MvPolynomial.C ((dvd_mul_right x x).trans hx)).mul_right _)

/-- The squarefree decomposition reconstructs its input from the content and
the factor powers. -/
theorem sqfDecomp_prod (p : MvPoly n Int cmp) :
    e p = MvPolynomial.C (sqfDecomp p).content *
      ((sqfDecomp p).factors.map fun x => e x.factor ^ x.multiplicity).prod := by
  conv_lhs => rw [← MvPoly.sqfDecomp_prod p]
  generalize (sqfDecomp p).factors = l
  generalize hc : (MvPoly.C (sqfDecomp p).content : MvPoly n Int cmp) = c
  have hcC : e c = MvPolynomial.C (sqfDecomp p).content := by
    rw [← hc, HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_C]
  rw [← hcC]
  clear hcC hc
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
      rw [List.foldl_cons, ih, map_mul, map_pow, List.map_cons, List.prod_cons,
        _root_.mul_assoc]

/-- Every factor of the squarefree decomposition is squarefree in Mathlib's
sense. -/
theorem sqfDecomp_squarefree (p : MvPoly n Int cmp) :
    ∀ x ∈ (sqfDecomp p).factors, _root_.Squarefree (e x.factor) := fun x hx =>
  (squarefree_iff_primitive (MvPoly.sqfDecomp_primitive p x hx)).mp
    (MvPoly.sqfDecomp_squarefree p x hx)

/-- Factors of the squarefree decomposition with different multiplicities are
relatively prime. -/
theorem sqfDecomp_coprime (p : MvPoly n Int cmp) :
    ∀ x ∈ (sqfDecomp p).factors, ∀ y ∈ (sqfDecomp p).factors,
      x.multiplicity ≠ y.multiplicity → IsRelPrime (e x.factor) (e y.factor) := by
  intro x hx y hy hxy d hdx hdy
  have hd : e ((e).symm d) = d := RingEquiv.apply_symm_apply _ d
  rw [← hd] at hdx hdy ⊢
  obtain ⟨u, hu⟩ := (polyIsUnit_iff _).mp (MvPoly.sqfDecomp_coprime p x hx y hy hxy _
    ((dvd_iff _ _).mpr hdx) ((dvd_iff _ _).mpr hdy))
  exact IsUnit.of_mul_eq_one (e u) (by rw [← map_mul, hu, map_one])

/-- A nonunit dividing a polynomial whose constant divisors are units does not divide a nonzero
constant. -/
private theorem not_dvd_C {q π : MvPolynomial (Fin n) ℤ}
    (hq : ∀ r : ℤ, MvPolynomial.C r ∣ q → IsUnit r) (hπ : ¬ IsUnit π) (hd : π ∣ q) {c : ℤ}
    (hc : c ≠ 0) : ¬ π ∣ MvPolynomial.C c := by
  intro h
  obtain ⟨b, -, rfl⟩ := (dvd_C_iff_exists hc).mp h
  exact hπ (isUnit_C_iff.mpr (hq b hd))

/-- Constants associated as integer polynomials are associated integers. -/
private theorem associated_of_C {c c' : ℤ}
    (h : Associated (MvPolynomial.C c : MvPolynomial (Fin n) ℤ) (MvPolynomial.C c')) :
    Associated c c' := by
  simpa only [constantCoeff_C] using h.map (constantCoeff (σ := Fin n) (R := ℤ))

/-- The squarefree decomposition over `ℤ` is unique: any factorization of `p`
as a constant times powers of pairwise relatively prime squarefree factors
with distinct multiplicities and no nonunit constant divisors agrees with
`sqfDecomp p` up to associates. -/
theorem sqfDecomp_unique {p : MvPoly n Int cmp} (hp : p ≠ 0) {c : ℤ}
    {fs : List (MvPolynomial (Fin n) ℤ × ℕ)}
    (hprod : e p = MvPolynomial.C c * (fs.map fun x => x.1 ^ x.2).prod)
    (hfs : ∀ x ∈ fs, _root_.Squarefree x.1 ∧ 0 < x.1.totalDegree ∧ 0 < x.2 ∧
      ∀ r : ℤ, MvPolynomial.C r ∣ x.1 → IsUnit r)
    (hpair : fs.Pairwise fun x y => x.2 ≠ y.2 ∧ IsRelPrime x.1 y.1) :
    Associated c (sqfDecomp p).content ∧
      (∀ x ∈ fs, ∃ y ∈ (sqfDecomp p).factors,
        x.2 = y.multiplicity ∧ Associated x.1 (e y.factor)) ∧
      (∀ y ∈ (sqfDecomp p).factors, ∃ x ∈ fs,
        x.2 = y.multiplicity ∧ Associated x.1 (e y.factor)) := by
  have hep : e p ≠ 0 := fun h => hp ((e).injective (h.trans (map_zero _).symm))
  have hM : e p = MvPolynomial.C (sqfDecomp p).content *
      powProd ((sqfDecomp p).factors.map fun y => (e y.factor, y.multiplicity)) := by
    rw [sqfDecomp_prod p, powProd, List.map_map]
    rfl
  have hc : c ≠ 0 := by
    rintro rfl
    rw [C_0, MulZeroClass.zero_mul] at hprod
    exact hep hprod
  have hc' : (sqfDecomp p).content ≠ 0 := by
    intro h0
    rw [h0, C_0, MulZeroClass.zero_mul] at hM
    exact hep hM
  have hfree : ∀ q : MvPolynomial (Fin n) ℤ, (∀ r : ℤ, MvPolynomial.C r ∣ q → IsUnit r) →
      ∀ π, Prime π → π ∣ q →
        ¬ π ∣ MvPolynomial.C c ∧ ¬ π ∣ MvPolynomial.C (sqfDecomp p).content :=
    fun q hq π hπ hd =>
      ⟨not_dvd_C hq hπ.not_isUnit hd hc, not_dvd_C hq hπ.not_isUnit hd hc'⟩
  have hMp : ((sqfDecomp p).factors.map fun y => (e y.factor, y.multiplicity)).Pairwise
      RelPrime := by
    rw [List.pairwise_map]
    exact (MvPoly.sqfDecomp_multiplicity_sorted p).imp_of_mem fun ha hb hab =>
      sqfDecomp_coprime p _ ha _ hb hab.ne
  have hMm : ((sqfDecomp p).factors.map fun y => (e y.factor, y.multiplicity)).Pairwise
      (·.2 ≠ ·.2) := by
    rw [List.pairwise_map]
    exact (MvPoly.sqfDecomp_multiplicity_sorted p).imp fun hab => hab.ne
  have hL : SqfFactors (MvPolynomial.C c) (MvPolynomial.C (sqfDecomp p).content) fs := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hfs x hx
    refine ⟨h1, fun hu => ?_, h3, hfree _ h4⟩
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hr, totalDegree_C] at h2
    exact absurd h2 (lt_irrefl 0)
  have hR : SqfFactors (MvPolynomial.C c) (MvPolynomial.C (sqfDecomp p).content)
      ((sqfDecomp p).factors.map fun y => (e y.factor, y.multiplicity)) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    refine ⟨sqfDecomp_squarefree p y hy,
      fun hu => MvPoly.sqfDecomp_nonconstant p y hy (isConst_of_isUnit hu),
      MvPoly.sqfDecomp_multiplicity_pos p y hy, hfree _ fun r hr => ?_⟩
    have h := dvd_content hr
    rw [MvPoly.sqfDecomp_primitive p y hy] at h
    exact isUnit_of_dvd_one h
  obtain ⟨h1, h2, h3⟩ := unique (hprod.symm.trans hM) (hpair.imp And.right) hMp
    (hpair.imp And.left) hMm hL hR
  refine ⟨associated_of_C h1, fun x hx => ?_, fun y hy => h3 _ (List.mem_map_of_mem hy)⟩
  obtain ⟨y, hy, h, h'⟩ := h2 x hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
  exact ⟨y', hy', h, h'⟩

end Int

end

end HexMvGcdTheory
