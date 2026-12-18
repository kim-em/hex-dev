/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor.KronLaws
public import HexMvHensel.Complete

@[expose] public section
set_option backward.proofsInPublic true

/-!
Irreducibility certificate replay independent of the factor search.

The four constructors reduce multivariate irreducibility either to a
primitive degree-one argument, to an explicitly reported univariate
obligation, or to a certificate one arity lower.  The Kronecker constructor
checks a carried univariate factorization and exhaustively refutes every
proper exponent-vector product by exact division.
-/

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

/-- Replay a primitive-content certificate against the coefficients in one
named-variable view. -/
@[reducible] def checkPrimitive {n : Nat}
    {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp]
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp'] (g : MvPoly (n + 1) Int cmp)
    (prim : ContentCert n Int cmp') : Bool :=
  checkContent (toUnivariate i cmp' g).toArray.toList prim &&
    decide (prim.value = 1)

/-- Replay an irreducibility certificate.  Successful `image` certificates
leave the primitive univariate image as an explicit obligation. -/
@[reducible] def checkIrred : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} →
    [IsMonomialOrder cmp] → MvPoly n Int cmp → IrredCert n cmp → Bool
  | _, _, _, g,
      @IrredCert.degreeOne _ _ _ _ i cmp' order prim =>
      letI : IsMonomialOrder cmp' := order
      decide (MvPoly.degreeOf i g = 1) &&
        checkPrimitive i cmp' g prim
  | _, _, _, g,
      @IrredCert.image _ _ _ _ i cmp' order point prim =>
      letI : IsMonomialOrder cmp' := order
      decide (0 < MvPoly.degreeOf i g) &&
        decide (MvPoly.eval point (MvHensel.lcIn i cmp' g) ≠ 0) &&
        checkPrimitive i cmp' g prim
  | _, _, _, g,
      @IrredCert.embed _ _ _ _ i cmp' order sub cert =>
      letI : IsMonomialOrder cmp' := order
      (g == constIn i cmp' sub) && checkIrred sub cert
  | _, _, _, g, @IrredCert.kronecker _ _ _ _ scalar uni =>
      checkKronecker g scalar uni

/-- The univariate facts still trusted by a successful certificate replay. -/
@[reducible] def obligations {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (g : MvPoly n Int cmp) (cert : IrredCert n cmp) : List ZPoly :=
  match cert with
  | @IrredCert.degreeOne _ _ _ _ _ _ _ _ => []
  | @IrredCert.image _ _ _ _ i cmp' order point _ =>
      letI : IsMonomialOrder cmp' := order
      [ZPoly.primitivePart (MvHensel.imageAt i cmp' point g)]
  | @IrredCert.embed _ _ _ _ _ _ order sub cert =>
      @obligations _ _ order sub cert
  | @IrredCert.kronecker _ _ _ _ _ uni => uni.map Prod.fst

/-! # Replay of the cheap certificate constructors -/

section Cheap

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  [IsMonomialOrder cmp]

/-- The polynomial `1` is nonzero over a monomial order. -/
private theorem one_ne_zero' {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] : (1 : MvPoly k Int ord) ≠ 0 :=
  GcdDomainLaws.one_ne_zero

/-- Both factors of a product equal to `1` are nonzero. -/
private theorem ne_zero_of_mul_eq_one {k : Nat}
    {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]
    {a b : MvPoly k Int ord} (h : a * b = 1) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    rw [ha, MvPoly.zero_mul] at h
    exact one_ne_zero' h.symm
  · intro hb
    rw [hb, MvPoly.mul_zero] at h
    exact one_ne_zero' h.symm

/-- Both factors of a nonzero product are nonzero. -/
private theorem ne_zero_of_mul_ne_zero {k : Nat}
    {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]
    {a b : MvPoly k Int ord} (h : a * b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    rw [ha, MvPoly.zero_mul] at h
    exact h rfl
  · intro hb
    rw [hb, MvPoly.mul_zero] at h
    exact h rfl

/-- An irreducible polynomial is nonzero. -/
theorem Irred.ne_zero {k : Nat} {ord : Mono k → Mono k → Ordering}
    [IsMonomialOrder ord] {g : MvPoly k Int ord} (h : MvHensel.Irred g) :
    g ≠ 0 := by
  intro hg
  rcases h.2 0 0 (by rw [hg, MvPoly.zero_mul]) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
    (rw [MvPoly.zero_mul] at hu; exact one_ne_zero' hu.symm)

/-- A coefficient embedded as constant in variable `i` has degree zero in `i`. -/
theorem degreeOf_constIn (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (c : MvPoly n Int cmp') :
    MvPoly.degreeOf i (MvPoly.constIn (cmp := cmp) i cmp' c) = 0 := by
  rw [MvHensel.degreeOf_eq_natDegree i cmp', MvPoly.toUnivariate_constIn,
    DensePoly.natDegree_C]

/-- A unit has degree zero in every variable. -/
theorem degreeOf_eq_zero_of_unit (i : Fin (n + 1))
    {g u : MvPoly (n + 1) Int cmp} (h : g * u = 1) :
    MvPoly.degreeOf i g = 0 := by
  have hne := ne_zero_of_mul_eq_one h
  have hdeg := MvHensel.degreeOf_mul i hne.1 hne.2
  rw [h, Hex.MvHensel.Frame.degreeOf_one] at hdeg
  omega

/-- The common-divisor property recorded by a primitive-content certificate. -/
theorem checkPrimitive_primIn (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (g : MvPoly (n + 1) Int cmp) (prim : ContentCert n Int cmp')
    (h : checkPrimitive i cmp' g prim = true) :
    MvHensel.PrimIn i cmp' g := by
  simp only [checkPrimitive, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := checkContent_sound h.1
  intro d hd
  rw [← h.2]
  apply hs.2 d
  intro q hq
  change q ∈ (toUnivariate i cmp' g).toList at hq
  rw [DensePoly.toList_eq_coeff_range] at hq
  rcases List.mem_map.mp hq with ⟨k, _, hk⟩
  rw [← hk]
  exact hd k

/-- Degree one in a variable, with primitive coefficients, is irreducible. -/
theorem irred_of_degreeOne (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {g : MvPoly (n + 1) Int cmp} (hdeg : MvPoly.degreeOf i g = 1)
    (hprim : MvHensel.PrimIn i cmp' g) : MvHensel.Irred g := by
  have hg : g ≠ 0 := by
    intro hg
    rw [hg, MvPoly.degreeOf_zero] at hdeg
    contradiction
  constructor
  · rintro ⟨u, hu⟩
    rw [degreeOf_eq_zero_of_unit i hu] at hdeg
    contradiction
  · intro a b hab
    have hne := ne_zero_of_mul_ne_zero (hab ▸ hg)
    have hsum := MvHensel.degreeOf_mul i hne.1 hne.2
    rw [← hab, hdeg] at hsum
    by_cases ha : MvPoly.degreeOf i a = 0
    · exact Or.inl (MvHensel.unit_of_degreeOf_eq_zero i cmp' hprim hab ha)
    · right
      exact MvHensel.unit_of_degreeOf_eq_zero i cmp' hprim
        (r := a) (by rw [hab, MvPoly.mul_comm]) (by omega)

/-- Dividing a nonzero integer polynomial by its content keeps its degree. -/
private theorem natDegree_primitivePart {X : ZPoly} (hX : X ≠ 0) :
    (ZPoly.primitivePart X).natDegree = X.natDegree := by
  have hrec := ZPoly.content_mul_primitivePart X
  have hcoeff : ∀ k, X.coeff k =
      ZPoly.content X * (ZPoly.primitivePart X).coeff k := by
    intro k
    conv => lhs; rw [← hrec]
    exact DensePoly.coeff_scale_semiring _ _ _
  have hc : ZPoly.content X ≠ 0 := by
    intro hc
    apply hX
    apply DensePoly.ext_coeff
    intro k
    rw [hcoeff, hc, DensePoly.coeff_zero]
    exact Int.zero_mul _
  have hpp : ZPoly.primitivePart X ≠ 0 := by
    intro hpp
    apply hX
    apply DensePoly.ext_coeff
    intro k
    rw [hcoeff, hpp]
    simp [DensePoly.coeff_zero]
  have htop : ∀ {P : ZPoly}, P ≠ 0 → P.coeff P.natDegree ≠ 0 := by
    intro P hP
    have hpos := ZPoly.size_pos_of_ne_zero P hP
    rw [DensePoly.natDegree_eq_size_sub_one]
    exact DensePoly.coeff_last_ne_zero_of_pos_size P hpos
  apply Nat.le_antisymm
  · apply MvHensel.le_natDegree_of_coeff_ne
    intro hzero
    apply htop hpp
    have hX0 := hcoeff (ZPoly.primitivePart X).natDegree
    rw [hzero] at hX0
    rcases Int.mul_eq_zero.mp hX0.symm with h | h
    · exact False.elim (hc h)
    · exact h
  · apply MvHensel.le_natDegree_of_coeff_ne
    intro hzero
    apply htop hX
    rw [hcoeff, hzero, Int.mul_zero]

/-- A primitive polynomial whose degree-preserving image has irreducible
primitive part is irreducible. -/
theorem irred_of_imageCert (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (point : Fin n → Int) {g : MvPoly (n + 1) Int cmp}
    (hdeg : 0 < MvPoly.degreeOf i g)
    (hlc : MvPoly.eval point (MvHensel.lcIn i cmp' g) ≠ 0)
    (hprim : MvHensel.PrimIn i cmp' g)
    (hirr : MvHensel.Irred
      (ZPoly.primitivePart (MvHensel.imageAt i cmp' point g))) :
    MvHensel.Irred g := by
  have hcoeffNe : (MvHensel.imageAt i cmp' point g).coeff
      (MvPoly.degreeOf i g) ≠ 0 := by
    rw [MvHensel.imageAt_coeff_degreeOf]
    exact hlc
  have hFdeg : (MvHensel.imageAt i cmp' point g).natDegree =
      MvPoly.degreeOf i g :=
    Nat.le_antisymm (MvHensel.natDegree_imageAt_le i cmp' point g)
      (MvHensel.le_natDegree_of_coeff_ne hcoeffNe)
  have hFne : MvHensel.imageAt i cmp' point g ≠ 0 := by
    intro hF
    rw [hF, DensePoly.coeff_zero] at hcoeffNe
    exact hcoeffNe rfl
  constructor
  · rintro ⟨u, hu⟩
    rw [degreeOf_eq_zero_of_unit i hu] at hdeg
    contradiction
  · intro a b hab
    have hsplit : MvHensel.imageAt i cmp' point g =
        MvHensel.imageAt i cmp' point a * MvHensel.imageAt i cmp' point b := by
      rw [hab, MvHensel.imageAt_mul]
    have hpp : ZPoly.primitivePart (MvHensel.imageAt i cmp' point g) =
        ZPoly.primitivePart (MvHensel.imageAt i cmp' point a) *
          ZPoly.primitivePart (MvHensel.imageAt i cmp' point b) := by
      rw [hsplit, ZPoly.primitivePart_mul]
    have hane : MvHensel.imageAt i cmp' point a ≠ 0 := by
      intro hz
      apply hFne
      rw [hsplit, hz, DensePoly.zero_mul]
    have hbne : MvHensel.imageAt i cmp' point b ≠ 0 := by
      intro hz
      apply hFne
      rw [hsplit, hz, DensePoly.mul_comm_poly _ 0, DensePoly.zero_mul]
    rw [hab] at hFne hFdeg
    rcases hirr.2 _ _ hpp with hu | hu
    · left
      rcases hu with ⟨u, hu⟩
      have h0 := MvHensel.natDegree_eq_zero_of_unit hu
      rw [natDegree_primitivePart hane] at h0
      exact MvHensel.unit_of_degreeOf_eq_zero i cmp' hprim hab
        (MvHensel.degreeOf_eq_zero_of_image i cmp' point hFne hFdeg h0)
    · right
      rcases hu with ⟨u, hu⟩
      have h0 := MvHensel.natDegree_eq_zero_of_unit hu
      rw [natDegree_primitivePart hbne] at h0
      rw [MvPoly.mul_comm a b] at hFne hFdeg
      exact MvHensel.unit_of_degreeOf_eq_zero i cmp' hprim
        (r := a) (by rw [hab, MvPoly.mul_comm])
        (MvHensel.degreeOf_eq_zero_of_image i cmp' point hFne hFdeg h0)

/-- Embedding an irreducible polynomial as a constant in a new variable keeps
it irreducible. -/
theorem irred_constIn (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    {sub : MvPoly n Int cmp'} (h : MvHensel.Irred sub) :
    MvHensel.Irred (MvPoly.constIn (cmp := cmp) i cmp' sub) := by
  have hsub := Irred.ne_zero h
  have hne : MvPoly.constIn (cmp := cmp) i cmp' sub ≠ 0 := by
    intro hz
    apply hsub
    apply MvPoly.constIn_injective (cmp := cmp) i
    rw [hz, MvPoly.constIn_zero]
  constructor
  · rintro ⟨u, hu⟩
    have hne' := ne_zero_of_mul_eq_one hu
    have hdeg := MvHensel.degreeOf_mul i hne'.1 hne'.2
    rw [hu, Hex.MvHensel.Frame.degreeOf_one, degreeOf_constIn] at hdeg
    obtain ⟨u', hu'⟩ := MvHensel.eq_constIn_of_degreeOf_eq_zero i cmp'
      (by omega : MvPoly.degreeOf i u = 0)
    apply h.1
    refine ⟨u', ?_⟩
    apply MvPoly.constIn_injective (cmp := cmp) i
    rw [MvPoly.constIn_mul, ← hu', hu, MvPoly.constIn_one]
  · intro a b hab
    have hab' := ne_zero_of_mul_ne_zero (hab ▸ hne)
    have hdeg := MvHensel.degreeOf_mul i hab'.1 hab'.2
    rw [← hab, degreeOf_constIn] at hdeg
    obtain ⟨a', ha'⟩ := MvHensel.eq_constIn_of_degreeOf_eq_zero i cmp'
      (by omega : MvPoly.degreeOf i a = 0)
    obtain ⟨b', hb'⟩ := MvHensel.eq_constIn_of_degreeOf_eq_zero i cmp'
      (by omega : MvPoly.degreeOf i b = 0)
    rw [ha', hb', ← MvPoly.constIn_mul] at hab
    rcases h.2 a' b' (MvPoly.constIn_injective (cmp := cmp) i hab) with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      exact ⟨MvPoly.constIn i cmp' u, by
        rw [ha', ← MvPoly.constIn_mul, hu, MvPoly.constIn_one]⟩
    · right
      exact ⟨MvPoly.constIn i cmp' u, by
        rw [hb', ← MvPoly.constIn_mul, hu, MvPoly.constIn_one]⟩

end Cheap

section Kron

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  [IsMonomialOrder cmp]

/-- An integer dividing `1` squares to `1`, so it is `±1`. -/
private theorem int_unit {c : Int} (h : c ∣ 1) : c * c = 1 := by
  obtain ⟨k, hk⟩ := h
  have habs := congrArg Int.natAbs hk
  rw [Int.natAbs_mul] at habs
  have hc : c.natAbs = 1 := (Nat.eq_one_of_mul_eq_one_right habs.symm)
  rcases Int.natAbs_eq c with h | h <;> rw [h, hc] <;> decide

/-- The constant embedding `Int → MvPoly` is multiplicative. -/
private theorem mvC_mul (a b : Int) :
    (MvPoly.C a : MvPoly (n + 1) Int cmp) * MvPoly.C b = MvPoly.C (a * b) := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_C_mul, MvPoly.coeff_C, MvPoly.coeff_C]
  split <;> simp

/-- The constant embedding sends `1` to `1`. -/
private theorem mvC_one : (MvPoly.C 1 : MvPoly (n + 1) Int cmp) = 1 := rfl

/-- A constant whose content divides one is a unit. -/
theorem unit_of_C {p : MvPoly (n + 1) Int cmp} {x : Int} (hp : p = MvPoly.C x)
    (hc : MvPoly.content p ∣ 1) : ∃ u, p * u = 1 := by
  have hd : ∀ m, x ∣ MvPoly.coeff m p := by
    intro m
    rw [hp, MvPoly.coeff_C]
    split
    · exact Int.dvd_refl x
    · exact Int.dvd_zero x
  have hx : x ∣ 1 := Int.dvd_trans (MvPoly.dvd_scalarContent p x hd) hc
  exact ⟨MvPoly.C x, by rw [hp, mvC_mul, int_unit hx, mvC_one]⟩

/-- A constant polynomial is supported in every degree box. -/
theorem boxSupp_C (d : Fin (n + 1) → Nat) (c : Int) :
    BoxSupp d (MvPoly.C c : MvPoly (n + 1) Int cmp) := by
  intro m hm
  rw [MvPoly.mem_monomials_iff, MvPoly.coeff_C] at hm
  split at hm
  · rename_i h
    subst h
    intro i
    rw [Mono.getElem_zero]
    exact Nat.zero_le _
  · exact absurd rfl hm

/-- Scaling by an integer preserves support in a degree box. -/
theorem boxSupp_C_mul (d : Fin (n + 1) → Nat) (c : Int)
    {p : MvPoly (n + 1) Int cmp} (hp : BoxSupp d p) :
    BoxSupp d (MvPoly.C c * p) := by
  intro m hm
  apply hp
  rw [MvPoly.mem_monomials_iff] at hm ⊢
  rw [MvPoly.coeff_C_mul] at hm
  intro h0
  rw [h0, Int.mul_zero] at hm
  exact hm rfl

/-- Kronecker substitution with the radix weights of `d` is injective on polynomials
supported in the box `d`, so equalities of images can be pulled back. -/
theorem kron_inj (d : Fin (n + 1) → Nat) {p q : MvPoly (n + 1) Int cmp}
    (hp : BoxSupp d p) (hq : BoxSupp d q)
    (h : kronWith (radixWeights d) p = kronWith (radixWeights d) q) : p = q := by
  have hp' := unKron_kron (cmp := cmp) d hp
  rw [h, unKron_kron d hq] at hp'
  exact (Option.some.inj hp').symm

/-- The Kronecker image of a nonzero polynomial supported in the box `d` is nonzero. -/
theorem kron_ne_zero (d : Fin (n + 1) → Nat) {p : MvPoly (n + 1) Int cmp}
    (hp : BoxSupp d p) (h0 : p ≠ 0) : kronWith (radixWeights d) p ≠ 0 := by
  intro hk
  apply h0
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_zero]
  by_cases hm : InBox d m
  · rw [← coeff_kron_box d hp hm, hk, DensePoly.coeff_zero]
  · exact MvPoly.coeff_eq_zero_of_not_mem m p (fun h => hm (hp m h))

/-- Coefficients of a constant multiple of an integer polynomial. -/
private theorem coeff_C_mul_zpoly (c : Int) (Q : ZPoly) (j : Nat) :
    (DensePoly.C c * Q).coeff j = c * Q.coeff j := by
  rw [ZPoly.C_mul_eq_scale, DensePoly.coeff_scale_semiring]

/-- Choosing exponent zero for every univariate factor gives the empty product `1`. -/
theorem kronProd_zero : ∀ (uni : List (ZPoly × Nat)),
    kronProd uni (List.replicate uni.length 0) = 1
  | [] => rfl
  | _ :: entries => by
      rw [List.length_cons, List.replicate_succ, kronProd, kronProd_zero entries]
      exact Lean.Grind.Semiring.mul_one _

/-- The mathematical core of Kronecker certificate replay. -/
theorem irred_of_kron (d : Fin (n + 1) → Nat)
    {g : MvPoly (n + 1) Int cmp} {scalar : Int} {uni : List (ZPoly × Nat)}
    (hd : ∀ i, d i = MvPoly.degreeOf i g)
    (hcont : MvPoly.content g = 1) (hvars : g.vars ≠ [])
    (hprod : uniProduct scalar uni = kronWith (radixWeights d) g)
    (hcand : ∀ ks ∈ properExponentVectors uni,
      candidateRejected d (radixWeights d) (radixSize d) g uni ks = true)
    (ho : ∀ F ∈ uni.map Prod.fst, MvHensel.Irred F) :
    MvHensel.Irred g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    apply hvars
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    rw [MvPoly.mem_vars_iff] at hi
    exact hi (degreeOf_eq_zero_of_unit i hu)
  intro a b hab
  apply Classical.byContradiction
  intro hnot
  have hna : ¬∃ u, a * u = 1 := fun h => hnot (Or.inl h)
  have hnb : ¬∃ u, b * u = 1 := fun h => hnot (Or.inr h)
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, MvPoly.content_zero] at hcont
    exact absurd hcont (by decide)
  obtain ⟨ha0, hb0⟩ := ne_zero_of_mul_ne_zero (hab ▸ hg0)
  have hboxOf : ∀ {p q : MvPoly (n + 1) Int cmp}, g = p * q → p ≠ 0 → q ≠ 0 →
      BoxSupp d p := by
    intro p q hpq hp0 hq0 m hm i
    have h1 := MvPoly.degreeOf_monomial_le i p hm
    have h2 := MvHensel.degreeOf_mul i hp0 hq0
    rw [← hpq, ← hd i] at h2
    change Mono.degreeOf i m ≤ _ at h1
    unfold Mono.degreeOf at h1
    omega
  have hboxa : BoxSupp d a := hboxOf hab ha0 hb0
  have hboxb : BoxSupp d b := hboxOf (by rw [hab]; exact MvPoly.mul_comm a b) hb0 ha0
  have hca : MvPoly.content a ∣ 1 :=
    ⟨MvPoly.content b, by rw [← MvPoly.content_mul, ← hab, hcont]⟩
  have hcb : MvPoly.content b ∣ 1 :=
    ⟨MvPoly.content a, by
      rw [Int.mul_comm, ← MvPoly.content_mul, ← hab, hcont]⟩
  have hirr : ∀ entry ∈ uni, MvHensel.Irred entry.1 :=
    fun e he => ho e.1 (List.mem_map_of_mem he)
  have hk : kronWith (radixWeights d) a * kronWith (radixWeights d) b =
      DensePoly.C scalar * kronProd uni (uni.map Prod.snd) := by
    rw [← kronWith_mul, ← hab, ← hprod, uniProduct_eq]
  have hboxg : BoxSupp d g := by
    intro m hm i
    have h1 := MvPoly.degreeOf_monomial_le i g hm
    rw [← hd i] at h1
    exact h1
  have hknz : kronWith (radixWeights d) a * kronWith (radixWeights d) b ≠ 0 := by
    rw [← kronWith_mul, ← hab]
    exact kron_ne_zero d hboxg hg0
  obtain ⟨ks, hks, c, hc⟩ := factor_kronProd uni hirr _ _ scalar hk hknz
  have hcd : ∀ m, c ∣ MvPoly.coeff m a := by
    intro m
    by_cases hm : InBox d m
    · rw [← coeff_kron_box d hboxa hm, hc, coeff_C_mul_zpoly]
      exact Int.dvd_mul_right c _
    · rw [MvPoly.coeff_eq_zero_of_not_mem m a (fun h => hm (hboxa m h))]
      exact Int.dvd_zero c
  have hcc : c * c = 1 :=
    int_unit (Int.dvd_trans (MvPoly.dvd_scalarContent a c hcd) hca)
  have hCC : (MvPoly.C c : MvPoly (n + 1) Int cmp) * MvPoly.C c = 1 := by
    rw [mvC_mul, hcc, mvC_one]
  have hDCC : DensePoly.C c * DensePoly.C c = 1 := by
    rw [← denseC_mul, hcc]
    rfl
  let a' : MvPoly (n + 1) Int cmp := MvPoly.C c * a
  have haa' : a = MvPoly.C c * a' := by
    change a = MvPoly.C c * (MvPoly.C c * a)
    grind
  have hka' : kronWith (radixWeights d) a' = kronProd uni ks := by
    change kronWith (radixWeights d) (MvPoly.C c * a) = _
    rw [kronWith_mul, kronWith_C, hc]
    grind
  have hboxa' : BoxSupp d a' := boxSupp_C_mul d c hboxa
  have hun : unKronWith? (cmp := cmp) d (radixWeights d) (radixSize d)
      (kronProd uni ks) = some a' := hka' ▸ unKron_kron d hboxa'
  have hzero : ks ≠ List.replicate uni.length 0 := by
    intro hks0
    apply hna
    apply unit_of_C (x := c) _ hca
    apply kron_inj d hboxa (boxSupp_C d c)
    rw [hc, hks0, kronProd_zero, kronWith_C]
    exact Lean.Grind.Semiring.mul_one _
  have hfull : ks ≠ uni.map Prod.snd := by
    intro hks1
    apply hnb
    apply unit_of_C (x := c * scalar) _ hcb
    apply kron_inj d hboxb (boxSupp_C d _)
    rw [kronWith_C, denseC_mul]
    have hF0 : kronProd uni (uni.map Prod.snd) ≠ 0 := by
      intro h0
      apply hknz
      rw [hk, h0]
      grind
    rw [hc, hks1] at hk
    have h2 : kronProd uni (uni.map Prod.snd) *
        (DensePoly.C c * kronWith (radixWeights d) b) =
        kronProd uni (uni.map Prod.snd) * DensePoly.C scalar := by
      grind
    have h3 := zpoly_cancel hF0 h2
    grind
  have hprop : ks ∈ properExponentVectors uni := by
    unfold properExponentVectors
    rw [List.mem_filter]
    exact ⟨hks, by simp [hzero, hfull]⟩
  have hrej := hcand ks hprop
  unfold candidateRejected at hrej
  rw [candidateProduct?_eq uni ks (length_of_mem_exponentVectors hks)] at hrej
  simp only at hrej
  rw [hun] at hrej
  simp only at hrej
  have hvars' : a'.vars.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro hv
    apply hna
    have hv' : a'.vars = [] := List.isEmpty_iff.mp hv
    apply unit_of_C (x := c * MvPoly.coeff Mono.zero a') _ hca
    rw [haa', MvPoly.eq_C_of_vars_eq_nil a' hv', mvC_mul]
    rw [← MvPoly.eq_C_of_vars_eq_nil a' hv']
  rw [hvars'] at hrej
  have ha'0 : a' ≠ 0 := by
    intro h0
    apply ha0
    rw [haa', h0, MvPoly.mul_zero]
  have hga' : g = (MvPoly.C c * b) * a' := by
    rw [hab, haa']
    grind
  have hdiv := (MvPoly.divExact?_eq ha'0).mpr hga'
  rw [hdiv] at hrej
  simp only [Bool.false_eq_true, ite_false] at hrej
  unfold checkSplitCore at hrej
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_eq_false_iff_ne] at hrej
  rcases hrej with (hne | hu) | hu
  · exact hne (by rw [hga']; exact MvPoly.mul_comm _ _)
  · obtain ⟨u, hu⟩ := (MvPoly.polyIsUnit_iff a').mp hu
    exact hna ⟨MvPoly.C c * u, by
      change MvPoly.C c * a * u = 1 at hu
      grind⟩
  · obtain ⟨u, hu⟩ := (MvPoly.polyIsUnit_iff _).mp hu
    exact hnb ⟨MvPoly.C c * u, by grind⟩

end Kron

/-- Replay of a complete Kronecker certificate. -/
theorem checkKronecker_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {scalar : Int} {uni : List (ZPoly × Nat)}
    (h : checkKronecker g scalar uni = true)
    (ho : ∀ F ∈ uni.map Prod.fst, MvHensel.Irred F) :
    MvHensel.Irred g := by
  unfold checkKronecker checkKroneckerWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hcont, hvars⟩, hprod⟩, _⟩, _⟩, hcand⟩ := h
  cases n with
  | zero =>
      exfalso
      apply hvars
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i
      exact Fin.elim0 i
  | succ n =>
      exact irred_of_kron _ (fun i => by simp [kronDegrees]) hcont hvars
        hprod hcand ho

/-- `checkIrred_sound`, by induction on the certificate: each constructor
reduces irreducibility to its replayed side conditions and, for `embed`, to
the lower-arity certificate. -/
private theorem checkIrred_sound_aux : ∀ {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {cert : IrredCert n cmp},
    checkIrred g cert = true →
    (∀ F ∈ obligations g cert, MvHensel.Irred F) → MvHensel.Irred g
  | _, _, _, g, @IrredCert.degreeOne _ _ _ _ i cmp' order prim, h, _ => by
      letI : IsMonomialOrder cmp' := order
      simp only [checkIrred, Bool.and_eq_true, decide_eq_true_eq] at h
      exact irred_of_degreeOne i cmp' h.1
        (checkPrimitive_primIn i cmp' g prim
          (by simp only [checkPrimitive, Bool.and_eq_true, decide_eq_true_eq]; exact h.2))
  | _, _, _, g, @IrredCert.image _ _ _ _ i cmp' order point prim, h, ho => by
      letI : IsMonomialOrder cmp' := order
      simp only [checkIrred, Bool.and_eq_true, decide_eq_true_eq] at h
      exact irred_of_imageCert i cmp' point h.1.1 h.1.2
        (checkPrimitive_primIn i cmp' g prim
          (by simp only [checkPrimitive, Bool.and_eq_true, decide_eq_true_eq]; exact h.2))
        (ho _ (by simp [obligations]))
  | _, _, _, g, @IrredCert.embed _ _ _ _ i cmp' order sub cert, h, ho => by
      letI : IsMonomialOrder cmp' := order
      simp only [checkIrred, Bool.and_eq_true, beq_iff_eq] at h
      have hsub := checkIrred_sound_aux h.2 (by simpa [obligations] using ho)
      rw [h.1]
      exact irred_constIn i cmp' hsub
  | m, _, _, g, @IrredCert.kronecker _ _ _ _ scalar uni, h, ho => by
      have heq : checkIrred g (.kronecker scalar uni) =
          checkKronecker g scalar uni := by cases m <;> rfl
      have hob : obligations g (.kronecker scalar uni) = uni.map Prod.fst := by
        cases m <;> rfl
      exact checkKronecker_sound (heq ▸ h) (hob ▸ ho)

/-- Checked certificate replay, together with its declared univariate
obligations, implies Mathlib-free irreducibility. -/
theorem checkIrred_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {cert : IrredCert n cmp}
    (h : checkIrred g cert = true)
    (ho : ∀ F ∈ obligations g cert, MvHensel.Irred F) :
    MvHensel.Irred g :=
  checkIrred_sound_aux h ho

/-! # Reducibility witnesses -/

/-- Replay a factorization and reject a unit on either side. -/
@[reducible] def checkSplit {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (g : MvPoly n Int cmp) (split : Split n cmp) : Bool :=
  checkSplitCore g split

/-- Cheap split replay directly refutes irreducibility. -/
theorem checkSplit_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {split : Split n cmp}
    (h : checkSplit g split = true) : ¬ MvHensel.Irred g := by
  simp only [checkSplit, checkSplitCore, Bool.and_eq_true, beq_iff_eq] at h
  intro hirred
  rcases hirred.2 split.left split.right h.1.1.symm with hleft | hright
  · have hnot := h.1.2
    rw [(MvPoly.polyIsUnit_iff split.left).2 hleft] at hnot
    contradiction
  · have hnot := h.2
    rw [(MvPoly.polyIsUnit_iff split.right).2 hright] at hnot
    contradiction

/-! # Complete decompositions -/

/-- Replay each certificate against the decomposition entry at the same position; lists
of different lengths are rejected. -/
@[reducible] def checkCerts {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] :
    List (Factor n cmp) → List (IrredCert n cmp) → Bool
  | [], [] => true
  | entry :: entries, cert :: certs =>
      checkIrred entry.factor cert && checkCerts entries certs
  | _, _ => false

/-- Positional certificate replay proves irreducibility of every paired
decomposition entry. -/
private theorem checkCerts_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] :
    ∀ {factors : List (Factor n cmp)} {certs : List (IrredCert n cmp)},
      checkCerts factors certs = true →
      (∀ pair ∈ factors.zip certs,
        ∀ F ∈ obligations pair.1.factor pair.2, MvHensel.Irred F) →
      ∀ entry ∈ factors, MvHensel.Irred entry.factor
  | [], [], _, _, _, hentry => by contradiction
  | [], _ :: _, h, _, _, _ => by contradiction
  | _ :: _, [], h, _, _, _ => by contradiction
  | entry :: entries, cert :: certs, h, ho, factor, hfactor => by
      simp only [checkCerts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hfactor with heq | hfactor
      · subst factor
        apply checkIrred_sound h.1
        intro F hF
        exact ho (entry, cert) (List.mem_cons_self ..) F hF
      · apply checkCerts_sound h.2
        · intro pair hpair F hF
          exact ho pair (by simp [hpair]) F hF
        · exact hfactor

/-- Structural distinctness replay yields pairwise-distinct factor keys. -/
private theorem distinctFactors_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] :
    ∀ {factors : List (Factor n cmp)}, distinctFactors factors = true →
      factors.Pairwise fun left right => left.factor ≠ right.factor
  | [], _ => .nil
  | entry :: entries, h => by
      simp only [distinctFactors, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      exact .cons h.1 (distinctFactors_sound h.2)

/-- Normalized distinct factors cannot differ by an integer unit. -/
private theorem normalizedDistinct_nonassociate {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] :
    ∀ {factors : List (Factor n cmp)},
      (∀ entry ∈ factors, checkFactor entry = true) →
      (factors.Pairwise fun left right => left.factor ≠ right.factor) →
      factors.Pairwise fun left right =>
        ∀ u : Int, u * u = 1 → left.factor ≠ right.factor * C u
  | [], _, _ => .nil
  | entry :: entries, hcheck, .cons head tail => by
      apply List.Pairwise.cons
      · intro right hright u hu heq
        have hleftCheck := hcheck entry (List.mem_cons_self ..)
        have hrightCheck := hcheck right (List.mem_cons_of_mem _ hright)
        simp only [checkFactor, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hleftCheck hrightCheck
        have huPoly : polyIsUnit (C u : MvPoly n Int cmp) = true := by
          apply (polyIsUnit_iff _).mpr
          refine ⟨C u, ?_⟩
          change monomial Mono.zero u * monomial Mono.zero u = 1
          rw [monomial_mul_monomial, Mono.zero_mul, hu]
          rfl
        apply head right hright
        calc
          entry.factor = polyNormalize entry.factor :=
            hleftCheck.1.2.symm
          _ = polyNormalize (right.factor * C u) :=
            congrArg polyNormalize heq
          _ = polyNormalize right.factor * polyNormalize (C u) :=
            polyNormalize_mul _ _
          _ = right.factor * 1 := by
            rw [hrightCheck.1.2, polyNormalize_unit _ huPoly]
          _ = right.factor := MvPoly.mul_one _
      · apply normalizedDistinct_nonassociate
        · intro factor hfactor
          exact hcheck factor (List.mem_cons_of_mem _ hfactor)
        · exact tail

/-- Reject zero, replay the decomposition, and pair every factor with exactly
one irreducibility certificate. -/
@[reducible] def checkComplete {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f : MvPoly n Int cmp) (complete : Complete n cmp) : Bool :=
  decide (f ≠ 0) &&
    checkDecomp f complete.decomp &&
    decide (complete.certs.length = complete.decomp.factors.length) &&
    checkCerts complete.decomp.factors complete.certs

/-- Detect the expensive constructor through embedded certificates as well as
at the outermost arity. -/
@[reducible] def IrredCert.noKronecker : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} →
    [IsMonomialOrder cmp] → IrredCert n cmp → Bool
  | _, _, _, @IrredCert.degreeOne _ _ _ _ _ _ _ _ => true
  | _, _, _, @IrredCert.image _ _ _ _ _ _ _ _ _ => true
  | _, _, _, @IrredCert.embed lowerN _ _ _ _ lowerCmp lowerOrder _ cert =>
      @IrredCert.noKronecker lowerN lowerCmp lowerOrder cert
  | _, _, _, @IrredCert.kronecker _ _ _ _ _ _ => false

/-- True exactly when all certificates use only the cheap replay routes. -/
@[reducible] def NoKronecker {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (complete : Complete n cmp) : Bool :=
  complete.certs.all IrredCert.noKronecker

/-- A product decomposition into normalized, pairwise nonassociated
irreducible factors, up to the retained integer content. -/
def IsFactorizationOf {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f : MvPoly n Int cmp) (D : Decomp n cmp) : Prop :=
  f ≠ 0 ∧
    IsDecompOf f D ∧
    (∀ entry ∈ D.factors, MvHensel.Irred entry.factor) ∧
    D.factors.Pairwise fun left right =>
      ∀ u : Int, u * u = 1 → left.factor ≠ right.factor * C u

/-- Accepted complete data tied to its checked subject. -/
structure CheckedComplete {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f : MvPoly n Int cmp) where
  /-- The decomposition with its irreducibility certificates. -/
  raw : Complete n cmp
  /-- `raw` passes complete replay against `f`. -/
  valid : checkComplete f raw = true

/-- Complete checker replay plus the declared univariate obligations gives a
factorization into irreducibles. -/
theorem checkComplete_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f : MvPoly n Int cmp} {complete : Complete n cmp}
    (h : checkComplete f complete = true)
    (ho : ∀ pair ∈ complete.decomp.factors.zip complete.certs,
      ∀ F ∈ obligations pair.1.factor pair.2, MvHensel.Irred F) :
    IsFactorizationOf f complete.decomp := by
  simp only [checkComplete, Bool.and_eq_true, decide_eq_true_eq] at h
  have hdecomp := checkDecomp_sound (f := f) (D := complete.decomp) (by
    simp only [checkDecomp, Bool.and_eq_true]
    exact h.1.1.2)
  have hcheckDecomp := h.1.1.2
  have hcheck := h.2
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheckDecomp
  have hcheckFactor : ∀ entry ∈ complete.decomp.factors,
      checkFactor entry = true := by
    intro entry hentry
    have hentryCheck := hcheckDecomp.1.2 entry hentry
    simp only [checkFactor, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    simpa only [beq_iff_eq, decide_eq_true_eq] using hentryCheck
  refine ⟨h.1.1.1, hdecomp,
    checkCerts_sound hcheck ho, ?_⟩
  exact normalizedDistinct_nonassociate hcheckFactor
    (distinctFactors_sound hcheckDecomp.2)

/-! # Kronecker decision contracts -/

/-- On its intended primitive, nonconstant domain, an irreducible verdict
replays and reduces the conclusion to the carried univariate obligations. -/
theorem kronDecide_irreducible {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {cert : IrredCert n cmp}
    (hprim : MvPoly.content g = 1) (hnonconst : ¬ MvPoly.IsConst g)
    (h : kronDecide g = .irreducible cert)
    (ho : ∀ F ∈ obligations g cert, MvHensel.Irred F) :
    MvHensel.Irred g := by
  rcases kronDecide_checks hprim hnonconst h with
    ⟨scalar, uni, hcert, hcheck⟩
  cases hcert
  refine checkIrred_sound (cert := .kronecker scalar uni) ?_ ?_
  · have heq : checkIrred g (.kronecker scalar uni) =
        checkKronecker g scalar uni := by
        cases n <;> rfl
    exact heq.trans hcheck
  · exact ho

/-- Reducible verdicts retain the exact divisor found by the sweep. -/
theorem kronDecide_reducible {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {g : MvPoly n Int cmp} {split : Split n cmp}
    (h : kronDecide g = .reducible split) : checkSplit g split = true := by
  exact kronDecide_split h

end Hex.MvFactor
