/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGFqTheory.Minimality.Norm

public section

/-!
From rejection certificates to `IsConway`.

`Refuted p n r₀ step j₀ j₁` says that no candidate of rank `r₀ + step * j`
with `j₀ ≤ j < j₁` is admissible. Blocks of accepted codes give `Refuted`
facts (`refuted_of_check`), which chain (`Refuted.trans`). If every
admissible polynomial has rank `≡ r₀` modulo `step` and the candidates below
the rank of an admissible `g` are refuted, then `g` is the Conway polynomial
(`isConway_of_refuted`). Degree one uses `r₀ = 0` and `step = 1`; higher
degrees use `step = p` and `r₀` the rank of `C(p, 1)`, by
`rank_mod_of_admissible`.

`admissible_of_entry` assembles `Admissible` for a committed table entry from
its primitivity certificate and the compatibility certificates with its
divisor entries.
-/

namespace HexGFqTheory

namespace Minimality

open Polynomial Hex Hex.Conway Hex.Conway.Reject HexPolyFpTheory

variable {p : ℕ} [Hex.ZMod64.Bounds p]

variable (p) in
/-- No candidate of rank `r₀ + step * j` with `j₀ ≤ j < j₁` is admissible. -/
@[expose] def Refuted (n r₀ step j₀ j₁ : ℕ) : Prop :=
  ∀ j, j₀ ≤ j → j < j₁ → ¬ Admissible p n (below p n) (ofRank p n (r₀ + step * j))

variable (p) in
/-- The divisor entries `(m, r)` that codes may cite are Conway polynomials. -/
@[expose] def Lower (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∀ mr ∈ L, 0 < mr.1 ∧ mr.1 ∣ n ∧ mr.1 < n ∧ IsConway p mr.1 (ofRank p mr.1 mr.2)

theorem lower_nil {n : ℕ} : Lower p n [] := by
  simp [Lower]

theorem lower_cons {n m r : ℕ} {L : List (ℕ × ℕ)} {g : FpPoly p} (hm : 0 < m) (hmn : m ∣ n)
    (hlt : m < n) (hC : IsConway p m g) (hr : rank m g = r) (hL : Lower p n L) :
    Lower p n ((m, r) :: L) := by
  intro mr hmr
  rcases List.mem_cons.mp hmr with rfl | hmr
  · have A := ((isConway_iff m g).mp hC).1
    rw [← hr, ofRank_rank A.monic A.degree]
    exact ⟨hm, hmn, hlt, hC⟩
  · exact hL mr hmr

theorem refuted_of_check [Hex.ZMod64.PrimeModulus p] (hp : Hex.Nat.Prime p)
    {n r₀ step j j₁ : ℕ} {L : List (ℕ × ℕ)}
    (hL : Lower p n L) {codes : List ℕ} (h : checkRange p n L r₀ step j codes = true)
    (hlen : j + codes.length = j₁) : Refuted p n r₀ step j j₁ := by
  intro i hi hlt
  have := checkRange_sound hp hL h (i - j) (by omega)
  rwa [show j + (i - j) = i by omega] at this

theorem Refuted.trans {n r₀ step a b c : ℕ} (h₁ : Refuted p n r₀ step a b)
    (h₂ : Refuted p n r₀ step b c) : Refuted p n r₀ step a c := fun j ha hc =>
  if hb : j < b then h₁ j ha hb else h₂ j (by omega) hc

theorem Refuted.of_eq {n r₀ step a b c : ℕ} (h : Refuted p n r₀ step a b) (hb : b = c) :
    Refuted p n r₀ step a c :=
  hb ▸ h

theorem refuted_zero {n r₀ step : ℕ} : Refuted p n r₀ step 0 0 := fun _ _ h =>
  absurd h (Nat.not_lt_zero _)

/-- An admissible `g` all of whose earlier candidates in the residue class of
admissible ranks are refuted is the Conway polynomial. -/
theorem isConway_of_refuted {n r₀ step : ℕ} {g : FpPoly p} (A : Admissible p n (below p n) g)
    (hmod : ∀ h, Admissible p n (below p n) h → rank n h % step = r₀)
    (hR : Refuted p n r₀ step 0 (rank n g / step)) : IsConway p n g := by
  rw [isConway_iff]
  refine ⟨A, fun h B => ?_⟩
  refine Nat.le_of_not_lt fun hlt => ?_
  have hg := Nat.mod_add_div (rank n g) step
  have hh := Nat.mod_add_div (rank n h) step
  rw [hmod g A] at hg
  rw [hmod h B] at hh
  have hj : rank n h / step < rank n g / step := by
    refine Nat.lt_of_not_le fun hge => ?_
    have := Nat.mul_le_mul_left step hge
    omega
  apply hR _ (Nat.zero_le _) hj
  rw [hh, ofRank_rank B.monic B.degree]
  exact B

variable [Hex.ZMod64.PrimeModulus p]

omit [Hex.ZMod64.PrimeModulus p] in
/-- Degree one: every earlier rank is refuted. -/
theorem isConway_one {g : FpPoly p} (A : Admissible p 1 (below p 1) g)
    (hR : Refuted p 1 0 1 0 (rank 1 g)) : IsConway p 1 g :=
  isConway_of_refuted A (fun _ _ => Nat.mod_one _) (by rwa [Nat.div_one])

/-- Higher degree: the earlier ranks congruent to that of `C(p, 1)` are refuted. -/
theorem isConway_succ (hp : Hex.Nat.Prime p) {n : ℕ} (hn : 1 < n) {c g : FpPoly p}
    (hc : IsConway p 1 c) (A : Admissible p n (below p n) g)
    (hR : Refuted p n (rank 1 c) p 0 (rank n g / p)) : IsConway p n g := by
  have hc1 := ((isConway_iff 1 c).mp hc).1
  have ha : rank 1 c < p := by
    have := rank_lt (p := p) hp.one_lt 1 c
    rwa [pow_one] at this
  rw [← ofRank_rank hc1.monic hc1.degree] at hc
  exact isConway_of_refuted A (fun _ B => rank_mod_of_admissible hp hn ha hc B) hR

/-! # Admissibility of committed entries -/

/-- A primitivity certificate gives `IsPrimitive`. -/
theorem isPrimitive_of_primitive {n : ℕ} (h : SupportedEntry p n) {qs es : List ℕ}
    (hP : Primitive p n h qs es) :
    IsPrimitive n (conwayPoly p n h) (conwayPoly_monic p n h) := by
  have hord := orderOf_gen_of_primitive h hP
  set α := ofPolyHom (conwayPoly p n h) (conwayPoly_nonconstant p n h) h.prime
    (conwayPoly_irreducible p n h) FpPoly.X
  have hα : orderOf α = p ^ n - 1 := hord
  have hres : ∀ d, ofPolyHom (conwayPoly p n h) (conwayPoly_nonconstant p n h) h.prime
      (conwayPoly_irreducible p n h) (residue (conwayPoly p n h) (conwayPoly_monic p n h) d) =
        α ^ d := ofPolyHom_residue (conwayPoly_monic p n h)
  refine ⟨?_, fun d hd0 hdN heq => ?_⟩
  · rw [← residue_eq_one_iff (conwayPoly_monic p n h), hres, ← hα]
    exact pow_orderOf_eq_one α
  · have h1 : α ^ d = 1 := (hres d).symm.trans ((congrArg _ heq).trans (map_one _))
    have := orderOf_le_of_pow_eq_one hd0 h1
    omega

/-- A compatibility certificate gives `IsCompatible`. -/
theorem isCompatible_of_compat {m n : ℕ} (hm : SupportedEntry p m) (hn : SupportedEntry p n)
    (hc : Compatible p m n hm hn) (hm0 : 0 < m) (hmn : m ∣ n) :
    IsCompatible m n (conwayPoly p m hm) (conwayPoly p n hn) (conwayPoly_monic p n hn) := by
  set g := conwayPoly p n hn
  have hmon := conwayPoly_monic p n hn
  set φ := ofPolyHom g (conwayPoly_nonconstant p n hn) hn.prime (conwayPoly_irreducible p n hn)
  have hzero : compose (conwayPoly p m hm) (normX g hmon m (n / m)) g hmon = 0 :=
    beq_iff_eq.mp hc
  have hnorm : φ (normX g hmon m (n / m)) = φ FpPoly.X ^ ((p ^ n - 1) / (p ^ m - 1)) :=
    by
    rw [← map_pow, ← HexPolyFpTheory.linearPow_eq_pow]
    apply (Hex.GFq.ofPoly_eq_ofPoly_iff_reduceMod_eq hn _ _).2
    have hnorm := Hex.Conway.subfieldGen_eq_norm hn hm0 hmn
    unfold Hex.Conway.subfieldGen at hnorm
    have hpow := Hex.FpPoly.Quotient.reduce_linearPow_eq_pow
      (g := g) (hmonic := hmon) (hg_pos := conwayPoly_degree_pos p n hn)
      Hex.FpPoly.X ((p ^ n - 1) / (p ^ m - 1))
    have hval := congrArg Hex.FpPoly.Quotient.val (hnorm.trans hpow.symm)
    simp only [Hex.FpPoly.Quotient.reduce_val] at hval
    have hr (y : FpPoly p) : Hex.GFqRing.reduceMod g y = FpPoly.modByMonic g y hmon := by
      rw [FpPoly.modByMonic, DensePoly.modByMonic_eq_mod]
      rfl
    rw [hr, hr]
    exact hval
  have himg : φ (compose (conwayPoly p m hm) (residue g hmon ((p ^ n - 1) / (p ^ m - 1))) g hmon)
      = 0 := by
    rw [ofPolyHom_compose hmon, ofPolyHom_residue hmon, ← hnorm, ← ofPolyHom_compose hmon, hzero]
    exact map_zero _
  have hred : ∀ c b : FpPoly p,
      Hex.GFqRing.reduceMod g (compose c b g hmon) = compose c b g hmon := by
    intro c b
    rw [compose_eq, ← FpPoly.composeModMonic_eq_composeModMonicImpl,
      FpPoly.composeModMonic_eq_modByMonic_compose,
      show ∀ y, FpPoly.modByMonic g y hmon = Hex.GFqRing.reduceMod g y from
        fun y => by rw [FpPoly.modByMonic, DensePoly.modByMonic_eq_mod]; rfl]
    exact Hex.GFqRing.reduceMod_idem g _
  have hrepr := congrArg Hex.GFqField.repr himg
  rw [ofPolyHom_apply, Hex.GFqField.repr_ofPoly, Hex.GFqField.repr_zero,
    GFqRing.reduceMod_zero _ (conwayPoly_nonconstant p n hn), hred] at hrepr
  exact hrepr

/-- A divisor entry that is a Conway polynomial and passes the compatibility
check witnesses the compatibility clause at its degree. -/
theorem compat_of_entry {m n : ℕ} (hm : SupportedEntry p m) (hn : SupportedEntry p n)
    (hC : IsConway p m (conwayPoly p m hm)) (hc : Compatible p m n hm hn) (hm0 : 0 < m)
    (hmn : m ∣ n) (hlt : m < n) :
    ∃ c, below p n m c ∧ IsCompatible m n c (conwayPoly p n hn) (conwayPoly_monic p n hn) :=
  ⟨conwayPoly p m hm, by unfold below; rwa [dite_eq_left hlt],
    isCompatible_of_compat hm hn hc hm0 hmn⟩

/-- The proper divisors of `n`, as a list that `decide` can confirm. -/
theorem forall_divisors {n : ℕ} {P : ℕ → Prop} (L : List ℕ)
    (hL : (List.range n).filter (fun d => 0 < d && n % d == 0) = L) (h : ∀ m ∈ L, P m) :
    ∀ m, 0 < m → m ∣ n → m < n → P m := by
  intro m hm hmn hlt
  apply h
  rw [← hL, List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨hlt, hm, Nat.mod_eq_zero_of_dvd hmn⟩

/-- A committed entry is admissible, given its primitivity certificate and a
compatible Conway polynomial at every proper divisor. -/
theorem admissible_of_entry {n : ℕ} (h : SupportedEntry p n) {qs es : List ℕ}
    (hP : Primitive p n h qs es) (L : List ℕ)
    (hL : (List.range n).filter (fun d => 0 < d && n % d == 0) = L)
    (hc : ∀ m ∈ L,
      ∃ c, below p n m c ∧ IsCompatible m n c (conwayPoly p n h) (conwayPoly_monic p n h)) :
    Admissible p n (below p n) (conwayPoly p n h) where
  monic := conwayPoly_monic p n h
  degree := luebeckConwayPolynomial?_degree_eq h.isSupported
  irreducible := conwayPoly_irreducible p n h
  primitive := isPrimitive_of_primitive h hP
  compatible := forall_divisors L hL hc

end Minimality

end HexGFqTheory
