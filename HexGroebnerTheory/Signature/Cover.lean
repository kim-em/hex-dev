/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Signature.Basic

public section

/-! The cover criterion of Gao–Volny–Wang.

A labelled polynomial is a pair of a module term and a polynomial. Its label is
exact when some module element with that signature has the polynomial as its
image. For labelled polynomials `x` and `y` of different ratio `sig/lm`, with
`x` of larger ratio, the J-pair signature is `(L / lm x)·sig x`, where `L` is
the LCM of the leading monomials. A set `G` of exactly labelled polynomials
covers the J-pair of `T` below `L` when some `z ∈ G` with `sig z ∣ T` has
`lm((T / sig z)·z) < L`. The criterion requires `G` to contain, for each
index `i`, a nonzero element of signature `eᵢ` (for instance `(eᵢ, fᵢ)`).

If every regular pair of `G` is covered, or has a signature divisible by the
signature of a syzygy, then `G` is a signature Gröbner basis: every module
element with nonzero image is signature top-reducible by `G`. In particular
the polynomials of `G` form a Gröbner basis of the ideal of the generators.
The proof is well-founded induction on the Schreyer order. -/

namespace HexGroebnerTheory.Signature
open MvPolynomial Term

variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ) {r : ℕ}
  (f : Fin r → MvPolynomial σ K)

/-- A labelled polynomial. -/
structure Label (m : MonomialOrder σ) (f : Fin r → MvPolynomial σ K) where
  /-- The signature label. -/
  sig : Term m f
  /-- The polynomial. -/
  poly : MvPolynomial σ K

/-- `g` has a representation of signature `s`: some module element with
signature `s` has image `g`. This is an exact label; it need not be minimal. -/
@[expose] def Labelled (s : Term m f) (g : MvPolynomial σ K) : Prop :=
  ∃ u, eval f u = g ∧ sig m f u = ↑s

/-- `s` is the signature of a syzygy. -/
@[expose] def Syzygy (s : Term m f) : Prop :=
  ∃ z, eval f z = 0 ∧ sig m f z = ↑s

variable {m f}

/-- The indexed generator `fᵢ` has exact signature `eᵢ`. -/
theorem labelled_single (i : Fin r) : Labelled m f ⟨i, 0⟩ (f i) := by
  classical
  refine ⟨Pi.single i 1, by simp [eval, Pi.single_apply], sig_eq_iff.mpr ⟨?_, ?_⟩⟩
  · simp [coeff]
  · rintro ⟨j, t⟩ h
    by_cases hj : j = i
    · subst hj
      by_cases ht : t = 0
      · subst ht
        exact le_rfl
      · simp [coeff, coeff_one, Ne.symm ht] at h
    · simp [coeff, hj] at h

theorem Labelled.mem {s : Term m f} {g : MvPolynomial σ K} (h : Labelled m f s g) :
    g ∈ Ideal.span (Set.range f) := by
  obtain ⟨u, rfl, -⟩ := h
  exact eval_mem u

/-- Exact labels are closed under monomial multiples. -/
theorem Labelled.mul {s : Term m f} {g : MvPolynomial σ K} (h : Labelled m f s g)
    (a : σ →₀ ℕ) {c : K} (hc : c ≠ 0) : Labelled m f (shift a s) (monomial a c * g) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨Signature.mul a c u, eval_mul a c u, by rw [sig_mul a hc, hu]; rfl⟩

/-- Syzygy signatures are closed under monomial multiples. -/
theorem Syzygy.shift {s : Term m f} (h : Syzygy m f s) (a : σ →₀ ℕ) :
    Syzygy m f (Term.shift a s) := by
  obtain ⟨z, hz, hs⟩ := h
  exact ⟨Signature.mul a 1 z, by rw [eval_mul, hz, mul_zero], by rw [sig_mul a one_ne_zero, hs]; rfl⟩

theorem Syzygy.of_dvd {s s' : Term m f} (h : Syzygy m f s) (hd : s ∣ s') : Syzygy m f s' :=
  shift_sub hd ▸ h.shift _

namespace Label

variable (m f)

/-- `ratio x < ratio y`, that is `lm(y)·sig x < lm(x)·sig y`. -/
@[expose] def RatioLt (x y : Label m f) : Prop :=
  shift (m.degree y.poly) x.sig < shift (m.degree x.poly) y.sig

/-- The LCM of the leading monomials. -/
@[expose] noncomputable def lcm (x y : Label m f) : σ →₀ ℕ := m.degree x.poly ⊔ m.degree y.poly

/-- The J-pair signature `(L / lm x)·sig x`, for `x` the element of larger ratio. -/
@[expose] noncomputable def jsig (x y : Label m f) : Term m f := shift (Label.lcm m f x y - m.degree x.poly) x.sig

variable {m f}

theorem RatioLt.irrefl (x : Label m f) : ¬ RatioLt m f x x := lt_irrefl _

theorem RatioLt.trans {x y z : Label m f} (h : RatioLt m f x y) (h' : RatioLt m f y z) :
    RatioLt m f x z := by
  unfold RatioLt at *
  have h₁ := shift_lt_shift (a := m.degree z.poly) |>.mpr h
  have h₂ := shift_lt_shift (a := m.degree x.poly) |>.mpr h'
  rw [← shift_add, ← shift_add] at h₁ h₂
  have h₃ : shift (m.degree z.poly + m.degree x.poly) y.sig <
      shift (m.degree x.poly + m.degree y.poly) z.sig := by
    rwa [add_comm (m.degree z.poly) (m.degree x.poly)]
  have := h₁.trans h₃
  rw [add_comm (m.degree z.poly) (m.degree y.poly), add_comm (m.degree x.poly) (m.degree y.poly),
    shift_add, shift_add] at this
  exact shift_lt_shift.mp this

end Label

open Label

variable (m f)

/-- `G` covers the signature `T` below `L`: some `z ∈ G` with `sig z ∣ T` has
`lm((T / sig z)·z) < L`. The exponent is that leading monomial when
`z.poly ≠ 0`, as in every set the criterion accepts. -/
@[expose] def Covered (G : Set (Label m f)) (T : Term m f) (L : σ →₀ ℕ) : Prop :=
  ∃ z ∈ G, z.sig ∣ T ∧ m.toSyn (T.mono - z.sig.mono + m.degree z.poly) < m.toSyn L

/-- `G` is a signature Gröbner basis: every module element with nonzero image is
signature top-reducible by `G`, possibly singularly. -/
@[expose] def IsSigBasis (G : Set (Label m f)) : Prop :=
  ∀ u : Fin r → MvPolynomial σ K, eval f u ≠ 0 → ∃ y ∈ G, y.poly ≠ 0 ∧
    m.degree y.poly ≤ m.degree (eval f u) ∧
    ↑(shift (m.degree (eval f u) - m.degree y.poly) y.sig) ≤ sig m f u

variable {m f}

/-- A signature Gröbner basis of exactly labelled polynomials is a Gröbner basis. -/
theorem IsSigBasis.groebner {G : Set (Label m f)} (hG : IsSigBasis m f G)
    (exact : ∀ x ∈ G, Labelled m f x.sig x.poly) :
    IsGroebnerBasis m (Label.poly '' G) (Ideal.span (Set.range f)) := by
  refine ⟨?_, fun p hp hp0 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (exact x hx).mem
  · obtain ⟨u, rfl⟩ := exists_eval hp
    obtain ⟨y, hy, hy0, hle, -⟩ := hG u hp0
    exact ⟨y.poly, ⟨y, hy, rfl⟩, hy0, hle⟩

theorem shift_common {a b M : σ →₀ ℕ} (h : a ≤ M) (s : Term m f) :
    shift (a + b) (shift (M - a) s) = shift M (shift b s) := by
  rw [← shift_add, ← shift_add, add_comm a b, add_assoc, add_tsub_cancel_of_le h, add_comm]

/-- Ratios compare as the signatures of the multiples with a common leading
monomial `M`. -/
theorem ratioLt_iff_common {y z : Label m f} {M : σ →₀ ℕ} (hy : m.degree y.poly ≤ M)
    (hz : m.degree z.poly ≤ M) :
    RatioLt m f y z ↔
      shift (M - m.degree y.poly) y.sig < shift (M - m.degree z.poly) z.sig := by
  rw [← shift_lt_shift (a := m.degree y.poly + m.degree z.poly), shift_common hy,
    add_comm, shift_common hz, shift_lt_shift, RatioLt]

/-- Equal ratios, as for `ratioLt_iff_common`. -/
theorem ratio_eq_iff_common {y z : Label m f} {M : σ →₀ ℕ} (hy : m.degree y.poly ≤ M)
    (hz : m.degree z.poly ≤ M) :
    shift (m.degree z.poly) y.sig = shift (m.degree y.poly) z.sig ↔
      shift (M - m.degree y.poly) y.sig = shift (M - m.degree z.poly) z.sig := by
  conv_rhs => rw [← (shift_injective (m.degree y.poly + m.degree z.poly)).eq_iff, shift_common hy,
    add_comm, shift_common hz, (shift_injective M).eq_iff]

/-- For signatures dividing a common `T`, larger ratio means a smaller leading
monomial of the multiple with signature `T`. -/
theorem ratioLt_iff_dvd {y z : Label m f} {T : Term m f} (hy : y.sig ∣ T) (hz : z.sig ∣ T) :
    RatioLt m f y z ↔ m.toSyn (T.mono - z.sig.mono + m.degree z.poly) <
      m.toSyn (T.mono - y.sig.mono + m.degree y.poly) := by
  set a := T.mono - y.sig.mono
  set b := T.mono - z.sig.mono
  have ey : shift (a + b) (shift (m.degree z.poly) y.sig) = shift (b + m.degree z.poly) T := by
    rw [← shift_sub hy, ← shift_add, ← shift_add]
    change shift _ _ = shift (_ + a) _
    congr 1
    abel
  have ez : shift (a + b) (shift (m.degree y.poly) z.sig) = shift (a + m.degree y.poly) T := by
    rw [← shift_sub hz, ← shift_add, ← shift_add]
    change shift _ _ = shift (_ + b) _
    congr 1
    abel
  rw [RatioLt, ← shift_lt_shift (a := a + b), ey, ez,
    shift_lt_shift_left]

/-- Equal ratios, as for `ratioLt_iff_dvd`. -/
theorem ratio_eq_iff_dvd {y z : Label m f} {T : Term m f} (hy : y.sig ∣ T) (hz : z.sig ∣ T) :
    shift (m.degree z.poly) y.sig = shift (m.degree y.poly) z.sig ↔
      T.mono - z.sig.mono + m.degree z.poly = T.mono - y.sig.mono + m.degree y.poly := by
  set a := T.mono - y.sig.mono
  set b := T.mono - z.sig.mono
  have ey : shift (a + b) (shift (m.degree z.poly) y.sig) = shift (b + m.degree z.poly) T := by
    rw [← shift_sub hy, ← shift_add, ← shift_add]
    change shift _ _ = shift (_ + a) _
    congr 1
    abel
  have ez : shift (a + b) (shift (m.degree y.poly) z.sig) = shift (a + m.degree y.poly) T := by
    rw [← shift_sub hz, ← shift_add, ← shift_add]
    change shift _ _ = shift (_ + b) _
    congr 1
    abel
  rw [← (shift_injective (a + b)).eq_iff, ey, ez,
    (shift_left_injective T).eq_iff]

theorem Covered.mono {G G' : Set (Label m f)} (h : G ⊆ G') {T : Term m f} {L : σ →₀ ℕ}
    (hc : Covered m f G T L) : Covered m f G' T L := by
  obtain ⟨z, hz, rest⟩ := hc
  exact ⟨z, h hz, rest⟩

/-- **Cover criterion** (Gao–Volny–Wang). Exactly labelled polynomials containing
every indexed generator, whose regular pairs are each covered or have a
signature divisible by a syzygy signature, form a signature Gröbner basis. -/
theorem sigBasis_of_cover {G : Set (Label m f)} {H : Set (Term m f)}
    (exact : ∀ x ∈ G, x.poly ≠ 0 ∧ Labelled m f x.sig x.poly)
    (gens : ∀ i, ∃ x ∈ G, x.sig = ⟨i, 0⟩)
    (syz : ∀ h ∈ H, Syzygy m f h)
    (cover : ∀ x ∈ G, ∀ y ∈ G, RatioLt m f y x →
      (∃ h ∈ H, h ∣ jsig m f x y) ∨ Covered m f G (jsig m f x y) (Label.lcm m f x y)) :
    IsSigBasis m f G := by
  suffices key : ∀ T : Term m f, ∀ u, sig m f u = ↑T → eval f u ≠ 0 → ∃ y ∈ G, y.poly ≠ 0 ∧
      m.degree y.poly ≤ m.degree (eval f u) ∧
      shift (m.degree (eval f u) - m.degree y.poly) y.sig ≤ T by
    intro u hu
    obtain ⟨T, hT⟩ := exists_sig (m := m) (f := f) (u := u) (by rintro rfl; simp [eval] at hu)
    obtain ⟨y, hy, hy0, hle, hs⟩ := key T u hT hu
    exact ⟨y, hy, hy0, hle, hT ▸ WithBot.coe_le_coe.mpr hs⟩
  intro T
  induction T using WellFoundedLT.induction with
  | _ T ih =>
  intro u hT hu
  -- The induction hypothesis for module elements of smaller signature.
  have below : ∀ v, sig m f v < ↑T → eval f v ≠ 0 → ∃ y ∈ G, y.poly ≠ 0 ∧
      m.degree y.poly ≤ m.degree (eval f v) ∧
      shift (m.degree (eval f v) - m.degree y.poly) y.sig < T := by
    intro v hv hv0
    obtain ⟨T', hT'⟩ := exists_sig (m := m) (f := f) (u := v) (by rintro rfl; simp [eval] at hv0)
    rw [hT'] at hv
    obtain ⟨y, hy, hy0, hle, hs⟩ := ih T' (WithBot.coe_lt_coe.mp hv) v hT' hv0
    exact ⟨y, hy, hy0, hle, hs.trans_lt (WithBot.coe_lt_coe.mp hv)⟩
  have huT := coeff_sig hT
  -- Cancel the top term of `u` against `c·X^a·w` with `sig w = s ∣ T`.
  have cancel : ∀ (w : Fin r → MvPolynomial σ K) (s : Term m f), sig m f w = ↑s → s ∣ T →
      let c := coeff u T / coeff w s
      c ≠ 0 ∧ sig m f (u - Signature.mul (T.mono - s.mono) c w) < ↑T := by
    intro w s hw hs
    have hws := coeff_sig hw
    refine ⟨div_ne_zero huT hws, sig_sub_lt hT ?_ ?_⟩
    · rw [sig_mul _ (div_ne_zero huT hws), hw]
      exact congrArg _ (shift_sub hs)
    · have := coeff_mul_shift (T.mono - s.mono) (coeff u T / coeff w s) w s
      rw [shift_sub hs] at this
      rw [this, div_mul_cancel₀ _ hws]
  by_cases hH : ∃ h ∈ H, h ∣ T
  · -- Subtract a multiple of a syzygy with signature dividing `T`.
    obtain ⟨h, hH, hdvd⟩ := hH
    obtain ⟨z, hz, hzs⟩ := syz h hH
    obtain ⟨-, hlt⟩ := cancel z h hzs hdvd
    have he : eval f (u - Signature.mul (T.mono - h.mono) (coeff u T / coeff z h) z) = eval f u := by
      rw [eval_sub, eval_mul, hz, mul_zero, sub_zero]
    obtain ⟨y, hy, hy0, hle, hs⟩ := below _ hlt (he ▸ hu)
    rw [he] at hle hs
    exact ⟨y, hy, hy0, hle, hs.le⟩
  -- Otherwise pick `z ∈ G` with `sig z ∣ T` minimizing `lm((T / sig z)·z)`.
  simp only [not_exists, not_and] at hH
  have := m.wellFoundedLT_syn
  let φ : Label m f → m.syn := fun z => m.toSyn (T.mono - z.sig.mono + m.degree z.poly)
  have hne : {z | z ∈ G ∧ z.sig ∣ T}.Nonempty := by
    obtain ⟨x, hx, hxs⟩ := gens T.index
    exact ⟨x, hx, by rw [hxs]; exact ⟨rfl, (zero_le : (0 : σ →₀ ℕ) ≤ _)⟩⟩
  obtain ⟨z, ⟨hz, hzT⟩, hmin⟩ := (InvImage.wf φ wellFounded_lt).has_min _ hne
  obtain ⟨hz0, uz, hev, hsz⟩ := exact z hz
  set a := T.mono - z.sig.mono
  set c := coeff u T / coeff uz z.sig
  obtain ⟨hc, hlt⟩ := cancel uz z.sig hsz hzT
  set d := u - Signature.mul a c uz
  have hevd : eval f d = eval f u - monomial a c * z.poly := by
    rw [eval_sub, eval_mul, hev]
  have hdeg : m.degree (monomial a c * z.poly) = a + m.degree z.poly := by
    classical
    rw [m.degree_mul (by rwa [Ne, monomial_eq_zero]) hz0, m.degree_monomial]
    split_ifs with h0
    · exact absurd h0 hc
    · rfl
  rcases lt_trichotomy (m.toSyn (m.degree (eval f u))) (φ z) with hlm | hlm | hlm
  · -- `lm ⟦u⟧ < M`: then `lm ⟦d⟧ = M`, and the reducer of `d` contradicts the choice of `z`.
    exfalso
    have hdd : m.degree (eval f d) = a + m.degree z.poly := by
      rw [hevd, ← neg_sub, MonomialOrder.degree_neg, MonomialOrder.degree_sub_of_lt, hdeg]
      rw [hdeg]
      exact hlm
    have hd0 : eval f d ≠ 0 := by
      intro h0
      rw [hevd, sub_eq_zero] at h0
      rw [h0, hdeg] at hlm
      exact lt_irrefl _ hlm
    obtain ⟨y, hy, hy0, hle, hs⟩ := below d hlt hd0
    rw [hdd] at hle hs
    set M := a + m.degree z.poly
    have hzM : m.degree z.poly ≤ M := le_add_self
    have hzT' : shift (M - m.degree z.poly) z.sig = T := by
      rw [add_tsub_cancel_right]
      exact shift_sub hzT
    have hyz : RatioLt m f y z := (ratioLt_iff_common hle hzM).mpr (hzT' ▸ hs)
    -- `jsig z y · (M / J) = T`.
    have hJ : Label.lcm m f z y ≤ M := sup_le hzM hle
    have hzJ : m.degree z.poly ≤ Label.lcm m f z y := le_sup_left
    have hjT : shift (M - Label.lcm m f z y) (jsig m f z y) = T := by
      rw [jsig, ← shift_add, ← hzT']
      congr 1
      rw [← tsub_add_tsub_cancel hJ hzJ]
    rcases cover z hz y hy hyz with ⟨h, hH', hdvd⟩ | ⟨z', hz', hdvd, hlt'⟩
    · exact hH h hH' (dvd_trans hdvd (hjT ▸ dvd_shift _ _))
    · refine hmin z' ⟨hz', dvd_trans hdvd (hjT ▸ dvd_shift _ _)⟩ ?_
      have hmono : T.mono - z'.sig.mono =
          (M - Label.lcm m f z y) + ((jsig m f z y).mono - z'.sig.mono) := by
        rw [← hjT, shift_mono, add_tsub_assoc_of_le hdvd.2]
      change m.toSyn (T.mono - z'.sig.mono + m.degree z'.poly) < m.toSyn M
      have hM : m.toSyn M = m.toSyn (M - Label.lcm m f z y) + m.toSyn (Label.lcm m f z y) := by
        rw [← map_add, tsub_add_cancel_of_le hJ]
      rw [hmono, add_assoc, map_add, hM]
      exact (add_lt_add_iff_left _).mpr hlt'
  · -- `lm ⟦u⟧ = M`: `z` itself reduces `u`.
    have he : m.degree (eval f u) = a + m.degree z.poly := m.toSyn.injective hlm
    refine ⟨z, hz, hz0, he ▸ le_add_self, ?_⟩
    rw [he, add_tsub_cancel_right]
    exact (shift_sub hzT).le
  · -- `lm ⟦u⟧ > M`: the reducer of `d` reduces `u`.
    have hdd : m.degree (eval f d) = m.degree (eval f u) := by
      rw [hevd, MonomialOrder.degree_sub_of_lt]
      rw [hdeg]
      exact hlm
    have hd0 : eval f d ≠ 0 := by
      intro h0
      rw [hevd, sub_eq_zero] at h0
      rw [h0, hdeg] at hlm
      exact lt_irrefl _ hlm
    obtain ⟨y, hy, hy0, hle, hs⟩ := below d hlt hd0
    rw [hdd] at hle hs
    exact ⟨y, hy, hy0, hle, hs.le⟩

/-- **Cover criterion**, Gröbner form: the polynomials of a covered set of
exactly labelled polynomials form a Gröbner basis of the generators' ideal. -/
theorem groebner_of_cover {G : Set (Label m f)} {H : Set (Term m f)}
    (exact : ∀ x ∈ G, x.poly ≠ 0 ∧ Labelled m f x.sig x.poly)
    (gens : ∀ i, ∃ x ∈ G, x.sig = ⟨i, 0⟩)
    (syz : ∀ h ∈ H, Syzygy m f h)
    (cover : ∀ x ∈ G, ∀ y ∈ G, RatioLt m f y x →
      (∃ h ∈ H, h ∣ jsig m f x y) ∨ Covered m f G (jsig m f x y) (Label.lcm m f x y)) :
    IsGroebnerBasis m (Label.poly '' G) (Ideal.span (Set.range f)) :=
  (sigBasis_of_cover exact gens syz cover).groebner fun x hx => (exact x hx).2
/-- The Koszul syzygy `lm(y)·u − lm(x)·v` of two labelled polynomials of
different ratio has signature `lm(y)·sig x`, for `x` of larger ratio. -/
theorem Syzygy.koszul {x y : Label m f} (hx : x.poly ≠ 0 ∧ Labelled m f x.sig x.poly)
    (hy : y.poly ≠ 0 ∧ Labelled m f y.sig y.poly) (h : RatioLt m f y x) :
    Syzygy m f (Term.shift (m.degree y.poly) x.sig) := by
  obtain ⟨hx0, u, hu, hus⟩ := hx
  obtain ⟨hy0, v, hv, hvs⟩ := hy
  refine ⟨y.poly • u - x.poly • v, ?_, ?_⟩
  · rw [eval_sub, eval_smul, eval_smul, hu, hv, mul_comm, sub_self]
  · have h₁ : sig m f (y.poly • u) = ↑(Term.shift (m.degree y.poly) x.sig) := by
      rw [sig_smul hy0, hus]; rfl
    have h₂ : sig m f (x.poly • v) = ↑(Term.shift (m.degree x.poly) y.sig) := by
      rw [sig_smul hx0, hvs]; rfl
    rw [sub_eq_add_neg, sig_add_of_lt, h₁]
    rw [sig_neg, h₁, h₂]
    exact WithBot.coe_lt_coe.mpr h

end HexGroebnerTheory.Signature
