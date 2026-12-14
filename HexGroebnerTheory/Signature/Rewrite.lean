/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Signature.Cover

@[expose] public section

/-! The rewrite step of the cover argument (SPEC `hex-groebner.md`
§Signature-based F4, step 3).

For a regular pair `(x, y)`, `x` of larger ratio, with J-pair signature `T` and
LCM `L`, let `g` be a labelled polynomial whose signature divides `T` and whose
ratio is at least that of `x`. Then the multiple of `g` with signature `T` has
leading monomial at most `L`, with equality exactly when `g` and `x` have equal
ratios (`rewrite_le`). A labelled polynomial `h` of signature `T` and leading
monomial `L` forms with `y` a regular pair of the same signature and LCM
(`jsig_replace`). -/

namespace HexGroebnerTheory.Signature
open MvPolynomial Term Label

variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ} {r : ℕ}
  {f : Fin r → MvPolynomial σ K}

theorem le_lcm_left (x y : Label m f) : m.degree x.poly ≤ Label.lcm m f x y := le_sup_left

theorem le_lcm_right (x y : Label m f) : m.degree y.poly ≤ Label.lcm m f x y := le_sup_right

/-- The signature of `x` divides the J-pair signature. -/
theorem dvd_jsig (x y : Label m f) : x.sig ∣ jsig m f x y := dvd_shift _ _

theorem jsig_mono (x y : Label m f) :
    (jsig m f x y).mono - x.sig.mono + m.degree x.poly = Label.lcm m f x y := by
  simp only [jsig, shift_mono, add_tsub_cancel_right]
  exact tsub_add_cancel_of_le (le_lcm_left x y)

/-- **Rewriting does not raise the leading monomial.** A labelled polynomial
`g` of ratio at least that of `x`, with signature dividing `T = jsig x y`,
has a multiple of signature `T` with leading monomial at most `L`. -/
theorem rewrite_le {x y g : Label m f} (hg : g.sig ∣ jsig m f x y) (hgx : ¬ RatioLt m f g x) :
    m.toSyn ((jsig m f x y).mono - g.sig.mono + m.degree g.poly) ≤
      m.toSyn (Label.lcm m f x y) := by
  have h := (ratioLt_iff_dvd hg (dvd_jsig x y)).not.mp hgx
  rw [jsig_mono] at h
  exact not_lt.mp h

/-- The bound of `rewrite_le` is attained exactly at equal ratios. -/
theorem rewrite_eq {x y g : Label m f} (hg : g.sig ∣ jsig m f x y) :
    (jsig m f x y).mono - g.sig.mono + m.degree g.poly = Label.lcm m f x y ↔
      shift (m.degree x.poly) g.sig = shift (m.degree g.poly) x.sig := by
  rw [ratio_eq_iff_dvd hg (dvd_jsig x y), jsig_mono]
  exact eq_comm

/-- For a labelled polynomial `h` of signature `T = jsig x y` and leading
monomial `L`, `y` has smaller ratio than `h`, and the pair `(h, y)` has
signature `T` and LCM `L`. -/
theorem jsig_replace {x y h : Label m f} (hxy : RatioLt m f y x) (hs : h.sig = jsig m f x y)
    (hl : m.degree h.poly = Label.lcm m f x y) :
    RatioLt m f y h ∧ jsig m f h y = jsig m f x y ∧ Label.lcm m f h y = Label.lcm m f x y := by
  have hL : Label.lcm m f h y = Label.lcm m f x y := by
    unfold Label.lcm at hl ⊢
    rw [hl]
    exact sup_eq_left.mpr le_sup_right
  refine ⟨?_, ?_, hL⟩
  · unfold RatioLt at hxy ⊢
    rw [hs, hl]
    have := (shift_lt_shift (a := Label.lcm m f x y - m.degree x.poly)).mpr hxy
    rw [← shift_add, tsub_add_cancel_of_le (le_lcm_left x y)] at this
    unfold jsig
    rw [← shift_add, add_comm, shift_add]
    exact this
  · unfold jsig at hs ⊢
    rw [hL, hl, tsub_self, shift_zero, hs]

end HexGroebnerTheory.Signature
