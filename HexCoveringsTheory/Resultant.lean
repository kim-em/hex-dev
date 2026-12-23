/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Resultant
public import HexCoveringsTheory.Kron

@[expose] public section

/-!
The certified resultant is the Laplace resultant (`resultant_eq`), whichever witness is supplied:
both representations of the check establish the same `Start` (`check_start`,
`Kron.check_start`), which returns the resultant of the polynomials the lists denote
(`start_psc'`), so the value never depends on the witness (`resultant_none`).

With a linear input `a·x + b` the substitution `S` of `subst` satisfies
`a^n · f ≡ (-1)^n · S` modulo `a·x + b` (`P_substR`), so Brown's pseudo-remainder is
`(-1)^n · S` (`rem_subst`), and `S` is the `Start` of the one-step chain
`h₂ = a^(n-1)`, `g₃ = [S]` whose last scale is `S` itself (`subst_start`).
-/

namespace Hex.Coverings.Chain

variable {k : Nat}

/-- If `w.run k a b` accepts with result `r`, checking `w.cert` by `Kron.check` at `w.point`
when a point is given and by the packed `check` otherwise, then `Start a b w.cert r` holds. By
`start_psc'` this makes `r` denote the resultant of the polynomials `a` and `b` denote, so the
value does not depend on the representation of the witness. -/
theorem Witness.run_start (w : Witness) {a b : List KPoly} {r : KPoly}
    (h : w.run k a b = some r) : Start (k := k) a b w.cert r := by
  unfold Witness.run at h
  split at h
  · exact Kron.check_start h
  · exact check_start h

/-- Exchanging the inputs of the resultant contributes the sign `(-1)^(deg f · deg g)`. -/
theorem psc_swap (f g : DensePoly (RealFormula.Poly k)) :
    Poly.psc f g f.natDegree g.natDegree 0 =
      SubresultantMinor.sign (f.natDegree * g.natDegree) *
        Poly.psc g f g.natDegree f.natDegree 0 := by
  have e (v w : DensePoly (RealFormula.Poly k)) : Poly.psc v w v.natDegree w.natDegree 0 =
      DensePoly.Subresultant.coeffMinor 0 0 v w := by
    rw [Poly.psc, DensePoly.Subresultant.pscWith, DensePoly.natDegree_eq_size_sub_one,
      DensePoly.natDegree_eq_size_sub_one]
    rfl
  rw [e, e, DensePoly.Subresultant.coeffMinor_swap]
  simp only [DensePoly.Subresultant.formalDegree, Nat.sub_zero,
    DensePoly.natDegree_eq_size_sub_one]

/-- The test `eqLists` is sound: `eqLists a b = true` only when `a = b`. -/
theorem eq_of_eqLists {a b : List KPoly} (h : eqLists a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [eqLists]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqLists] at h
    | cons y ys =>
      simp only [eqLists, Bool.and_eq_true] at h
      rw [MvPoly.Kernel.beq_eq_true_iff.mp h.1, ih h.2]

/-- The list `coeffLists v` of kernel lists of the stored coefficients of `v` has length
`v.size`. -/
theorem length_coeffLists (v : DensePoly (RealFormula.Poly k)) :
    (coeffLists v).length = v.size := by
  simp [coeffLists, DensePoly.size]

/-- A resultant read for the inputs in the other order, with the sign `(-1)^(deg f · deg g)`, is
the Laplace resultant. -/
private theorem laplace_swap {f g : DensePoly (RealFormula.Poly k)} {r : KPoly}
    (hc : MvPoly.Kernel.Canonical k r)
    (hs : (MvPoly.Kernel.denote r : RealFormula.Poly k) = Poly.psc g f g.natDegree f.natDegree 0) :
    (if (f.size - 1) * (g.size - 1) % 2 == 0 then r else MvPoly.Kernel.neg r) = laplace f g := by
  unfold laplace
  rw [psc_swap, ← hs, DensePoly.natDegree_eq_size_sub_one f, DensePoly.natDegree_eq_size_sub_one g]
  by_cases he : (f.size - 1) * (g.size - 1) % 2 = 0
  · rw [ite_eq_left (by simpa using he), SubresultantMinor.sign, ite_eq_left he, one_mul,
      MvPoly.Kernel.toList_denote hc]
  · rw [ite_eq_right (by simpa using he), SubresultantMinor.sign, ite_eq_right he]
    have : (0 - 1 : RealFormula.Poly k) * MvPoly.Kernel.denote r =
        MvPoly.Kernel.denote (cmp := Mono.lex) (MvPoly.Kernel.neg r) := by
      rw [MvPoly.Kernel.denote_neg]; grind
    rw [this, MvPoly.Kernel.toList_denote (MvPoly.Kernel.neg_canonical hc)]

/-- The inputs of an accepted `Start` denote polynomials of their lengths. -/
private theorem start_size {f g : List KPoly} {c : Cert} {r : KPoly} (h : Start (k := k) f g c r) :
    (Fp (k := k) f).size = f.length ∧ (Fp (k := k) g).size = g.length := by
  obtain ⟨hf, hg, -, -, -, hft, hgt, -⟩ := h
  exact ⟨size_Fp hf hft, size_Fp hg hgt⟩

/-- An accepted certificate gives the Laplace resultant of the polynomials the inputs denote. -/
theorem checkFor_eq {w : Witness} {f g : List KPoly} {r : KPoly}
    (h : checkFor k w f g = some r) : r = laplace (Fp (k := k) f) (Fp g) := by
  unfold checkFor at h
  split at h
  · contradiction
  next hw =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  obtain ⟨hf, hg⟩ := hw
  rw [eq_of_eqLists hf, eq_of_eqLists hg]
  by_cases hs : w.g.length ≤ w.f.length
  · rw [ite_eq_left hs] at h
    rw [laplace, ← start_psc' (w.run_start h),
      MvPoly.Kernel.toList_denote (start_canonical (w.run_start h))]
  · rw [ite_eq_right hs, Option.map_eq_some_iff] at h
    obtain ⟨r, h, rfl⟩ := h
    obtain ⟨hsg, hsf⟩ := start_size (w.run_start h)
    have := laplace_swap (f := Fp (k := k) w.f) (g := Fp w.g)
      (start_canonical (w.run_start h)) (start_psc' (w.run_start h))
    rwa [hsf, hsg] at this

/-! # A linear input -/

section Linear

open Polynomial

/-- The substitution of `subst` in a commutative ring: `S(x :: xs) = (-a)^|xs| · x + b · S(xs)`. -/
noncomputable def substR {A : Type} [CommRing A] (a b : A) : List A → A
  | [] => 0
  | x :: xs => (-a) ^ xs.length * x + b * substR a b xs

/-- **Substitution.** `a^n · f ≡ (-1)^n · S(f)` modulo `a·X + b`, for `f` of degree `n`. -/
theorem P_substR {A : Type} [CommRing A] (a b : A) : ∀ (x : A) (xs : List A),
    ∃ Q : A[X], C (a ^ xs.length) * P (x :: xs) =
      Q * P [b, a] + C ((-1) ^ xs.length * substR a b (x :: xs))
  | x, [] => ⟨0, by simp [substR]⟩
  | x, y :: ys => by
    obtain ⟨Q, hQ⟩ := P_substR a b y ys
    refine ⟨C a * X * Q + C ((-1) ^ ys.length * substR a b (y :: ys)), ?_⟩
    have h1 : ((-1 : A[X]) ^ (ys.length + 1)) * (-1) ^ (ys.length + 1) = 1 := by
      rw [← mul_pow]; simp
    simp only [List.length_cons, P_cons, P_nil, substR, neg_pow (a := a), map_mul, map_pow,
      map_add, map_neg, map_one, mul_zero, add_zero] at hQ ⊢
    linear_combination (C a * X) * hQ - (C a ^ (ys.length + 1) * C x) * h1

private theorem negOnePow_eq_pow (n : Nat) :
    DensePoly.negOnePow (R := RealFormula.Poly k) n = (-1) ^ n := by
  rw [DensePoly.negOnePow_eq_sign]
  unfold SubresultantMinor.sign
  split
  · next h => exact ((Nat.even_iff.mpr h).neg_one_pow (α := RealFormula.Poly k)).symm
  · next h =>
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    exact (zero_sub (1 : RealFormula.Poly k)).trans (ho.neg_one_pow (α := RealFormula.Poly k)).symm

/-- For canonical kernel lists `p` and `x`, `mulTo p x` is canonical and denotes the product of
the polynomials `p` and `x` denote. -/
theorem mulTo_spec {p x : KPoly} (hp : MvPoly.Kernel.Canonical k p)
    (hx : MvPoly.Kernel.Canonical k x) : MvPoly.Kernel.Canonical k (mulTo p x) ∧
    (MvPoly.Kernel.denote (mulTo p x) : RealFormula.Poly k) =
      MvPoly.Kernel.denote p * MvPoly.Kernel.denote x := by
  cases x with
  | nil => exact ⟨by simp [mulTo, MvPoly.Kernel.Canonical], (mul_zero _).symm⟩
  | cons t ts =>
    exact ⟨MvPoly.Kernel.mul_canonical hp hx, MvPoly.Kernel.denote_mul _ _ hp.1 hx.1⟩

/-- `subst` computes `substR` on the denotations, with canonical results. -/
theorem subst_spec {a b : KPoly} (ha : MvPoly.Kernel.Canonical k a)
    (hb : MvPoly.Kernel.Canonical k b) : ∀ l : List KPoly, (∀ x ∈ l, MvPoly.Kernel.Canonical k x) →
    MvPoly.Kernel.Canonical k (subst k a b l).1 ∧ MvPoly.Kernel.Canonical k (subst k a b l).2 ∧
    (MvPoly.Kernel.denote (subst k a b l).1 : RealFormula.Poly k) =
      substR (MvPoly.Kernel.denote a) (MvPoly.Kernel.denote b) (dl l) ∧
    (MvPoly.Kernel.denote (subst k a b l).2 : RealFormula.Poly k) =
      (-MvPoly.Kernel.denote a) ^ l.length
  | [], _ => by
    rw [subst_eq_impl]
    simp only [substImpl]
    refine ⟨by simp [MvPoly.Kernel.Canonical], MvPoly.Kernel.one_canonical k, rfl, ?_⟩
    exact (MvPoly.Kernel.denote_one).trans (pow_zero _).symm
  | x :: xs, hl => by
    have hx := hl x (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := subst_spec ha hb xs fun y hy => hl y (by simp [hy])
    rw [subst_eq_impl] at h1 h2 h3 h4 ⊢
    rcases hsp : substImpl k a b xs with ⟨s, p⟩
    rw [hsp] at h1 h2 h3 h4
    simp only [substImpl, hsp]
    have hna := MvPoly.Kernel.neg_canonical (κ := Int) ha
    obtain ⟨hpx, hpx'⟩ := mulTo_spec h2 hx
    refine ⟨MvPoly.Kernel.add_canonical hpx (MvPoly.Kernel.mul_canonical hb h1),
      MvPoly.Kernel.mul_canonical h2 hna, ?_, ?_⟩
    · rw [MvPoly.Kernel.denote_add, hpx', MvPoly.Kernel.denote_mul _ _ hb.1 h1.1, h3, h4]
      simp [dl, substR]
    · rw [MvPoly.Kernel.denote_mul _ _ h2.1 hna.1, MvPoly.Kernel.denote_neg, h4]
      simp [pow_succ]

/-- **The pseudo-remainder by a linear divisor** `a·X + b` is `(-1)^n` times the substitution. -/
theorem rem_subst {L : List KPoly} {a b : KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x)
    (htop : (L.getLastD []).isEmpty = false) (h2 : 2 ≤ L.length)
    (ha : MvPoly.Kernel.Canonical k a) (hb : MvPoly.Kernel.Canonical k b)
    (hatop : a.isEmpty = false) :
    (DensePoly.pseudoDivMod (Fp (k := k) L) (Fp [b, a])).2 =
      DensePoly.scale (DensePoly.negOnePow (L.length - 2 + 1)) (Fp [(subst k a b L).1]) := by
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, L = x :: xs := by
    cases L with
    | nil => simp at h2
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hg : ∀ y ∈ [b, a], MvPoly.Kernel.Canonical k y := by simp [ha, hb]
  have hgtop : (([b, a] : List KPoly).getLastD []).isEmpty = false := by simpa using hatop
  obtain ⟨-, -, h3, -⟩ := subst_spec ha hb (x :: xs) hL
  obtain ⟨Q, hQ⟩ := P_substR (MvPoly.Kernel.denote a : RealFormula.Poly k)
    (MvPoly.Kernel.denote b) (MvPoly.Kernel.denote x) (dl xs)
  have hsf := size_Fp hL htop
  have hsg := size_Fp hg hgtop
  have hn : (x :: xs).length - 2 + 1 = xs.length := by simp at h2 ⊢; omega
  have := DensePoly.pseudoDivMod_unique (Fp (k := k) (x :: xs)) (Fp [b, a])
    (HexPolyTheory.ofPolynomial Q)
    (DensePoly.scale (DensePoly.negOnePow ((x :: xs).length - 2 + 1))
      (Fp [(subst k a b (x :: xs)).1]))
    (Fp_ne_zero hg hgtop) (by rw [hsf, hsg]; exact h2) (by
      rw [leadingCoeff_Fp hg hgtop, hsf, hsg, hn]
      apply toPolynomial_injective
      rw [HexPolyTheory.toPolynomial_scale, HexPolyTheory.toPolynomial_add,
        HexPolyTheory.toPolynomial_mul, HexPolyTheory.toPolynomial_ofPolynomial,
        HexPolyTheory.toPolynomial_scale, Fp, Fp, Fp, toPolynomial_ofList, toPolynomial_ofList,
        toPolynomial_ofList, negOnePow_eq_pow]
      simp only [dl, List.map_cons, List.map_nil, List.getLastD_cons, List.getLastD_nil,
        P_cons, P_nil, mul_zero, add_zero] at hQ h3 ⊢
      rw [h3, ← map_mul, show (List.map MvPoly.Kernel.denote xs).length = xs.length by simp] at *
      have hm : xs.length - 1 + 1 = xs.length := by simp at h2; omega
      simpa [dl, hm] using hQ) (by
      rw [DensePoly.scale_eq_scaleImpl]
      refine lt_of_le_of_lt (DensePoly.size_scaleImpl_le _ _) ?_
      refine lt_of_le_of_lt (DensePoly.size_ofList_le _) ?_
      rw [hsg]; simp [dl])
  rw [this]

/-- The coefficient lists of a dense polynomial are canonical kernel lists. -/
theorem canonical_coeffLists {v : DensePoly (RealFormula.Poly k)} {x : KPoly}
    (hx : x ∈ coeffLists v) : MvPoly.Kernel.Canonical k x := by
  simp only [coeffLists, List.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact MvPoly.Kernel.toList_canonical c

/-- A dense polynomial of positive size has a nonempty last coefficient list, as its leading
coefficient is nonzero. -/
theorem top_coeffLists {v : DensePoly (RealFormula.Poly k)} (hv : 0 < v.size) :
    ((coeffLists v).getLastD []).isEmpty = false := by
  have hne : coeffLists v ≠ [] := by
    intro h; have := length_coeffLists v; rw [h] at this; simp at this; omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  simp only [coeffLists, List.getLast_map]
  have key : ∀ c : RealFormula.Poly k, c ≠ 0 → (MvPoly.Kernel.toList c).isEmpty = false := by
    intro c hc
    cases h : MvPoly.Kernel.toList c with
    | cons => rfl
    | nil => exact absurd (by rw [← MvPoly.Kernel.denote_toList (cmp := Mono.lex) c, h]; rfl) hc
  apply key
  have h := DensePoly.coeff_last_ne_zero_of_pos_size v hv
  unfold DensePoly.coeff Array.getD at h
  rw [dite_eq_left (by unfold DensePoly.size at hv ⊢; omega)] at h
  rw [List.getLast_eq_getElem]
  simp only [Array.getElem_toList, Array.length_toList]
  exact h

/-- For a linear `g = a·x + b` and `deg f ≥ 1`, the substitution is the `Start` of a
one-step chain: `g₃ = [r]` (or `[]` when `r = 0`), whose scale is `r` itself. -/
theorem subst_start {L : List KPoly} {a b : KPoly} (hL : ∀ x ∈ L, MvPoly.Kernel.Canonical k x)
    (htop : (L.getLastD []).isEmpty = false) (h2 : 2 ≤ L.length)
    (ha : MvPoly.Kernel.Canonical k a) (hb : MvPoly.Kernel.Canonical k b)
    (hatop : a.isEmpty = false) :
    ∃ c, Start (k := k) L [b, a] c (subst k a b L).1 := by
  set r := (subst k a b L).1 with hr
  have hrc : MvPoly.Kernel.Canonical k r := (subst_spec ha hb L hL).1
  have hrem := rem_subst hL htop h2 ha hb hatop
  rw [← hr] at hrem
  have hFp : (Fp (k := k) (if r.isEmpty then [] else [r])) = Fp [r] := by
    split
    · next he =>
      rw [List.isEmpty_iff.mp he]
      apply DensePoly.ext_coeff; intro n
      rw [Fp, Fp, DensePoly.coeff_ofList, DensePoly.coeff_ofList]
      cases n <;> simp [dl, MvPoly.Kernel.denote]; rfl
    · rfl
  refine ⟨⟨MvPoly.Kernel.toList ((MvPoly.Kernel.denote a : RealFormula.Poly k) ^ (L.length - 2)),
    if r.isEmpty then [] else [r], if r.isEmpty then [] else [⟨r, []⟩]⟩,
    hL, by simp [ha, hb], MvPoly.Kernel.toList_canonical _, by simp, by simpa using h2, htop,
    by simpa using hatop, by simp [MvPoly.Kernel.denote_toList], by rw [hFp]; simpa using hrem,
    by split <;> simp, by split <;> simp [hrc], ?_⟩
  split
  · next he => simp only [ite_true]; exact List.isEmpty_iff.mp he
  · next he =>
    simp only [ite_false, List.cons_ne_nil, List.getLastD_cons, List.getLastD_nil]
    refine ⟨by simpa using he, hrc, ?_, by simp⟩
    simp

/-- The substitution into a linear `w = a·x + b` is the Laplace resultant `Res(v, w)`. -/
theorem subst_eq {v w : DensePoly (RealFormula.Poly k)} {a b : KPoly}
    (hw : coeffLists w = [b, a]) (hv : 2 ≤ v.size) :
    (subst k a b (coeffLists v)).1 = laplace v w := by
  have hws : 0 < w.size := by have := length_coeffLists w; rw [hw] at this; simp at this; omega
  have hatop : a.isEmpty = false := by simpa [hw] using top_coeffLists hws
  have hwc : ∀ x ∈ coeffLists w, MvPoly.Kernel.Canonical k x := fun _ => canonical_coeffLists
  rw [hw] at hwc
  obtain ⟨c, hc⟩ := subst_start (L := coeffLists v) (fun _ => canonical_coeffLists)
    (top_coeffLists (by omega)) (by rw [length_coeffLists]; exact hv)
    (hwc a (by simp)) (hwc b (by simp)) hatop
  rw [← hw] at hc
  rw [laplace, ← start_psc hc, MvPoly.Kernel.toList_denote (start_canonical hc)]

/-- **A linear input.** The substitution is the Laplace resultant. -/
theorem linearRes_eq {f g : DensePoly (RealFormula.Poly k)} {r : KPoly}
    (h : linearRes k (coeffLists f) (coeffLists g) = some r) : r = laplace f g := by
  unfold linearRes at h
  split at h
  · next _ _ b a x y ys hg hf =>
    cases h
    rw [← hf]
    exact subst_eq hg (by have := length_coeffLists f; rw [hf] at this; simp at this; omega)
  · next _ _ x y ys b a _ hg hf =>
    cases h
    have hfs : f.size = 2 := by have := length_coeffLists f; rw [hf] at this; simpa using this.symm
    have hgs : g.size = (x :: y :: ys).length := by rw [← length_coeffLists, hg]
    have he := subst_eq (v := g) hf (by simp [hgs])
    have hc : MvPoly.Kernel.Canonical k (subst k a b (coeffLists g)).1 := by
      rw [he, laplace]; exact MvPoly.Kernel.toList_canonical _
    have hs : (MvPoly.Kernel.denote (subst k a b (coeffLists g)).1 : RealFormula.Poly k) =
        Poly.psc g f g.natDegree f.natDegree 0 := by
      rw [he, laplace, MvPoly.Kernel.denote_toList]
    have := laplace_swap hc hs
    rw [hfs, hgs, hg] at this
    simpa using this
  · cases h

end Linear

/-- The certificate only chooses how the resultant is computed: the value is the one without a
certificate. -/
theorem resultant_none (c : Option Witness) (f g : List KPoly) :
    resultant k c f g = resultant k none f g := by
  unfold resultant
  cases linearRes k f g with
  | some r => rfl
  | none =>
    cases c with
    | none => rfl
    | some c =>
      simp only
      cases h : checkFor k c f g with
      | none => rfl
      | some r => exact checkFor_eq h

/-- **The certified resultant is the Laplace resultant**, whatever certificate is supplied. -/
theorem resultant_eq (c : Option Witness) (f g : DensePoly (RealFormula.Poly k)) :
    resultant k c (coeffLists f) (coeffLists g) = laplace f g := by
  rw [resultant_none]
  unfold resultant
  cases hl : linearRes k (coeffLists f) (coeffLists g) with
  | some r => exact linearRes_eq hl
  | none => simp only [Fp_coeffLists]

end Hex.Coverings.Chain
