/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCAD.Cert
public import HexCoveringsTheory.Cover

/-!
# Linked samples

A checked `Hex.CAD.Cert.Link` from a parent sample `P` to a child sample `C` shows that the
first coordinates of `C`'s point are `P`'s point: `r(θ_C) / e` is a root of `m_P` in `P`'s
isolating interval, hence `θ_P`, and each parent coordinate agrees with the child's. A linked
point therefore lies in every cell its parent's point lies in (`sampleIn_of_linked`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings HexRealRootsTheory

namespace HexCADTheory

open HexCoveringsTheory

/-- The value at `t` of `homEval.go p r e j acc E`, the result of `j` more Horner steps from the
accumulator `acc` and scale `E`, which take the coefficients `p_{j-1}, …, p_0`:
`acc · r^j + ∑ i < j, pᵢ · E · e^(j - 1 - i) · r^i`, with `r` read at `t`. -/
private theorem eval_homEval_go (p r : ZPoly) (e : Int) (t : ℝ) :
    ∀ (j : ℕ) (acc : ZPoly) (E : Int),
      (toPolyℝ (Hex.CAD.Cert.homEval.go p r e j acc E)).eval t =
        (toPolyℝ acc).eval t * ((toPolyℝ r).eval t) ^ j +
          ∑ i ∈ Finset.range j,
            (p.coeff i : ℝ) * (E : ℝ) * (e : ℝ) ^ (j - 1 - i) * ((toPolyℝ r).eval t) ^ i
  | 0, acc, E => by simp [Hex.CAD.Cert.homEval.go]
  | j + 1, acc, E => by
    rw [Hex.CAD.Cert.homEval.go, eval_homEval_go p r e t j, toPolyℝ_add, eval_add,
      toPolyℝ_mul, eval_mul, toPolyℝ_constZ, eval_C, Finset.sum_range_succ]
    have hs : ∀ i ∈ Finset.range j,
        (p.coeff i : ℝ) * ((E * e : Int) : ℝ) * (e : ℝ) ^ (j - 1 - i) *
            ((toPolyℝ r).eval t) ^ i =
          (p.coeff i : ℝ) * (E : ℝ) * (e : ℝ) ^ (j + 1 - 1 - i) * ((toPolyℝ r).eval t) ^ i := by
      intro i hi
      have hi' : i < j := Finset.mem_range.1 hi
      rw [show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hs, show j + 1 - 1 - j = 0 by omega]
    push_cast
    ring

/-- For `e ≠ 0`, `homEval p r e` evaluates to `e ^ (p.size - 1) · p(r / e)`. -/
theorem eval_homEval (p r : ZPoly) {e : Int} (he : e ≠ 0) (t : ℝ) :
    (toPolyℝ (Hex.CAD.Cert.homEval p r e)).eval t =
      (e : ℝ) ^ (p.size - 1) * (toPolyℝ p).eval ((toPolyℝ r).eval t / e) := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
  rw [Hex.CAD.Cert.homEval, eval_homEval_go]
  have h0 : (toPolyℝ (0 : ZPoly)).eval t = 0 := by
    simp
  rw [h0, zero_mul, zero_add]
  conv_rhs => rw [eval_toPolyℝ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p.size - 1 := by simp at hj; omega
  push_cast
  rw [div_pow, show p.size - 1 = (p.size - 1 - j) + j by omega, pow_add]
  field_simp
  rw [show p.size - 1 - j + j - j = p.size - 1 - j by omega]
  ring

/-- A real number of sign `1` is positive. -/
private theorem pos_of_sgn {x : ℝ} (h : (1 : Int) = sgn x) : 0 < x := by
  rcases lt_trichotomy x 0 with hn | hn | hn
  · simp [sgn, sign_neg hn] at h
  · simp [sgn, hn] at h
  · exact hn

/-- A real number of sign `0` is zero. -/
private theorem zero_of_sgn {x : ℝ} (h : (0 : Int) = sgn x) : x = 0 := by
  rcases lt_trichotomy x 0 with hn | hn | hn
  · simp [sgn, sign_neg hn] at h
  · exact hn
  · simp [sgn, sign_pos hn] at h

/-- **Linked samples.** A checked link places the child's point over the parent's. -/
theorem Link.check_sound {P C : LiteralSample} {l : Hex.CAD.Cert.Link}
    (h : l.check P C = true) (hPd : ∀ c ∈ P.coords, 0 < c.2) (hCd : ∀ c ∈ C.coords, 0 < c.2)
    {IP IC : DyadicInterval} {θP θC : ℝ}
    (hIP : P.interval? = some IP) (hθP : rootsOf P IP = {θP})
    (hIC : C.interval? = some IC) (hθC : rootsOf C IC = {θC}) :
    (samplePoint C.coords θC).take P.coords.length = samplePoint P.coords θP := by
  simp only [Hex.CAD.Cert.Link.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨he, hlen⟩, hroot⟩, hroot0⟩, hside⟩, hclen⟩, hcs⟩ := h
  have he' : (0 : ℝ) < l.e := by exact_mod_cast he
  set x : ℝ := (toPolyℝ l.r).eval θC / l.e with hxdef
  -- `x` is a root of `m_P`
  have hmx : (toPolyℝ P.m).eval x = 0 := by
    have := LiteralSample.checkValue_sound hIC hθC hroot
    rw [hroot0, eval_homEval _ _ he.ne'] at this
    have := zero_of_sgn this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ he'.ne')
  -- `x` lies in `P`'s interval
  have hIPeq : IP.lower = P.lo ∧ IP.upper = P.hi := by
    unfold LiteralSample.interval? at hIP
    split at hIP
    · cases hIP; exact ⟨rfl, rfl⟩
    · cases hIP
  obtain ⟨⟨⟨hlo, hlo1⟩, hhi⟩, hhi1⟩ := hside
  obtain ⟨hlo₁, hlo₂⟩ := eval_dyadicFrac P.lo θC
  obtain ⟨hhi₁, hhi₂⟩ := eval_dyadicFrac P.hi θC
  have hxlo : (P.lo.toRat : ℝ) < x := by
    have := LiteralSample.checkValue_sound hIC hθC hlo
    rw [hlo1] at this
    simp only [toPolyℝ_sub, toPolyℝ_mul, toPolyℝ_constZ, eval_sub, eval_mul, eval_C] at this
    have := pos_of_sgn this
    rw [← hlo₁, hxdef, div_lt_div_iff₀ hlo₂ he']
    linarith
  have hxhi : x < (P.hi.toRat : ℝ) := by
    have := LiteralSample.checkValue_sound hIC hθC hhi
    rw [hhi1] at this
    simp only [toPolyℝ_sub, toPolyℝ_mul, toPolyℝ_constZ, eval_sub, eval_mul, eval_C] at this
    have := pos_of_sgn this
    rw [← hhi₁, hxdef, div_lt_div_iff₀ he' hhi₂]
    linarith
  have hx : x = θP := by
    have hθmem : θP ∈ rootsOf P IP := by rw [hθP]; exact Finset.mem_singleton_self θP
    have hm0 : toPolyℝ P.m ≠ 0 :=
      Polynomial.ne_zero_of_mem_roots ((Tarski.mem_rootsIn _ _ _ _).1 hθmem).1
    have hxmem : x ∈ rootsOf P IP := by
      rw [Tarski.mem_rootsIn_iff _ hm0]
      refine ⟨hmx, ?_⟩
      simp only [Tarski.inInterval_finite, toReal_eq_cast_toRat, hIPeq.1, hIPeq.2]
      exact ⟨hxlo, hxhi⟩
    rw [hθP] at hxmem
    exact Finset.mem_singleton.1 hxmem
  -- the coordinates agree
  apply List.ext_getElem
  · simp [samplePoint, hlen]
  intro i hi hi'
  have hiP : i < P.coords.length := by simpa [samplePoint] using hi'
  have hiC : i < C.coords.length := by omega
  have hil : i < l.coords.length := by omega
  have hmem : ((P.coords[i], C.coords[i]), l.coords[i]) ∈ (P.coords.zip C.coords).zip l.coords := by
    have := List.getElem_mem (l := (P.coords.zip C.coords).zip l.coords)
      (n := i) (by simp; omega)
    simpa using this
  have hw := hcs _ hmem
  obtain ⟨hw, hw0⟩ := hw
  have := LiteralSample.checkValue_sound hIC hθC hw
  rw [hw0] at this
  have := zero_of_sgn this
  simp only [toPolyℝ_sub, toPolyℝ_mul, toPolyℝ_constZ, eval_sub, eval_mul, eval_C,
    eval_homEval _ _ he.ne', ← hxdef, hx] at this
  have hdp : (0 : ℝ) < P.coords[i].2 := by exact_mod_cast hPd _ (List.getElem_mem hiP)
  have hdc : (0 : ℝ) < C.coords[i].2 := by exact_mod_cast hCd _ (List.getElem_mem hiC)
  have hek : (0 : ℝ) < (l.e : ℝ) ^ (P.coords[i].1.size - 1) := pow_pos he' _
  simp only [samplePoint, List.getElem_take, List.getElem_map]
  rw [div_eq_div_iff hdc.ne' hdp.ne']
  push_cast at this
  apply mul_left_cancel₀ hek.ne'
  linear_combination this

/-- The parent sample of a covering of level `k + 1` over `path`: an absent parent only at the root
(`k = 0`); a given parent is a checked sample of `k` coordinates, with positive denominators and
an isolated root, whose point lies in the path. -/
def ParentOK (path : Cert.Path) (k : ℕ) : Option LiteralSample → Prop
  | none => k = 0
  | some P => P.coords.length = k ∧ (∀ c ∈ P.coords, 0 < c.2) ∧
      ∃ I θ, P.interval? = some I ∧ rootsOf P I = {θ} ∧ InPath path (samplePoint P.coords θ)

/-- **Linked points.** A point with checked root counts and a checked link to a parent whose point
lies in the path lies in it too; at the root an absent parent and link are allowed. -/
theorem sampleIn_of_linked {path : Cert.Path} {k : ℕ} {parent : Option LiteralSample}
    {link : Option Hex.CAD.Cert.Link} (hlen : path.length = k) (hP : ParentOK path k parent)
    {p : Cert.Point} {cs : Cert.Counts} (hpc : p.counts = some cs)
    (h : Hex.CAD.Cert.linked parent p.sample link = true) : SampleIn path p.sample := by
  intro I θ hI hθ
  cases link with
  | none =>
    cases parent with
    | none =>
      obtain rfl : path = [] := List.eq_nil_of_length_eq_zero (hlen.trans hP)
      intro j hj
      simp at hj
    | some P => simp [Hex.CAD.Cert.linked] at h
  | some l =>
    cases parent with
    | none => simp [Hex.CAD.Cert.linked] at h
    | some P =>
      obtain ⟨hPlen, hPcs, IP, θP, hIP, hθP, hPin⟩ := hP
      obtain ⟨-, -, -, -, hcs, -⟩ := Point.counts_sound hpc
      have hk := Link.check_sound h hPcs hcs hIP hθP hI hθ
      rw [← InPath.take (m := k) hlen.le, ← hPlen, hk]
      exact hPin

end HexCADTheory
