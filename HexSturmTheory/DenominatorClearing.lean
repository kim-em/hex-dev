/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSturmTheory.Rational
public import HexSturm.Transport

public section

namespace HexSturmTheory.DenominatorClearing

open Hex HexPolyTheory Polynomial
open HexRealRootsTheory (toPolyℝ toPolyℝ_eq_zero_iff toReal_eq_cast_toRat)

/-- Positive entry-clearing factors and positive source scales give positive
integer scales, as required by the translated remainder checker. -/
theorem step_pos (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (s : RemainderStep Rat) (hl : 0 < s.leftScale) (hr : 0 < s.rightScale) :
    0 < (RemainderStep.clearDenominators a b c s).leftScale ∧ 0 < (RemainderStep.clearDenominators a b c s).rightScale := by
  have hln := Rat.num_pos.mpr hl
  have hrn := Rat.num_pos.mpr hr
  have hld := s.leftScale.den_pos
  have hrd := s.rightScale.den_pos
  have hq := ZPoly.clearDenominators_pos s.quotient
  dsimp only [RemainderStep.clearDenominators]
  constructor <;> positivity

/-- Clear one rational scalar using its stored numerator and positive denominator. -/
private theorem cast_num (q : Rat) : (q.num : Rat) = q * q.den := by
  have h := div_mul_cancel₀ (q.num : Rat) (by exact_mod_cast q.den_nz : (q.den : Rat) ≠ 0)
  rw [q.num_div_den] at h
  exact h.symm

/-- The three translated coefficients multiply their corresponding scaled
entries by one common denominator multiplier. These identities allow zero
entry factors; `step_pos` supplies positivity under the checker hypotheses. -/
theorem step_spec (a b c : Nat) (s : RemainderStep Rat) :
    let k : Rat := (a * b * c * s.leftScale.den * s.rightScale.den *
      (ZPoly.clearDenominators s.quotient).1 : Nat)
    ((RemainderStep.clearDenominators a b c s).leftScale : Rat) * a = k * s.leftScale ∧
      HexPolyZTheory.toPolyℚ (RemainderStep.clearDenominators a b c s).quotient * C (b : Rat) =
        C k * toPolynomial s.quotient ∧
      ((RemainderStep.clearDenominators a b c s).rightScale : Rat) * c = k * s.rightScale := by
  dsimp only
  constructor
  · simp only [RemainderStep.clearDenominators, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, cast_num]
    ring
  constructor
  · rw [RemainderStep.clearDenominators, ← HexPolyZTheory.toPolynomial_toRatPoly, ZPoly.toRatPoly_scale_int,
      toPolynomial_scale, ZPoly.toRatPoly_clearDenominators, toPolynomial_scale]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  · simp only [RemainderStep.clearDenominators, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, cast_num]
    ring

/-- Positive denominator clearing preserves storage size, supporting the degree guards. -/
private theorem clear_size (p : DensePoly Rat) :
    (ZPoly.clearDenominators p).2.size = p.size := by
  rw [← ZPoly.size_toRatPoly, ZPoly.toRatPoly_clearDenominators]
  exact DensePoly.size_scale_field (by exact_mod_cast ne_of_gt (ZPoly.clearDenominators_pos p)) p

/-- Clearing preserves the zero default used for out-of-range chain entries. -/
private theorem clear_zero : (ZPoly.clearDenominators (0 : DensePoly Rat)).2 = 0 := by
  apply (DensePoly.size_eq_zero_iff _).mp
  rw [clear_size]
  rfl

/-- Each translated lookup clears the original entry, including out-of-range defaults. -/
private theorem chain_entry (p : DensePoly Rat) (g : Nat) (cert : SignedRemainderChain Rat) (i : Nat) :
    (SignedRemainderChain.clearDenominators p g cert).chain.getD i 0 = (ZPoly.clearDenominators (cert.chain.getD i 0)).2 := by
  by_cases hi : i < cert.chain.size
  · have hi' : i < (SignedRemainderChain.clearDenominators p g cert).chain.size := by
      simpa only [SignedRemainderChain.clearDenominators, Hex.Array.size_map'] using hi
    rw [← Array.getElem_eq_getD (h := hi') 0, ← Array.getElem_eq_getD (h := hi) 0]
    simp only [SignedRemainderChain.clearDenominators, Hex.Array.getElem_map']
  · have hi' : ¬ i < (SignedRemainderChain.clearDenominators p g cert).chain.size := by
      simpa only [SignedRemainderChain.clearDenominators, Hex.Array.size_map'] using hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    exact clear_zero.symm

/-- All three terms of a translated step have the same scalar multiplier. -/
private theorem step_terms (a b c : Nat) (s : RemainderStep Rat)
    (p q r p' q' r' : Polynomial Rat)
    (hp : p' = C (a : Rat) * p) (hq : q' = C (b : Rat) * q) (hr : r' = C (c : Rat) * r) :
    let k : Rat := (a * b * c * s.leftScale.den * s.rightScale.den *
      (ZPoly.clearDenominators s.quotient).1 : Nat)
    C ((RemainderStep.clearDenominators a b c s).leftScale : Rat) * p' = C k * (C s.leftScale * p) ∧
      HexPolyZTheory.toPolyℚ (RemainderStep.clearDenominators a b c s).quotient * q' = C k * (toPolynomial s.quotient * q) ∧
      C ((RemainderStep.clearDenominators a b c s).rightScale : Rat) * r' = C k * (C s.rightScale * r) := by
  obtain ⟨hl, hm, hs⟩ := step_spec a b c s
  dsimp only at hl hm hs ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, ← mul_assoc, ← C_mul, hl, C_mul, mul_assoc]
  · rw [hq, ← mul_assoc, hm, mul_assoc]
  · rw [hr, ← mul_assoc, ← C_mul, hs, C_mul, mul_assoc]

/-- Common scaling preserves the additive identity used by initial and terminal steps. -/
private theorem step_add (a b c : Nat) (s : RemainderStep Rat)
    (p q r p' q' r' : Polynomial Rat)
    (hp : p' = C (a : Rat) * p) (hq : q' = C (b : Rat) * q) (hr : r' = C (c : Rat) * r)
    (h : C s.leftScale * p = toPolynomial s.quotient * q + C s.rightScale * r) :
    C ((RemainderStep.clearDenominators a b c s).leftScale : Rat) * p' =
      HexPolyZTheory.toPolyℚ (RemainderStep.clearDenominators a b c s).quotient * q' +
        C ((RemainderStep.clearDenominators a b c s).rightScale : Rat) * r' := by
  obtain ⟨hl, hm, hs⟩ := step_terms a b c s p q r p' q' r' hp hq hr
  rw [hl, hm, hs, h, mul_add]

/-- Common scaling preserves the subtractive identity used by remainder steps. -/
private theorem step_sub (a b c : Nat) (s : RemainderStep Rat)
    (p q r p' q' r' : Polynomial Rat)
    (hp : p' = C (a : Rat) * p) (hq : q' = C (b : Rat) * q) (hr : r' = C (c : Rat) * r)
    (h : C s.leftScale * p = toPolynomial s.quotient * q - C s.rightScale * r) :
    C ((RemainderStep.clearDenominators a b c s).leftScale : Rat) * p' =
      HexPolyZTheory.toPolyℚ (RemainderStep.clearDenominators a b c s).quotient * q' -
        C ((RemainderStep.clearDenominators a b c s).rightScale : Rat) * r' := by
  obtain ⟨hl, hm, hs⟩ := step_terms a b c s p q r p' q' r' hp hq hr
  rw [hl, hm, hs, h, mul_sub]

/-- The identity interpretation agrees with the rational polynomial conversion. -/
private theorem rat_interpret (p : DensePoly Rat) :
    Interpret.interpret id (fun _ => Iff.rfl) p = toPolynomial p := by
  ext i
  simp only [Interpret.coeff_interpret, coeff_toPolynomial, id_eq]

/-- Integer interpretation in the rationals agrees with the existing conversion. -/
private theorem int_interpret (p : ZPoly) :
    Interpret.interpret (fun z : Int => (z : Rat)) (fun _ => Int.cast_eq_zero) p =
      HexPolyZTheory.toPolyℚ p := by
  ext i
  simp only [Interpret.coeff_interpret, HexPolyZTheory.toPolyℚ, Polynomial.coeff_map,
    coeff_toPolynomial, Int.coe_castRingHom]

/-- A supplied checked rational remainder step translates to an accepted integer step. -/
private theorem step_checks (p q r : DensePoly Rat) (s : RemainderStep Rat)
    (h : SignedRemainderChain.checkStep Sturm.orderSign p q r s = true) :
    SignedRemainderChain.checkStep Int.sign (ZPoly.clearDenominators p).2
      (ZPoly.clearDenominators q).2 (ZPoly.clearDenominators r).2
      (RemainderStep.clearDenominators (ZPoly.clearDenominators p).1 (ZPoly.clearDenominators q).1
        (ZPoly.clearDenominators r).1 s) = true := by
  have hh := (HexRealRootsTheory.Tarski.step_iff id (fun _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) Sturm.orderSign
    (fun x => (orderSign_spec x).1) p q r s).mp h
  simp only [id_eq, rat_interpret] at hh
  apply (HexRealRootsTheory.Tarski.step_iff (fun z : Int => (z : Rat)) (fun _ => Int.cast_eq_zero)
    (fun a b => Int.cast_add a b) (fun a b => Int.cast_sub a b) (fun a b => Int.cast_mul a b)
    Int.sign (fun x => Int.sign_eq_one_iff_pos.trans Int.cast_pos.symm) _ _ _ _).mpr
  have hpos := step_pos _ _ _ (ZPoly.clearDenominators_pos p) (ZPoly.clearDenominators_pos q)
    (ZPoly.clearDenominators_pos r) s hh.1 hh.2.1
  refine ⟨by exact_mod_cast hpos.1, by exact_mod_cast hpos.2, ?_⟩
  simp only [int_interpret]
  exact step_sub _ _ _ s (toPolynomial p) (toPolynomial q) (toPolynomial r) _ _ _
    (HexPolyZTheory.toPolynomial_clearDenominators p)
    (HexPolyZTheory.toPolynomial_clearDenominators q)
    (HexPolyZTheory.toPolynomial_clearDenominators r) hh.2.2

/-- The executable integer identity test reflects equality of rational interpretations. -/
private theorem subIsZero_int (p q : ZPoly) :
    SignedRemainderChain.subIsZero p q = true ↔ HexPolyZTheory.toPolyℚ p = HexPolyZTheory.toPolyℚ q := by
  simpa only [SignedRemainderChain.subIsZero, int_interpret] using
    Interpret.sub_isZero (fun z : Int => (z : Rat)) (fun _ => Int.cast_eq_zero)
      (fun a b => Int.cast_sub a b) p q

/-- Translate the initial query-times-derivative identity with both head and query factors. -/
private theorem initial_checks (p g : DensePoly Rat) (g' : ZPoly) (d : Nat) (hd : 0 < d)
    (hclear : HexPolyZTheory.toPolyℚ g' = C (d : Rat) * toPolynomial g) (cert : SignedRemainderChain Rat)
    (h : SignedRemainderChain.check Sturm.orderSign p g cert = true) :
    Int.sign (SignedRemainderChain.clearDenominators p d cert).initial.leftScale = 1 ∧
      Int.sign (SignedRemainderChain.clearDenominators p d cert).initial.rightScale = 1 ∧
      SignedRemainderChain.subIsZero
        (DensePoly.scale (SignedRemainderChain.clearDenominators p d cert).initial.leftScale
          (g' * (ZPoly.clearDenominators p).2.derivative))
        ((SignedRemainderChain.clearDenominators p d cert).initial.quotient * (ZPoly.clearDenominators p).2 +
          DensePoly.scale (SignedRemainderChain.clearDenominators p d cert).initial.rightScale ((SignedRemainderChain.clearDenominators p d cert).chain.getD 1 0)) = true := by
  have hh := HexRealRootsTheory.Tarski.check_initial id (fun _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    Sturm.orderSign (fun x => (orderSign_spec x).1) p g cert h
  simp only [id_eq, rat_interpret] at hh
  have hp := ZPoly.clearDenominators_pos p
  have hr := ZPoly.clearDenominators_pos (cert.chain.getD 1 0)
  have hpos := step_pos _ _ _ (Nat.mul_pos hp hd) hp hr cert.initial hh.1 hh.2.1
  refine ⟨Int.sign_eq_one_iff_pos.mpr hpos.1, Int.sign_eq_one_iff_pos.mpr hpos.2, ?_⟩
  rw [subIsZero_int, chain_entry]
  have hprod : HexPolyZTheory.toPolyℚ
      (g' * (ZPoly.clearDenominators p).2.derivative) =
      C (((ZPoly.clearDenominators p).1 * d : Nat) : Rat) *
        (toPolynomial g * (toPolynomial p).derivative) := by
    simp only [HexPolyZTheory.toPolyℚ, HexPolyZTheory.toPolynomial] at hclear
    simp only [HexPolyZTheory.toPolyℚ, toPolynomial_mul, toPolynomial_derivative,
      Polynomial.map_mul, ← Polynomial.derivative_map]
    rw [hclear, HexPolyZTheory.toPolynomial_clearDenominators,
      Polynomial.derivative_C_mul]
    simp only [Nat.cast_mul, C_mul]
    ring
  have he := step_add _ _ _ cert.initial (toPolynomial g * (toPolynomial p).derivative)
    (toPolynomial p) (toPolynomial (cert.chain.getD 1 0)) _ _ _ hprod
    (HexPolyZTheory.toPolynomial_clearDenominators p)
    (HexPolyZTheory.toPolynomial_clearDenominators (cert.chain.getD 1 0)) hh.2.2
  simpa only [SignedRemainderChain.clearDenominators, HexPolyZTheory.toPolyℚ, toPolynomial_scale, toPolynomial_mul,
    toPolynomial_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Int.coe_castRingHom]
      using he

/-- Translate a supplied terminal divisibility identity without computing a quotient. -/
private theorem terminal_checks (p q a : DensePoly Rat) (u : Rat) (hu : 0 < u)
    (h : C u * toPolynomial p = toPolynomial a * toPolynomial q) :
    let s := RemainderStep.clearDenominators (ZPoly.clearDenominators p).1 (ZPoly.clearDenominators q).1 1 ⟨u, a, 1⟩
    Int.sign s.leftScale = 1 ∧ SignedRemainderChain.subIsZero
      (DensePoly.scale s.leftScale (ZPoly.clearDenominators p).2)
      (s.quotient * (ZPoly.clearDenominators q).2) = true := by
  have hp := ZPoly.clearDenominators_pos p
  have hq := ZPoly.clearDenominators_pos q
  have hpos := step_pos _ _ 1 hp hq (by omega) ⟨u, a, 1⟩ hu (by norm_num)
  refine ⟨Int.sign_eq_one_iff_pos.mpr hpos.1, ?_⟩
  rw [subIsZero_int]
  have he := step_add _ _ 1 ⟨u, a, 1⟩ (toPolynomial p) (toPolynomial q) 0
    (HexPolyZTheory.toPolyℚ (ZPoly.clearDenominators p).2)
    (HexPolyZTheory.toPolyℚ (ZPoly.clearDenominators q).2) 0
    (HexPolyZTheory.toPolynomial_clearDenominators p)
    (HexPolyZTheory.toPolynomial_clearDenominators q) (by simp) (by simpa using h)
  simpa only [mul_zero, add_zero, HexPolyZTheory.toPolyℚ, toPolynomial_scale,
    toPolynomial_mul, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] using he

/-- Clearing the supplied chain preserves acceptance by the actual integer
checker, including singleton chains and nonconstant terminal entries. -/
theorem chain_checks (p g : DensePoly Rat) (g' : ZPoly) (d : Nat) (hd : 0 < d)
    (hclear : HexPolyZTheory.toPolyℚ g' = C (d : Rat) * toPolynomial g) (cert : SignedRemainderChain Rat)
    (h : SignedRemainderChain.check Sturm.orderSign p g cert = true) :
    SignedRemainderChain.check Int.sign (ZPoly.clearDenominators p).2
      g' (SignedRemainderChain.clearDenominators p d cert) = true := by
  have hi := initial_checks p g g' d hd hclear cert h
  have hsize : (SignedRemainderChain.clearDenominators p d cert).chain.size = cert.chain.size := by
    simp only [SignedRemainderChain.clearDenominators, Hex.Array.size_map']
  have hsrc := h
  simp only [SignedRemainderChain.check, Array.all_toList, ← Array.toList_range, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hsrc
  obtain ⟨hp, hn, hb, hh, _, hnz, hd, _, _, _, ht⟩ := hsrc
  simp only [SignedRemainderChain.check, Array.all_toList, ← Array.toList_range, hsize, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨?_, hn, ?_, ?_, rfl, ?_, ?_, hi.1, hi.2.1, hi.2.2, ?_⟩
  · simpa only [Bool.not_eq_true', DensePoly.isZero_eq_false_iff, clear_size] using hp
  · simpa only [clear_size] using hb
  · simp only [SignedRemainderChain.clearDenominators, Hex.Array.map'_eq_map, Array.getElem?_map, hh, Option.map_some]
  · rw [← hsize]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro q hq
    simp only [SignedRemainderChain.clearDenominators, Hex.Array.map'_eq_map, Array.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simpa only [Bool.not_eq_true', DensePoly.isZero_eq_false_iff, clear_size] using
      Array.all_eq_true_iff_forall_mem.mp hnz r hr
  · apply Array.all_eq_true_iff_forall_mem.mpr
    intro i hi
    simpa only [chain_entry, clear_size] using Array.all_eq_true_iff_forall_mem.mp hd i hi
  · by_cases hs : cert.chain.size = 1
    · simp only [hs, ↓reduceIte, Bool.and_eq_true] at ht ⊢
      constructor
      · simpa only [SignedRemainderChain.clearDenominators, Array.isEmpty, Hex.Array.size_ofFn'] using ht.1
      · simpa only [SignedRemainderChain.clearDenominators, Option.isNone_map] using ht.2
    · simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ht ⊢
      refine ⟨?_, ?_, ?_⟩
      · simpa only [SignedRemainderChain.clearDenominators, Hex.Array.size_ofFn'] using ht.1
      · apply Array.all_eq_true_iff_forall_mem.mpr
        intro i hi
        have hidx : i < cert.steps.size := by
          simpa only [SignedRemainderChain.clearDenominators, Hex.Array.size_ofFn'] using Array.mem_range.mp hi
        have hh := Array.all_eq_true_iff_forall_mem.mp ht.2.1 i (Array.mem_range.mpr hidx)
        have hnew := step_checks (cert.chain.getD i 0) (cert.chain.getD (i + 1) 0)
          (cert.chain.getD (i + 2) 0) (cert.steps.getD i ⟨0, 0, 0⟩) hh
        rw [chain_entry, chain_entry, chain_entry]
        have hi' : i < (SignedRemainderChain.clearDenominators p d cert).steps.size := by simpa only [SignedRemainderChain.clearDenominators, Hex.Array.size_ofFn'] using hidx
        rw [← Array.getElem_eq_getD (h := hi') ⟨0, 0, 0⟩]
        simpa only [SignedRemainderChain.clearDenominators, Hex.Array.getElem_ofFn', Fin.getElem_fin,
          ← Array.getElem_eq_getD (h := hidx) ⟨0, 0, 0⟩]
          using hnew
      · cases he : cert.terminal with
        | none => simp only [he, Bool.false_eq_true] at ht; exact ht.2.2.elim
        | some pair =>
          obtain ⟨u, q⟩ := pair
          have hh := HexRealRootsTheory.Tarski.check_terminal id (fun _ => Iff.rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) Sturm.orderSign
            (fun x => (orderSign_spec x).1) p g cert h hs u q he
          simp only [id_eq, rat_interpret] at hh
          have hterm := terminal_checks (cert.chain.getD (cert.chain.size - 2) 0)
            (cert.chain.getD (cert.chain.size - 1) 0) q u hh.1 hh.2
          simpa only [SignedRemainderChain.clearDenominators, he, Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
            ← chain_entry p d cert] using hterm

/-- Positive clearing retains head nonzeroness and both finite endpoint guards. -/
private theorem guards (p : DensePoly Rat) (I : DyadicInterval)
    (h : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) p
      (.finite I.lower.toRat) (.finite I.upper.toRat) = true) :
    TarskiCertificate.checkEndpoints EndpointSigns.intDyadic (ZPoly.clearDenominators p).2
      (.finite I.lower) (.finite I.upper) = true := by
  obtain ⟨hp, _, ha, hb⟩ := (checkEndpoints_iff (fun z : Rat => (z : ℝ)) (fun _ => Rat.cast_eq_zero)
    (fun a b => Rat.cast_add a b) (fun a b => Rat.cast_sub a b) (fun a b => Rat.cast_mul a b)
    Sturm.orderSign (fun z => (orderSign_spec z).2.1.trans Rat.cast_lt_zero.symm)
    (fun z => (orderSign_spec z).2.2.1.trans Rat.cast_eq_zero.symm)
    p (.finite I.lower.toRat) (.finite I.upper.toRat)).mp h
  have hc : ((ZPoly.clearDenominators p).1 : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (ZPoly.clearDenominators_pos p)
  apply (HexRealRootsTheory.Tarski.integer_checkEndpoints _ I).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hp' : toPolyℝ (ZPoly.clearDenominators p).2 ≠ 0 := by
      rw [toPolyℝ_clearDenominators]
      exact mul_ne_zero (C_ne_zero.mpr hc) hp
    exact hp' (toPolyℝ_eq_zero_iff.mpr hz)
  · rw [toPolyℝ_clearDenominators, Polynomial.eval_mul, Polynomial.eval_C, toReal_eq_cast_toRat]
    exact mul_ne_zero hc ha
  · rw [toPolyℝ_clearDenominators, Polynomial.eval_mul, Polynomial.eval_C, toReal_eq_cast_toRat]
    exact mul_ne_zero hc hb

/-- Clearing preserves the separate constant-terminal test for the squarefree witness. -/
private theorem lastIsConstant_eq (p : DensePoly Rat) (d : Nat) (cert : SignedRemainderChain Rat) :
    SignedRemainderChain.lastIsConstant (SignedRemainderChain.clearDenominators p d cert) = SignedRemainderChain.lastIsConstant cert := by
  simp only [SignedRemainderChain.lastIsConstant, show (SignedRemainderChain.clearDenominators p d cert).chain.size = cert.chain.size by
    simp only [SignedRemainderChain.clearDenominators, Hex.Array.size_map'], chain_entry, clear_size]

/-- Clearing a supplied chain preserves all its finite dyadic endpoint signs. -/
theorem signs_eq (p : DensePoly Rat) (d : Nat) (cert : SignedRemainderChain Rat) (x : Dyadic) :
    TarskiCertificate.signs Sturm.orderSign (EndpointSigns.ofSign Sturm.orderSign) cert.chain
        (.finite x.toRat) =
      TarskiCertificate.signs Int.sign EndpointSigns.intDyadic (SignedRemainderChain.clearDenominators p d cert).chain (.finite x) := by
  apply signs_rat_eq
  · simp only [SignedRemainderChain.clearDenominators, Hex.Array.size_map']
  · intro i
    refine ⟨((ZPoly.clearDenominators (cert.chain.getD i 0)).1 : ℝ), ?_, ?_⟩
    · exact_mod_cast ZPoly.clearDenominators_pos (cert.chain.getD i 0)
    · rw [chain_entry, HexRealRootsTheory.Tarski.interpret_int_real, toPolyℝ_clearDenominators]

/-- Translating an accepted rational certificate preserves its exact value,
literal context, and acceptance by the integer/dyadic checker. -/
theorem certificate_checks {Ctx : Type u} [DecidableEq Ctx] (context : Ctx)
    (p g : DensePoly Rat) (I : DyadicInterval) (value : Int) (cert : TarskiCertificate Rat Rat Ctx)
    (h : Sturm.check Sturm.orderSign context p g (.finite I.lower.toRat) (.finite I.upper.toRat)
      value cert = true) :
    TarskiCertificate.check Int.sign EndpointSigns.intDyadic context
      (ZPoly.clearDenominators p).2 (ZPoly.clearDenominators g).2
      (.finite I.lower) (.finite I.upper) value (TarskiCertificate.clearDenominators p g I cert) = true := by
  have hv := (HexRealRootsTheory.Tarski.check_value Sturm.orderSign
    (EndpointSigns.ofSign Sturm.orderSign) context p g
    (.finite I.lower.toRat) (.finite I.upper.toRat) value cert h).2
  simp only [Sturm.check, TarskiCertificate.check_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hctx, _, _, _, _, _, hg, hsf, hc, hr, _⟩ := h
  have hsf' := chain_checks p 1 (1 : ZPoly) 1 (by decide) (by simp [HexPolyZTheory.toPolyℚ]) cert.squarefree hsf
  have hr' := chain_checks p g (ZPoly.clearDenominators g).2 (ZPoly.clearDenominators g).1
    (ZPoly.clearDenominators_pos g) (by
      rw [← HexPolyZTheory.toPolynomial_toRatPoly, ZPoly.toRatPoly_clearDenominators,
        toPolynomial_scale]) cert.remainders hr
  have hv' : value = (TarskiCertificate.clearDenominators p g I cert).value := by
    simpa only [TarskiCertificate.clearDenominators, TarskiCertificate.fromChains, signs_eq p (ZPoly.clearDenominators g).1]
      using hv
  simp only [TarskiCertificate.clearDenominators, TarskiCertificate.check_eq, TarskiCertificate.fromChains, hctx, hv',
    guards p I hg, hsf', hr', lastIsConstant_eq, hc, decide_true,
    TarskiCertificate.signs_bounded Int.sign EndpointSigns.intDyadic HexRealRootsTheory.Tarski.integer_signs,
    Bool.and_true]

end HexSturmTheory.DenominatorClearing
