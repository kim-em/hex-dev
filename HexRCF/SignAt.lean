/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.SignAtCheck
public import HexRealRootsTheory.ChainCorrespond

public section

/-!
# Correctness of the kernel-reduced dyadic signs

`signAt p x` equals `Hex.dyadicSign (p.evalDyadic x)` and `varAt chain x`
equals `Hex.sturmVarAt chain x`. Both proofs pass through the real values: the
homogenized integer has the sign of `p(x)` because the scale is a positive
power of two.
-/

namespace Hex.RCF

open HexRealRootsTheory (sign_dyadicSign evalDyadic_eq_fold)

namespace SignAt

/-- Real Horner evaluation of integer coefficients. -/
private noncomputable def hornerR (r : ℝ) (cs : List Int) : ℝ :=
  cs.foldr (fun (c : Int) (acc : ℝ) => (c : ℝ) + r * acc) 0

private theorem toReal_fold (x : Dyadic) : ∀ cs : List Int,
    HexRealRootsTheory.Dyadic.toReal (cs.foldr (fun c acc => Dyadic.ofInt c + x * acc) 0) =
      hornerR (HexRealRootsTheory.Dyadic.toReal x) cs
  | [] => by simp [hornerR]
  | c :: cs => by
      simp only [List.foldr_cons, hornerR] at *
      rw [HexRealRootsTheory.toReal_add, HexRealRootsTheory.toReal_mul,
        HexRealRootsTheory.toReal_ofInt, toReal_fold x cs]
      rfl

private theorem horner_cast (x : Int) : ∀ cs, (horner x cs : ℝ) = hornerR x cs
  | [] => by simp [horner, hornerR]
  | c :: cs => by
      simp only [horner, hornerR, List.foldr_cons] at *
      push_cast
      rw [horner_cast x cs]
      rfl

private theorem hornerR_cons (r : ℝ) (c : Int) (cs : List Int) :
    hornerR r (c :: cs) = (c : ℝ) + r * hornerR r cs := rfl

private theorem hom_cast (n b : Int) (hb : 0 < b) : ∀ cs,
    0 < (hom n b cs).2 ∧
      ((hom n b cs).1 : ℝ) * b = ((hom n b cs).2 : ℝ) * hornerR ((n : ℝ) / b) cs
  | [] => by simp [hom, hornerR]
  | c :: cs => by
      obtain ⟨hpos, hval⟩ := hom_cast n b hb cs
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      have e : (b : ℝ) * ((n : ℝ) / b) = n := mul_div_cancel₀ _ hb'
      refine ⟨Int.mul_pos hpos hb, ?_⟩
      show (((c * (hom n b cs).2 + n * (hom n b cs).1 : Int)) : ℝ) * b =
        (((hom n b cs).2 * b : Int) : ℝ) * hornerR ((n : ℝ) / b) (c :: cs)
      rw [hornerR_cons]
      push_cast
      linear_combination (n : ℝ) * hval -
        ((hom n b cs).2 * hornerR ((n : ℝ) / b) cs) * e

/-- Equal real signs determine the exact dyadic sign. -/
private theorem dyadicSign_eq_sign {d : Dyadic} {v : Int}
    (h : SignType.sign (HexRealRootsTheory.Dyadic.toReal d) = SignType.sign (v : ℝ)) :
    Hex.dyadicSign d = v.sign := by
  have h1 := sign_dyadicSign d
  rw [h, sign_intCast, sign_intCast] at h1
  have hd : (Hex.dyadicSign d).sign = Hex.dyadicSign d := by
    cases d with
    | zero => rfl
    | ofOdd n k _ =>
        simp only [Hex.dyadicSign]
        split <;> rfl
  rw [← hd, Int.sign_eq_sign, Int.sign_eq_sign, h1]

private theorem toReal_ofOdd (n k : Int) (hn : n % 2 = 1) :
    HexRealRootsTheory.Dyadic.toReal (Dyadic.ofOdd n k hn) = (n : ℝ) * 2 ^ (-k) := by
  rw [HexRealRootsTheory.toReal_eq_cast_toRat, Dyadic.toRat_ofOdd_eq_mul_two_pow]
  push_cast
  ring

/-- The compiled coefficient sign is the exact sign of the dyadic Horner fold. -/
theorem signCoeffs_eq (cs : List Int) (x : Dyadic) :
    signCoeffs cs x =
      Hex.dyadicSign (cs.foldr (fun c acc => Dyadic.ofInt c + x * acc) 0) := by
  rcases x with _ | ⟨n, (_ | km) | km, hn⟩
  · simp only [signCoeffs]
    symm
    apply dyadicSign_eq_sign
    rw [toReal_fold]
    cases cs with
    | nil => simp [hornerR]
    | cons c cs => simp [hornerR_cons]
  · simp only [signCoeffs]
    symm
    apply dyadicSign_eq_sign
    rw [toReal_fold, horner_cast, toReal_ofOdd]
    simp
  · simp only [signCoeffs]
    symm
    apply dyadicSign_eq_sign
    rw [toReal_fold]
    have hb : (0 : Int) < ((2 ^ (km + 1) : Nat) : Int) := by positivity
    obtain ⟨hpos, hval⟩ := hom_cast n _ hb cs
    rw [toReal_ofOdd]
    have hx : (n : ℝ) * 2 ^ (-(Int.ofNat (km + 1))) =
        (n : ℝ) / (((2 ^ (km + 1) : Nat) : Int) : ℝ) := by
      rw [zpow_neg, div_eq_mul_inv]
      push_cast
      rfl
    rw [hx]
    have hbR : (0 : ℝ) < (((2 ^ (km + 1) : Nat) : Int) : ℝ) := by exact_mod_cast hb
    have hwR : (0 : ℝ) < ((hom n ((2 ^ (km + 1) : Nat) : Int) cs).2 : ℝ) := by
      exact_mod_cast hpos
    have hscale : SignType.sign (((hom n ((2 ^ (km + 1) : Nat) : Int) cs).1 : ℝ)) =
        SignType.sign (((hom n ((2 ^ (km + 1) : Nat) : Int) cs).1 : ℝ) *
          (((2 ^ (km + 1) : Nat) : Int) : ℝ)) := by
      rw [sign_mul, sign_pos hbR, mul_one]
    rw [hscale, hval, sign_mul, sign_pos hwR, one_mul]
  · simp only [signCoeffs]
    symm
    apply dyadicSign_eq_sign
    rw [toReal_fold, horner_cast, toReal_ofOdd]
    congr 2
    push_cast
    rw [Int.negSucc_eq, neg_neg]
    norm_cast

end SignAt

/-- The kernel-reduced sign is the exact dyadic sign of the evaluation. -/
theorem signAt_eq (p : ZPoly) (x : Dyadic) :
    signAt p x = Hex.dyadicSign (p.evalDyadic x) := by
  rw [signAt_eq_impl, signAtImpl, SignAt.signCoeffs_eq, evalDyadic_eq_fold,
    ← Array.foldr_toList]
  rfl

/-- Zero-skipping variation counting with a previous nonzero sign. -/
private theorem varChain_eq (x : Dyadic) : ∀ (qs : List ZPoly) (last : Int),
    SignAt.varChain x qs last =
      if last = 0 then
        Hex.signVar.go ((qs.map fun q => Hex.dyadicSign (q.evalDyadic x)).filter (· != 0))
      else
        Hex.signVar.go
          (last :: (qs.map fun q => Hex.dyadicSign (q.evalDyadic x)).filter (· != 0))
  | [], last => by
      split <;> simp [SignAt.varChain, Hex.signVar.go]
  | q :: qs, last => by
      have hs : SignAt.signCoeffs (DensePoly.coeffs q).toList x =
          Hex.dyadicSign (q.evalDyadic x) := by
        have := signAt_eq q x
        rw [signAt_eq_impl] at this
        exact this
      simp only [SignAt.varChain, hs, SignAt.step, List.map_cons]
      by_cases h0 : Hex.dyadicSign (q.evalDyadic x) = 0
      · rw [ite_eq_left h0, varChain_eq x qs last, List.filter_cons_of_neg (by simp [h0])]
      · rw [ite_eq_right h0, varChain_eq x qs, ite_eq_right h0,
          List.filter_cons_of_pos (by simpa using h0)]
        by_cases hl : last = 0
        · subst hl
          simp
        · rw [ite_eq_right hl, Hex.signVar.go]

/-- The kernel-reduced variation count is the Sturm variation count. -/
theorem varAt_eq (chain : Array ZPoly) (x : Dyadic) :
    varAt chain x = Hex.sturmVarAt chain x := by
  rw [varAt_eq_impl, varAtImpl, varChain_eq, ite_eq_left rfl, Hex.sturmVarAt, Hex.signVar]

end Hex.RCF
