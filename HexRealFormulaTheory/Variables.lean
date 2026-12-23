/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.Semantics
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! Interpretation laws for coordinate removal, reordering, and binder exchange. -/

namespace Hex.RealFormula

open scoped BigOperators HexMvPolyTheory

/-- Moving coordinate `i` to the last slot by a transposition is substitution of valuations:
the result holds at `ρ` exactly when `p` holds at `ρ` read through the same transposition. -/
theorem QF.moveLast_correct (i : Fin (n + 1)) (p : QF (n + 1)) (ρ : Fin (n + 1) → ℝ) :
    (p.moveLast i).toProp ρ ↔ p.toProp (ρ ∘ exchange i ⟨n, Nat.lt_succ_self n⟩) :=
  p.rename_correct _ ρ

/-- Removing coordinate `i` from a monomial with exponent `0` at `i` leaves its value
unchanged, at the valuation read through `i.succAbove`. -/
private theorem prod_remove (i : Fin (n + 1)) (m : Mono (n + 1))
    (ρ : Fin (n + 1) → ℝ) (h : m[i] = 0) :
    Mono.prod (ρ ∘ i.succAbove) (MvPoly.removeVar i m) = Mono.prod ρ m := by
  rw [HexMvPolyTheory.monoProd_eq_prod, HexMvPolyTheory.monoProd_eq_prod,
    Fin.prod_univ_succAbove _ i]
  have hm : HexMvPolyTheory.monoEquiv m i = 0 := by simpa using h
  rw [hm, pow_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  by_cases hj : j.val < i.val <;> simp [MvPoly.removeVar, Fin.succAbove, Fin.lt_def, hj]

/-- Deleting coordinate `i` from every exponent vector of a polynomial of degree `0` in `i`
preserves real evaluation, at the valuation restricted along `i.succAbove`. -/
private theorem eval_remove (i : Fin (n + 1)) (p : Poly (n + 1))
    (ρ : Fin (n + 1) → ℝ) (h : p.degreeOf i = 0) :
    Poly.eval (MvPoly.ofTerms (p.termsList.map fun (m, c) => (MvPoly.removeVar i m, c)))
      (ρ ∘ i.succAbove) = p.eval ρ := by
  unfold Poly.eval
  rw [MvPoly.eval₂_ofTerms (f := Int.castRingHom ℝ) (x := ρ ∘ i.succAbove)
      (by simp) (by intros; simp),
    MvPoly.eval₂_eq, List.foldl_map]
  apply List.foldl_congr
  intro acc t ht
  have ht' : t.1 ∈ p.monomials := List.mem_map.mpr ⟨t, ht, rfl⟩
  have hm := MvPoly.degreeOf_monomial_le i p ht'
  rw [h] at hm
  rw [prod_remove i t.1 ρ (Nat.eq_zero_of_le_zero hm)]

/-- Removing an absent coordinate preserves the formula at the restricted valuation. -/
theorem QF.drop_correct (i : Fin (n + 1)) (p : QF (n + 1))
    (h : p.degree i = 0) (ρ : Fin (n + 1) → ℝ) :
    (p.drop i h).toProp (ρ ∘ i.succAbove) ↔ p.toProp ρ := by
  induction p with
  | atom a => exact iff_of_eq (congrArg a.cmp.toProp (eval_remove i a.p ρ h))
  | tt | ff => rfl
  | not p ih => exact not_congr (ih h)
  | and p q ihp ihq =>
    have hp : p.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_left ..).trans_eq h)
    have hq : q.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_right ..).trans_eq h)
    exact and_congr (ihp hp) (ihq hq)
  | or p q ihp ihq =>
    have hp : p.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_left ..).trans_eq h)
    have hq : q.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_right ..).trans_eq h)
    exact or_congr (ihp hp) (ihq hq)
  | iff p q ihp ihq =>
    have hp : p.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_left ..).trans_eq h)
    have hq : q.degree i = 0 := Nat.eq_zero_of_le_zero ((Nat.le_max_right ..).trans_eq h)
    exact iff_congr (ihp hp) (ihq hq)

/-- Converting another lawful order to the public lexicographic order preserves evaluation. -/
theorem Poly.reorder_correct {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (p : MvPoly n Int cmp) (ρ : Fin n → ℝ) :
    Poly.eval (MvPoly.reorder Mono.lex p) ρ = MvPoly.eval₂ (Int.castRingHom ℝ) ρ p := by
  unfold Poly.eval
  rw [← HexMvPolyTheory.eval₂_toMvPolynomial,
    HexMvPolyTheory.toMvPolynomial_reorder, HexMvPolyTheory.eval₂_toMvPolynomial]

/-- Appending `x` then `y` and exchanging the last two coordinates is appending `y` then `x`.
This is the valuation identity behind `Prenex.swap_correct`. -/
theorem append_swap (ρ : Fin n → ℝ) (x y : ℝ) :
    append (append ρ x) y ∘ QF.exchange ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
      append (append ρ y) x := by
  funext i
  by_cases hi : i.val = n
  · have : i = ⟨n, by omega⟩ := Fin.ext hi
    rw [this]
    simp [QF.exchange, append]
  · by_cases hj : i.val = n + 1
    · have : i = ⟨n + 1, by omega⟩ := Fin.ext hj
      rw [this]
      simp [QF.exchange, append]
    · have hn : i.val < n := by omega
      have h1 : i ≠ ⟨n, by omega⟩ := fun e => hi (congrArg Fin.val e)
      have h2 : i ≠ ⟨n + 1, by omega⟩ := fun e => hj (congrArg Fin.val e)
      simp [QF.exchange, append, h1, h2, hn, Nat.lt_succ_of_lt hn]

/-- If `p.swap? depth = some q`, then `q` and `p` are equivalent at every free valuation.
`swap?` succeeds only when the quantifiers at prefix positions `depth` and `depth + 1` have
the same kind, so a quantifier alternation is never exchanged. -/
theorem Prenex.swap_correct (depth : Nat) (p q : Prenex n) (ρ : Fin n → ℝ)
    (h : p.swap? depth = some q) : q.toProp ρ ↔ p.toProp ρ := by
  induction depth generalizing n with
  | zero =>
    cases p with
    | matrix _ => simp [swap?] at h
    | quant k p =>
      cases p with
      | matrix _ => simp [swap?] at h
      | quant l p =>
        simp only [swap?] at h
        split at h
        · rename_i hkl
          have : k = l := by simpa using hkl
          subst l
          cases h
          cases k <;> simp only [toProp, rename_correct, append_swap]
          · exact exists_comm
          · exact forall_comm
        · contradiction
  | succ depth ih =>
    cases p with
    | matrix _ => simp [swap?] at h
    | quant k p =>
      cases hs : p.swap? depth with
      | none => simp [swap?, hs] at h
      | some p' =>
        simp [swap?, hs] at h
        subst q
        cases k
        · exact exists_congr fun x => ih p p' (append ρ x) hs
        · exact forall_congr' fun x => ih p p' (append ρ x) hs

end Hex.RealFormula
