/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Correctness of Gauss elimination: a pivot `b*x + c = 0` of `φ` makes
`∃ x, φ` equivalent to the exact substitution of `x := -c/b`.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula Hex.MvPoly.Kernel ListPoly

namespace Gauss

/-- `natPow m k` is `m ^ k`. -/
theorem natPow_eq (m k : Nat) : natPow m k = m ^ k := by
  unfold natPow
  split
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> split <;> simp_all
  · rfl

/-- `ipow b k` is `b ^ k`. -/
theorem ipow_eq (b : Int) (k : Nat) : ipow b k = b ^ k := by
  unfold ipow
  simp only [natPow_eq]
  split
  · rename_i h
    conv_rhs => rw [show b = -(b.natAbs : Int) by omega, (Nat.odd_iff.mpr h.2).neg_pow]
    simp
  · rename_i h
    by_cases hb : b < 0
    · have heven : Even k := Nat.even_iff.mpr (by omega)
      conv_rhs => rw [show b = -(b.natAbs : Int) by omega, heven.neg_pow]
      simp
    · conv_rhs => rw [show b = (b.natAbs : Int) by omega]
      simp

/-- The monomial `mono e a` evaluates to `a` times the value of the monomial `e`. -/
theorem ev_mono (l : List ℝ) (e : List Nat) (a : Int) : ev l (mono e a) = a * evalMono l e := by
  unfold mono
  split
  · simp_all
  · simp

/-- Repeated squaring computes the power: for `k < 2 ^ fuel`, `npow n c fuel k` evaluates to the
`k`-th power of the value of `c`. -/
theorem ev_npow (l : List ℝ) (n : Nat) (c : ListPoly) :
    ∀ fuel k, k < 2 ^ fuel → ev l (npow n c fuel k) = ev l c ^ k
  | 0, k, h => by
    have : k = 0 := by simpa using h
    subst this; simp [npow]
  | fuel + 1, k, h => by
    simp only [npow]
    split
    · rename_i hk; subst hk; simp
    · have ih := ev_npow l n c fuel (k / 2) (by rw [pow_succ] at h; omega)
      have hk := Nat.div_add_mod k 2
      split
      · rename_i h2
        rw [ev_mul, ih, ← pow_add]
        congr 1; omega
      · rename_i h2
        rw [ev_mul, ev_mul, ih, ← pow_add, ← pow_succ]
        congr 1; omega

/-- The exponent of coordinate `n` in any term of `p` is at most `lastDegree n p`. -/
theorem lastExp_le {n : Nat} {p : ListPoly} {t : Term Int} (ht : t ∈ p) :
    lastExp n t.1 ≤ lastDegree n p := by
  induction p with
  | nil => cases ht
  | cons u us ih =>
    simp only [lastDegree, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- For `b ≠ 0` and a term `t` of degree at most `e` in the last coordinate `x`, the row of `t`
evaluates at `ρ` to `b ^ e` times the value of `t` at `x = -(ev ρ c) / b`. -/
theorem ev_row (ρ : List ℝ) {b : Int} (hb : b ≠ 0) (c : ListPoly) {e : Nat}
    (t : Term Int) (hk : lastExp ρ.length t.1 ≤ e) :
    ev ρ (row ρ.length b (ListPoly.neg c) e t) =
      (b : ℝ) ^ e * ((t.2 : ℝ) * evalMono (ρ ++ [-(ev ρ c) / b]) t.1) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [row]
  rw [ev_mul, ev_mono, ev_npow _ _ _ _ _ Nat.lt_two_pow_self, ev_neg, evalMono_split, ipow_eq]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj, Nat.add_sub_cancel_left]
  push_cast
  have hbk : (b : ℝ) ^ lastExp ρ.length t.1 * ((b : ℝ)⁻¹) ^ lastExp ρ.length t.1 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb', one_pow]
  rw [div_eq_mul_inv, pow_add, neg_pow, mul_pow, neg_pow]
  linear_combination (-((t.2 : ℝ) * (b : ℝ) ^ j * evalMono ρ (t.1.take ρ.length) *
    ev ρ c ^ lastExp ρ.length t.1 * (-1) ^ lastExp ρ.length t.1)) * hbk

/-- For `b ≠ 0` and `e` at least the degree of `p` in the last coordinate `x`, `substWith` evaluates
at `ρ` to `b ^ e` times the value of `p` at `x = -(ev ρ c) / b`. -/
theorem ev_substWith (ρ : List ℝ) {b : Int} (hb : b ≠ 0) (c : ListPoly) (e : Nat)
    (p : ListPoly) (h : ∀ t ∈ p, lastExp ρ.length t.1 ≤ e) :
    ev ρ (substWith ρ.length b c e p) = (b : ℝ) ^ e * ev (ρ ++ [-(ev ρ c) / b]) p := by
  simp only [substWith]
  rw [ev_mergeRows, List.map_map]
  induction p with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, Function.comp_apply,
      ev_row ρ hb c t (h t (List.mem_cons_self ..)),
      ih fun u hu => h u (List.mem_cons_of_mem _ hu), ev_cons]
    ring

/-- The scaling exponent `scale n p` is even. -/
theorem scale_even (n : Nat) (p : ListPoly) : Even (scale n p) := by
  unfold scale
  rcases Nat.even_or_odd (lastDegree n p) with h | h
  · rw [Nat.even_iff.mp h, Nat.add_zero]; exact h
  · rw [Nat.odd_iff.mp h]; exact h.add_one

/-- For `p` free of the last coordinate, dropping the exponent entries past `ρ.length` and
evaluating at `ρ` gives the value of `p` at `ρ ++ [x]`, for any `x`. -/
theorem ev_truncate (ρ : List ℝ) (x : ℝ) (p : ListPoly)
    (h : ∀ t ∈ p, lastExp ρ.length t.1 = 0) :
    ev ρ (p.map fun t => (t.1.take ρ.length, t.2)) = ev (ρ ++ [x]) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, ev_cons, evalMono_split, h t (List.mem_cons_self ..), pow_zero,
      mul_one]
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- For `b ≠ 0`, `subst` evaluates at `ρ` to `b ^ scale ρ.length p` times the value of `p` at
`x = -(ev ρ c) / b`, for `x` the last coordinate. -/
theorem ev_subst (ρ : List ℝ) {b : Int} (hb : b ≠ 0) (c p : ListPoly) :
    ev ρ (subst ρ.length b c p) = (b : ℝ) ^ scale ρ.length p * ev (ρ ++ [-(ev ρ c) / b]) p := by
  unfold subst
  split
  · rename_i h
    have hs : scale ρ.length p = 0 := by simp [scale, h]
    rw [hs, pow_zero, one_mul, ev_normalize]
    exact ev_truncate ρ _ p fun t ht => Nat.le_zero.mp (h ▸ lastExp_le ht)
  · exact ev_substWith ρ hb c _ p fun _ ht => le_trans (lastExp_le ht) (Nat.le_add_right _ _)

/-- Exact substitution of `x := -c/b`: for `b ≠ 0`, `substFormula ρ.length b c φ` holds at `ρ` iff
`φ` holds at `ρ ++ [-(ev ρ c) / b]`. The even scaling exponent preserves every sign. -/
theorem holds_substFormula (ρ : List ℝ) {b : Int} (hb : b ≠ 0) (c : ListPoly) (φ : Formula) :
    holds ρ (substFormula ρ.length b c φ) ↔ holds (ρ ++ [-(ev ρ c) / b]) φ := by
  induction φ with
  | atom p cmp =>
    have hpos : 0 < (b : ℝ) ^ scale ρ.length p :=
      (scale_even _ p).pow_pos (by exact_mod_cast hb)
    simp only [substFormula, holds_mkAtom, ev_subst ρ hb, holds]
    exact (sameSign_mul_pos hpos).cmp cmp
  | tt | ff => rfl
  | not p ih => simp [substFormula, holds, ih]
  | and p q ihp ihq => simp [substFormula, holds, ihp, ihq]
  | or p q ihp ihq => simp [substFormula, holds, ihp, ihq]
  | iff p q ihp ihq => simp [substFormula, holds, ihp, ihq]

/-- Evaluation of a monomial at `ρ` ignores the exponent entries past `ρ.length`. -/
theorem evalMono_take : ∀ (ρ : List ℝ) (e : List Nat), evalMono ρ (e.take ρ.length) = evalMono ρ e
  | [], e => by cases e <;> rfl
  | _ :: _, [] => rfl
  | _ :: ys, _ :: ks => by simp [evalMono, evalMono_take ys ks]

/-- Evaluation of a polynomial at `ρ` ignores the exponent entries past `ρ.length`. -/
theorem ev_take (ρ : List ℝ) (p : ListPoly) :
    ev ρ (p.map fun t => (t.1.take ρ.length, t.2)) = ev ρ p := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, ev_cons, evalMono_take, ih]

/-- `truncate ρ.length φ` holds at `ρ` iff `φ` does. -/
theorem holds_truncate (ρ : List ℝ) (φ : Formula) : holds ρ (truncate ρ.length φ) ↔ holds ρ φ := by
  induction φ with
  | atom p cmp => simp only [truncate, holds, ev_take]
  | tt | ff => rfl
  | not p ih => simp [truncate, holds, ih]
  | and p q ihp ihq => simp [truncate, holds, ihp, ihq]
  | or p q ihp ihq => simp [truncate, holds, ihp, ihq]
  | iff p q ihp ihq => simp [truncate, holds, ihp, ihq]

/-- `substKeep ρ.length b c φ` holds at `ρ` iff `substFormula ρ.length b c φ` does: the exponent
entries an atom free of `x` keeps are ignored by evaluation at `ρ`. -/
theorem holds_substKeep (ρ : List ℝ) (b : Int) (c : ListPoly) (φ : Formula) :
    holds ρ (substKeep ρ.length b c φ) ↔ holds ρ (substFormula ρ.length b c φ) := by
  induction φ with
  | atom p cmp =>
    simp only [substKeep, substFormula, subst, holds_mkAtom]
    split
    · rw [ev_normalize, ev_take]
    · rfl
  | tt | ff => rfl
  | not p ih => simp [substKeep, substFormula, ih]
  | and p q ihp ihq => simp [substKeep, substFormula, ihp, ihq]
  | or p q ihp ihq => simp [substKeep, substFormula, ihp, ihq]
  | iff p q ihp ihq => simp [substKeep, substFormula, ihp, ihq]

/-- A top-level equation vanishes wherever its formula holds (or, for
`neg`, fails). -/
theorem ev_of_mem_equations (l : List ℝ) :
    ∀ (neg : Bool) (φ : Formula), (if neg then ¬ holds l φ else holds l φ) →
      ∀ p ∈ equations neg φ, ev l p = 0
  | false, .atom q .eq, h, p, hp => by
    simp only [equations_atom, isEq, ite_true, List.mem_singleton] at hp
    subst hp; simpa [holds, Cmp.toProp] using h
  | true, .atom q .ne, h, p, hp => by
    simp only [equations_atom, isEq, ite_true, List.mem_singleton] at hp
    subst hp; simpa [holds, Cmp.toProp] using h
  | b, .not φ, h, p, hp => by
    simp only [equations_not] at hp
    refine ev_of_mem_equations l (!b) φ ?_ p hp
    cases b <;> simpa [holds] using h
  | false, .and φ ψ, h, p, hp => by
    simp only [equations_and, List.mem_append] at hp
    simp only [holds, Bool.false_eq_true, ↓reduceIte] at h
    rcases hp with hp | hp
    · exact ev_of_mem_equations l false φ (by simpa using h.1) p hp
    · exact ev_of_mem_equations l false ψ (by simpa using h.2) p hp
  | true, .or φ ψ, h, p, hp => by
    simp only [equations_or, List.mem_append] at hp
    simp only [holds, not_or, ↓reduceIte] at h
    rcases hp with hp | hp
    · exact ev_of_mem_equations l true φ (by simpa using h.1) p hp
    · exact ev_of_mem_equations l true ψ (by simpa using h.2) p hp
  | false, .atom _ .ne, _, p, hp | false, .atom _ .lt, _, p, hp | false, .atom _ .le, _, p, hp
  | false, .atom _ .gt, _, p, hp | false, .atom _ .ge, _, p, hp
  | true, .atom _ .eq, _, p, hp | true, .atom _ .lt, _, p, hp | true, .atom _ .le, _, p, hp
  | true, .atom _ .gt, _, p, hp | true, .atom _ .ge, _, p, hp
  | _, .tt, _, p, hp | _, .ff, _, p, hp | true, .and _ _, _, p, hp
  | false, .or _ _, _, p, hp => by
    simp [equations_atom, isEq, equations_tt, equations_ff, equations_and_true,
      equations_or_false] at hp

/-- Every polynomial in `equations neg φ` is an atom polynomial of `φ`. -/
theorem mem_polys_of_mem_equations :
    ∀ (neg : Bool) (φ : Formula) {p : ListPoly}, p ∈ equations neg φ → p ∈ Formula.polys φ
  | false, .atom q .eq, p, hp | true, .atom q .ne, p, hp => by
    simp only [equations_atom, isEq, ite_true, List.mem_singleton] at hp; simp [hp]
  | b, .not φ, p, hp => by
    simp only [equations_not] at hp
    exact mem_polys_of_mem_equations (!b) φ hp
  | false, .and φ ψ, p, hp | true, .or φ ψ, p, hp => by
    simp only [equations_and, equations_or, List.mem_append] at hp
    simp only [Formula.polys_and, Formula.polys_or, List.mem_append]
    rcases hp with hp | hp
    · exact .inl (mem_polys_of_mem_equations _ φ hp)
    · exact .inr (mem_polys_of_mem_equations _ ψ hp)
  | false, .atom _ .ne, p, hp | false, .atom _ .lt, p, hp | false, .atom _ .le, p, hp
  | false, .atom _ .gt, p, hp | false, .atom _ .ge, p, hp
  | true, .atom _ .eq, p, hp | true, .atom _ .lt, p, hp | true, .atom _ .le, p, hp
  | true, .atom _ .gt, p, hp | true, .atom _ .ge, p, hp
  | _, .tt, p, hp | _, .ff, p, hp | true, .and _ _, p, hp
  | false, .or _ _, p, hp => by
    simp [equations_atom, isEq, equations_tt, equations_ff, equations_and_true,
      equations_or_false] at hp

/-- If `linear? n p = some (b, c)`, then `b ≠ 0`, `p` has degree one in the coordinate `x = n`, its
coefficient of `x` is the integer constant `b`, and `c` is its coefficient of `x ^ 0`. -/
theorem linear?_spec {n : Nat} {p : ListPoly} {b : Int} {c : ListPoly}
    (h : linear? n p = some (b, c)) :
    b ≠ 0 ∧ lastDegree n p = 1 ∧ constVal? (coeff n 1 p) = some b ∧ c = coeff n 0 p := by
  unfold linear? at h
  split at h
  · rename_i hd
    split at h
    · rename_i b' hb'
      split at h
      · cases h
      · rename_i hne
        cases h
        exact ⟨hne, hd, hb', rfl⟩
    · cases h
  · cases h

/-- If `tryPivots` returns `ψ`, then `ψ` is `substFormula n b c φ` for the pivot data `(b, c)` of
some `p ∈ ps`. -/
theorem tryPivots_spec {n : Nat} {fits : Formula → Bool} {φ ψ : Formula} :
    ∀ {cap : Nat} {ps : List ListPoly}, tryPivots n fits φ cap ps = some ψ →
      ∃ p ∈ ps, ∃ b c, linear? n p = some (b, c) ∧ ψ = substFormula n b c φ
  | _, [], h => by simp [tryPivots] at h
  | cap, p :: ps, h => by
    simp only [tryPivots] at h
    split at h
    · rename_i b c hl
      split at h
      · split at h
        · cases h
          exact ⟨p, List.mem_cons_self .., b, c, hl, rfl⟩
        · obtain ⟨q, hq, rest⟩ := tryPivots_spec h
          exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩
      · obtain ⟨q, hq, rest⟩ := tryPivots_spec h
        exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩
    · obtain ⟨q, hq, rest⟩ := tryPivots_spec h
      exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩

/-- If `eliminate?` returns `ψ`, then `ψ = substFormula n b c φ` for some polynomial `p` in
`equations false φ` with `linear? n p = some (b, c)`. -/
theorem eliminate?_spec {n cap : Nat} {fits : Formula → Bool} {φ ψ : Formula}
    (h : eliminate? n cap fits φ = some ψ) :
    ∃ p ∈ equations false φ, ∃ b c, linear? n p = some (b, c) ∧ ψ = substFormula n b c φ :=
  tryPivots_spec h

/-- A polynomial of degree one in the last coordinate `x`, with constant coefficient `b` of `x`,
evaluates at `ρ ++ [x]` to `b * x` plus the value at `ρ` of its coefficient of `x ^ 0`. -/
theorem ev_linear (ρ : List ℝ) (x : ℝ) {p : ListPoly} {b : Int}
    (hd : lastDegree ρ.length p = 1) (hb : constVal? (coeff ρ.length 1 p) = some b) :
    ev (ρ ++ [x]) p = b * x + ev ρ (coeff ρ.length 0 p) := by
  rw [ev_split ρ x p (by omega), ev_constVal hb]
  have h2 : ev ρ (coeff ρ.length 2 p) = 0 := by
    rw [ev_coeff]
    have : p.filter (fun t => lastExp ρ.length t.1 = 2) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      have := lastExp_le (n := ρ.length) ht
      simp only [decide_eq_true_eq]
      omega
    simp [this]
  rw [h2]; ring

/-- Gauss elimination: for a pivot `p = b*x + c` of `φ`, `∃ x, φ` is the
substitution of its root. -/
theorem exists_iff (ρ : List ℝ) {φ : Formula} {p : ListPoly} (hp : p ∈ equations false φ)
    {b : Int} {c : ListPoly} (h : linear? ρ.length p = some (b, c)) :
    (∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ (substFormula ρ.length b c φ) := by
  obtain ⟨hb, hd, hb', rfl⟩ := linear?_spec h
  rw [holds_substFormula ρ hb]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hx => ⟨_, hx⟩⟩
  have h0 := ev_of_mem_equations (ρ ++ [x]) false φ (by simpa using hx) p hp
  rw [ev_linear ρ x hd hb'] at h0
  have hb'' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have : x = -(ev ρ (coeff ρ.length 0 p)) / b := by
    field_simp; linarith
  rwa [← this]

/-- Gauss elimination is correct: if `eliminate? ρ.length cap fits φ = some ψ`, then `∃ x, φ` holds
at `ρ` iff `ψ` does. -/
theorem eliminate?_correct (ρ : List ℝ) {cap : Nat} {fits : Formula → Bool} {φ ψ : Formula}
    (h : eliminate? ρ.length cap fits φ = some ψ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ ψ := by
  obtain ⟨p, hp, b, c, hl, rfl⟩ := eliminate?_spec h
  exact exists_iff ρ hp hl

/-- If `linear?` succeeds on `ps.getD i []`, that entry is a member of `ps`: the default `[]` is
never a pivot. -/
theorem mem_of_getD_linear? {n i : Nat} {ps : List ListPoly} {b : Int} {c : ListPoly}
    (h : linear? n (ps.getD i []) = some (b, c)) : ps.getD i [] ∈ ps := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases hi : ps[i]? with
  | none => rw [hi] at h; simp [linear?, lastDegree] at h
  | some p => simpa using List.mem_of_getElem? hi

/-- A list of length `k + 1` is a list of length `k` followed by one more element, so an existential
over the former splits into existentials over the latter. -/
theorem exists_split {k : Nat} (P : List ℝ → Prop) :
    (∃ w : List ℝ, w.length = k + 1 ∧ P w) ↔ ∃ u : List ℝ, u.length = k ∧ ∃ x, P (u ++ [x]) := by
  constructor
  · rintro ⟨w, hw, hp⟩
    have hne : w ≠ [] := by rintro rfl; simp at hw
    refine ⟨w.dropLast, by simp [hw], w.getLast hne, ?_⟩
    rwa [List.dropLast_append_getLast hne]
  · rintro ⟨u, hu, x, hp⟩
    exact ⟨u ++ [x], by simp [hu], hp⟩

/-- A successful batch eliminates `∃` of the last `sel.length` coordinates. -/
theorem batch_correct :
    ∀ {m : Nat} {sel : List Nat} {φ ψ : Formula}, batch m sel φ = some ψ →
      ∀ (ρ : List ℝ), ρ.length + sel.length = m →
        ((∃ w : List ℝ, w.length = sel.length ∧ holds (ρ ++ w) φ) ↔ holds ρ ψ)
  | _, [], φ, ψ, h, ρ, _ => by
    simp only [batch, Option.some.injEq] at h
    subst h
    simp
  | 0, _ :: _, _, _, h, _, _ => by simp [batch] at h
  | m + 1, i :: is, φ, ψ, h, ρ, hρ => by
    simp only [batch] at h
    split at h
    · rename_i b c hl
      simp only [List.length_cons] at hρ ⊢
      rw [exists_split, ← batch_correct h ρ (by omega)]
      refine exists_congr fun u => and_congr_right fun hu => ?_
      have hl' : linear? (ρ ++ u).length ((equations false φ).getD i []) = some (b, c) := by
        rw [List.length_append, hu]; rwa [show ρ.length + is.length = m by omega]
      have := exists_iff (ρ ++ u) (mem_of_getD_linear? hl) hl'
      simp only [List.append_assoc] at this
      rw [this, ← holds_substKeep, List.length_append, hu, show ρ.length + is.length = m by omega]
    · cases h

end Gauss

end Hex.VirtualSubst
