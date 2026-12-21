/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula
public import HexMvPolyTheory.Correspondence
public import Mathlib.Basic.Real.Basic

public section

/-! Real interpretation of the shared formula syntax, without implicit closure. -/

namespace Hex.RealFormula

open scoped HexMvPolyTheory

/-- The six real comparisons, always against zero. -/
@[expose] def Cmp.toProp (c : Cmp) (x : ℝ) : Prop :=
  match c with
  | .eq => x = 0 | .ne => x ≠ 0
  | .lt => x < 0 | .le => x ≤ 0 | .gt => 0 < x | .ge => 0 ≤ x

/-- Real polynomial evaluation casts each integer coefficient. -/
@[expose] noncomputable def Poly.eval (p : Poly n) (ρ : Fin n → ℝ) : ℝ :=
  MvPoly.eval₂ (Int.castRingHom ℝ) ρ p

/-- Real evaluation of `p` at `ρ` is `MvPoly.eval₂` along the cast `ℤ → ℝ`. -/
theorem Poly.eval_def (p : Poly n) (ρ : Fin n → ℝ) :
    p.eval ρ = MvPoly.eval₂ (Int.castRingHom ℝ) ρ p := rfl

/-- Atom interpretation. -/
@[expose] def Atom.toProp (a : Atom n) (ρ : Fin n → ℝ) : Prop :=
  a.cmp.toProp (a.p.eval ρ)

/-- Pointwise Boolean semantics with exactly the declared free valuation. -/
@[expose] def QF.toProp (p : QF n) (ρ : Fin n → ℝ) : Prop :=
  match p with
  | .atom a => a.toProp ρ
  | .tt => True | .ff => False
  | .not p => ¬p.toProp ρ
  | .and p q => p.toProp ρ ∧ q.toProp ρ
  | .or p q => p.toProp ρ ∨ q.toProp ρ
  | .iff p q => (p.toProp ρ ↔ q.toProp ρ)

/-- An atom holds at `ρ` when its comparison with zero holds at `ρ`. -/
theorem QF.toProp_atom (a : Atom n) (ρ : Fin n → ℝ) : (QF.atom a).toProp ρ ↔ a.toProp ρ :=
  Iff.rfl

/-- `QF.tt` holds at every valuation. -/
theorem QF.toProp_tt (ρ : Fin n → ℝ) : (QF.tt : QF n).toProp ρ ↔ True := Iff.rfl

/-- `QF.ff` holds at no valuation. -/
theorem QF.toProp_ff (ρ : Fin n → ℝ) : (QF.ff : QF n).toProp ρ ↔ False := Iff.rfl

/-- `QF.not p` holds at `ρ` when `p` does not. -/
theorem QF.toProp_not (p : QF n) (ρ : Fin n → ℝ) : (QF.not p).toProp ρ ↔ ¬p.toProp ρ :=
  Iff.rfl

/-- `QF.and p q` holds at `ρ` when both `p` and `q` do. -/
theorem QF.toProp_and (p q : QF n) (ρ : Fin n → ℝ) :
    (QF.and p q).toProp ρ ↔ p.toProp ρ ∧ q.toProp ρ := Iff.rfl

/-- `QF.or p q` holds at `ρ` when `p` or `q` does. -/
theorem QF.toProp_or (p q : QF n) (ρ : Fin n → ℝ) :
    (QF.or p q).toProp ρ ↔ p.toProp ρ ∨ q.toProp ρ := Iff.rfl

/-- `QF.iff p q` holds at `ρ` when `p` and `q` have the same truth value at `ρ`. -/
theorem QF.toProp_iff (p q : QF n) (ρ : Fin n → ℝ) :
    (QF.iff p q).toProp ρ ↔ (p.toProp ρ ↔ q.toProp ρ) := Iff.rfl

/-- Append one real value after all existing parameters and outer binders. -/
@[expose] def append (ρ : Fin n → ℝ) (x : ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then ρ ⟨i.val, h⟩ else x

/-- Appending `x` to `ρ` is `Fin.snoc ρ x`, by definition: the casts in `Fin.snoc` are
between equal types. -/
theorem append_eq_snoc (ρ : Fin n → ℝ) (x : ℝ) : append ρ x = Fin.snoc (α := fun _ => ℝ) ρ x :=
  rfl

/-- Prefix interpretation proceeds from the outermost binder. -/
@[expose] def Prenex.toProp (p : Prenex n) (ρ : Fin n → ℝ) : Prop :=
  match p with
  | .matrix p => p.toProp ρ
  | .quant .existsReal p => ∃ x : ℝ, p.toProp (append ρ x)
  | .quant .forallReal p => ∀ x : ℝ, p.toProp (append ρ x)

/-- `Cmp.complement` is logical negation of a comparison with zero: `c.complement` holds at
`x` exactly when `c` fails at `x`. This is the atom case of negation normal form. -/
theorem Cmp.complement_correct (c : Cmp) (x : ℝ) :
    c.complement.toProp x ↔ ¬c.toProp x := by
  cases c <;> simp [complement, toProp, not_lt, not_le]

/-- Polarity-tracking negation normal form: `p.nnfWith neg` is equivalent to `p` at every
valuation when `neg = false`, and to `¬p` when `neg = true`. -/
theorem QF.nnfWith_correct (p : QF n) (neg : Bool) (ρ : Fin n → ℝ) :
    (p.nnfWith neg).toProp ρ ↔ if neg then ¬p.toProp ρ else p.toProp ρ := by
  induction p generalizing neg with
  | atom a => cases neg <;> simp [nnfWith, toProp, Atom.toProp, Cmp.complement_correct]
  | tt | ff => cases neg <;> simp [nnfWith, toProp]
  | not p ih => cases neg <;> simp [nnfWith, toProp, ih]
  | and p q ihp ihq | or p q ihp ihq =>
    cases neg <;> simp [nnfWith, toProp, ihp, ihq, imp_iff_not_or]
  | iff p q ihp ihq =>
    cases neg
    · simp only [nnfWith, toProp, ihp, ihq, Bool.false_eq_true, ↓reduceIte]
    · simp only [nnfWith, toProp, ihp, ihq, ↓reduceIte]; tauto

/-- Negation normal form preserves the real semantics: `p.nnf.toProp ρ ↔ p.toProp ρ` at
every valuation `ρ`. -/
theorem QF.nnf_correct (p : QF n) (ρ : Fin n → ℝ) :
    p.nnf.toProp ρ ↔ p.toProp ρ := by
  simpa [nnf] using nnfWith_correct p false ρ

/-- The expansion `p.imp q = ¬p ∨ q` is interpreted as the implication
`p.toProp ρ → q.toProp ρ`. -/
theorem QF.imp_correct (p q : QF n) (ρ : Fin n → ℝ) :
    (p.imp q).toProp ρ ↔ (p.toProp ρ → q.toProp ρ) := by
  simp [imp, toProp, imp_iff_not_or]

/-- Renaming the coordinates of a polynomial along `σ : Fin n → Fin m` commutes with real
evaluation: evaluating the renamed polynomial at `ρ` equals evaluating `p` at `ρ ∘ σ`.
This holds for every `σ`, including non-injective maps that merge terms. -/
theorem Poly.rename_correct (σ : Fin n → Fin m) (p : Poly n) (ρ : Fin m → ℝ) :
    Poly.eval (MvPoly.rename Mono.lex σ p) ρ = p.eval (ρ ∘ σ) := by
  unfold eval
  rw [← HexMvPolyTheory.eval₂_toMvPolynomial,
    HexMvPolyTheory.toMvPolynomial_rename, MvPolynomial.eval₂_rename,
    HexMvPolyTheory.eval₂_toMvPolynomial]

/-- Coordinate renaming along `σ : Fin n → Fin m` is substitution of valuations:
`(p.rename σ).toProp ρ ↔ p.toProp (ρ ∘ σ)` for every `ρ : Fin m → ℝ`. -/
theorem QF.rename_correct (σ : Fin n → Fin m) (p : QF n) (ρ : Fin m → ℝ) :
    (p.rename σ).toProp ρ ↔ p.toProp (ρ ∘ σ) := by
  induction p with
  | atom a => exact iff_of_eq (congrArg a.cmp.toProp (Poly.rename_correct σ a.p ρ))
  | tt | ff => rfl
  | not p ih => exact not_congr ih
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq
  | iff p q ihp ihq => exact iff_congr ihp ihq

/-- `QF.lift` appends an unused last coordinate: the lifted formula holds at `append ρ x`
exactly when `p` holds at `ρ`, whatever the value `x` of the new coordinate. -/
theorem QF.lift_correct (p : QF n) (ρ : Fin n → ℝ) (x : ℝ) :
    p.lift.toProp (append ρ x) ↔ p.toProp ρ := by
  simpa [lift, Function.comp_def, append] using
    p.rename_correct Fin.castSucc (append ρ x)

/-- Renaming commutes with appending a binder value: reading `append ρ x` through
`extend σ` is appending `x` to `ρ ∘ σ`. This is the binder case of
`Prenex.rename_correct`. -/
theorem append_extend (σ : Fin n → Fin m) (ρ : Fin m → ℝ) (x : ℝ) :
    append ρ x ∘ extend σ = append (ρ ∘ σ) x := by
  funext i
  by_cases h : i.val < n <;> simp [extend, append, h]

/-- Renaming the free coordinates of a prenex formula along `σ`, fixing its binders, is
substitution of valuations: `(p.rename σ).toProp ρ ↔ p.toProp (ρ ∘ σ)`. -/
theorem Prenex.rename_correct (σ : Fin n → Fin m) (p : Prenex n) (ρ : Fin m → ℝ) :
    (p.rename σ).toProp ρ ↔ p.toProp (ρ ∘ σ) := by
  induction p generalizing m with
  | matrix p => exact p.rename_correct σ ρ
  | quant q p ih =>
    cases q <;> simp only [rename, toProp]
    · exact exists_congr fun x => by rw [ih, append_extend]
    · exact forall_congr' fun x => by rw [ih, append_extend]

end Hex.RealFormula
