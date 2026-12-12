/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

@[expose] public section

/-! Lockstep simulation of two pure range loops.

`Loop.rel`: two `for` loops over the same range `[a:b]` whose bodies, from
states related by `R i` at index `i`, either both continue with states related
by `R (i + 1)` or both stop with states related by `D`, end in states related
by `D`, provided `R b` implies `D`. The relation may carry invariants of either
run, such as a bound on its work counter. -/

namespace HexGroebnerTheory.Refines.Settle.Loop

/-- Two loop steps continue related by `Y` or stop related by `D`. -/
def Step {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) : ForInStep β₁ → ForInStep β₂ → Prop
  | .yield x, .yield y => Y x y
  | .done x, .done y => D x y
  | _, _ => False

@[simp] theorem step_yield {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : β₁) (y : β₂) :
    Step Y D (.yield x) (.yield y) ↔ Y x y := Iff.rfl

@[simp] theorem step_done {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : β₁) (y : β₂) :
    Step Y D (.done x) (.done y) ↔ D x y := Iff.rfl

@[simp] theorem step_yield_done {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : β₁) (y : β₂) :
    Step Y D (.yield x) (.done y) ↔ False := Iff.rfl

@[simp] theorem step_done_yield {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : β₁) (y : β₂) :
    Step Y D (.done x) (.yield y) ↔ False := Iff.rfl

@[simp] theorem step_pure {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : ForInStep β₁) (y : ForInStep β₂) :
    Step Y D (pure x : Id _) (pure y : Id _) ↔ Step Y D x y := Iff.rfl

@[simp] theorem step_pure_left {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : ForInStep β₁) (y : ForInStep β₂) :
    Step Y D (pure x : Id _) y ↔ Step Y D x y := Iff.rfl

@[simp] theorem step_pure_right {β₁ β₂ : Type} (Y D : β₁ → β₂ → Prop) (x : ForInStep β₁) (y : ForInStep β₂) :
    Step Y D x (pure y : Id _) ↔ Step Y D x y := Iff.rfl

theorem pure_id {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- Continuations of related loop results. -/
theorem bind_rel {β₁ β₂ γ₁ γ₂ : Type} {x₁ : Id β₁} {x₂ : Id β₂} {K₁ : β₁ → Id γ₁} {K₂ : β₂ → Id γ₂}
    (D : β₁ → β₂ → Prop) (P : γ₁ → γ₂ → Prop) (hx : D x₁ x₂) (hK : ∀ a b, D a b → P (K₁ a) (K₂ b)) :
    P (x₁ >>= K₁) (x₂ >>= K₂) := hK _ _ hx

theorem rel_range' {β₁ β₂ : Type} (R : Nat → β₁ → β₂ → Prop) (D : β₁ → β₂ → Prop)
    (f : Nat → β₁ → Id (ForInStep β₁)) (g : Nat → β₂ → Id (ForInStep β₂)) (b : Nat)
    (hstep : ∀ i, i < b → ∀ x y, R i x y → Step (R (i + 1)) D (f i x) (g i y))
    (hend : ∀ x y, R b x y → D x y) :
    ∀ n i x y, i + n = b → R i x y →
      D (forIn (m := Id) (List.range' i n) x f) (forIn (m := Id) (List.range' i n) y g) := by
  intro n
  induction n with
  | zero => intro i x y e h; simp only [Nat.add_zero] at e; subst e; exact hend x y h
  | succ n ih =>
    intro i x y e h
    simp only [List.range'_succ, List.forIn_cons]
    have hs := hstep i (by omega) x y h
    revert hs
    cases f i x <;> cases g i y <;> simp only [step_yield, step_done, step_yield_done,
      step_done_yield, false_implies]
    · intro h; exact h
    · intro h; exact ih (i + 1) _ _ (by omega) h

/-- **Lockstep loops.** Two range loops whose bodies agree up to `R`. -/
theorem rel {β₁ β₂ : Type} (R : Nat → β₁ → β₂ → Prop) (D : β₁ → β₂ → Prop) {a b : Nat}
    (hab : a ≤ b) {x : β₁} {y : β₂}
    (f : Nat → β₁ → Id (ForInStep β₁)) (g : Nat → β₂ → Id (ForInStep β₂))
    (hinit : R a x y)
    (hstep : ∀ i, a ≤ i → i < b → ∀ x y, R i x y → Step (R (i + 1)) D (f i x) (g i y))
    (hend : ∀ x y, R b x y → D x y) :
    D (forIn (m := Id) [a:b] x f) (forIn (m := Id) [a:b] y g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have := rel_range' (fun i x y => a ≤ i ∧ R i x y) D f g b
    (fun i hi x y h => by
      have := hstep i h.1 hi x y h.2
      revert this
      cases f i x <;> cases g i y <;> simp only [step_yield, step_done, step_yield_done,
        step_done_yield, imp_self]
      intro h'; exact ⟨by omega, h'⟩)
    (fun x y h => hend x y h.2) (b - a) a x y (by omega) ⟨Nat.le_refl _, hinit⟩
  simpa [Nat.add_sub_cancel] using this

end HexGroebnerTheory.Refines.Settle.Loop
