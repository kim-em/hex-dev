/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Matrix

@[expose] public section

/-! Relational reasoning about bounded executions.

Two runs of a bounded computation that differ only in their numeric allowances
take the same decisions until one of them exhausts an allowance. This module
provides the two simulation principles used for that comparison.

* `Loop.eq_of_sim`: two pure `for` loops over the same range whose bodies agree
  step by step, except that either body may stop in a "bad" state, have equal
  results unless one result is bad.
* `Same`: two `Matrix.Work` actions have the same value whenever both succeed,
  from arbitrary (unrelated) counters. It is closed under `bind`, `forIn` and
  conditionals, and every `Unit`-valued action satisfies it. -/

namespace HexGroebnerTheory.Refines.Independence

open Hex.Groebner

/-- Two loop steps agree, or one of them stops in a state satisfying `bad`. -/
def StepRel {β : Type u} (bad : β → Prop) (x y : ForInStep β) : Prop :=
  x = y ∨ (∃ b, x = .done b ∧ bad b) ∨ (∃ b, y = .done b ∧ bad b)

namespace StepRel

variable {β : Type u} {bad : β → Prop}

theorem ite {c₁ c₂ : Prop} {_ : Decidable c₁} {_ : Decidable c₂} {x₁ y₁ x₂ y₂ : ForInStep β}
    (h₁₁ : c₁ → c₂ → StepRel bad x₁ x₂) (h₁₂ : c₁ → ¬c₂ → StepRel bad x₁ y₂)
    (h₂₁ : ¬c₁ → c₂ → StepRel bad y₁ x₂) (h₂₂ : ¬c₁ → ¬c₂ → StepRel bad y₁ y₂) :
    StepRel bad (if c₁ then x₁ else y₁) (if c₂ then x₂ else y₂) := by
  by_cases a : c₁ <;> by_cases b : c₂ <;> simp only [a, b, ite_true, ite_false] <;> simp_all

theorem ite_same {c : Prop} {_ : Decidable c} {x₁ y₁ x₂ y₂ : ForInStep β}
    (h₁ : c → StepRel bad x₁ x₂) (h₂ : ¬c → StepRel bad y₁ y₂) :
    StepRel bad (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases a : c <;> simp only [a, ite_true, ite_false] <;> simp_all

theorem refl (x : ForInStep β) : StepRel bad x x := Or.inl rfl

theorem left (b : β) (y : ForInStep β) (h : bad b) :
    StepRel bad (pure (.done b) : Id (ForInStep β)) y := Or.inr (Or.inl ⟨b, rfl, h⟩)

theorem right (x : ForInStep β) {b : β} (h : bad b) :
    StepRel bad x (pure (.done b) : Id (ForInStep β)) := Or.inr (Or.inr ⟨b, rfl, h⟩)

end StepRel

namespace Loop

theorem list_sim {α β : Type u} (bad : β → Prop) (xs : List α) (init : β)
    (f g : α → β → Id (ForInStep β)) (h : ∀ a b, StepRel bad (f a b) (g a b)) :
    forIn xs init f = forIn xs init g ∨ bad (forIn xs init f) ∨ bad (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp only [List.forIn_cons]
    rcases h a init with e | ⟨b, e, hb⟩ | ⟨b, e, hb⟩
    · rw [e]
      cases g a init with
      | done b => exact Or.inl rfl
      | yield b => exact ih b
    · rw [e]; exact Or.inr (Or.inl hb)
    · rw [e]; exact Or.inr (Or.inr hb)

/-- Two pure range loops that take the same steps until one stops badly have
equal results, unless a bad stop is visible in one of the results. -/
theorem eq_of_sim {β γ : Type} (bad : β → Prop) (P : γ → Prop) (r : Std.Legacy.Range) (init : β)
    (f g : Nat → β → Id (ForInStep β)) (k : β → Id γ)
    (hstep : ∀ a b, StepRel bad (f a b) (g a b)) (hbad : ∀ b, bad b → P (k b))
    (h₁ : ¬P (forIn r init f >>= k)) (h₂ : ¬P (forIn r init g >>= k)) :
    (forIn r init f >>= k) = (forIn r init g >>= k) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at *
  rcases list_sim bad _ init f g hstep with e | hb | hb
  · rw [e]
  · exact absurd (hbad _ hb) h₁
  · exact absurd (hbad _ hb) h₂

/-- `eq_of_sim` behind a shared admission test. -/
theorem eq_of_sim_ite {β γ : Type} (bad : β → Prop) (P : γ → Prop) (c : Prop) [Decidable c] (a : Id γ)
    (r : Std.Legacy.Range) (init : β)
    (f g : Nat → β → Id (ForInStep β)) (k : β → Id γ)
    (hstep : ∀ a b, StepRel bad (f a b) (g a b)) (hbad : ∀ b, bad b → P (k b))
    (h₁ : ¬P (if c then a else forIn r init f >>= k))
    (h₂ : ¬P (if c then a else forIn r init g >>= k)) :
    (if c then a else forIn r init f >>= k) = (if c then a else forIn r init g >>= k) := by
  by_cases hc : c
  · simp only [hc, ite_true]
  · simp only [hc, ite_false] at h₁ h₂ ⊢
    exact eq_of_sim bad P r init f g k hstep hbad h₁ h₂

end Loop

/-- Two matrix actions return the same value whenever both succeed, from
arbitrary starting counters. -/
def Same {α : Type} (x y : Matrix.Work α) : Prop :=
  ∀ s₁ s₂ a₁ a₂, (x.run.run s₁).1 = .ok a₁ → (y.run.run s₂).1 = .ok a₂ → a₁ = a₂

namespace Same

variable {α β : Type}

theorem unit (x y : Matrix.Work Unit) : Same x y := fun _ _ _ _ _ _ => rfl

theorem pure (a : α) : Same (Pure.pure a : Matrix.Work α) (Pure.pure a) := by
  intro s₁ s₂ a₁ a₂ h₁ h₂
  simp only [ExceptT.run_pure, StateT.run_pure] at h₁ h₂
  cases h₁; cases h₂; rfl

theorem throw_left (e : MatrixError) (y : Matrix.Work α) : Same (throw e) y := by
  intro s₁ s₂ a₁ a₂ h₁ _
  simp [ExceptT.run_throw] at h₁

theorem throw_right (e : MatrixError) (x : Matrix.Work α) : Same x (throw e) := by
  intro s₁ s₂ a₁ a₂ _ h₂
  simp [ExceptT.run_throw] at h₂

theorem throw_bind_left (e : MatrixError) (f : α → Matrix.Work β) (y : Matrix.Work β) :
    Same (throw e >>= f) y := by
  intro s₁ s₂ a₁ a₂ h₁ _
  simp [ExceptT.run_throw] at h₁

theorem throw_bind_right (e : MatrixError) (f : α → Matrix.Work β) (x : Matrix.Work β) :
    Same x (throw e >>= f) := by
  intro s₁ s₂ a₁ a₂ _ h₂
  simp [ExceptT.run_throw] at h₂

private theorem bind_ok (x : Matrix.Work α) (f : α → Matrix.Work β) (s : MatrixStats) (b : β)
    (h : ((x >>= f).run.run s).1 = .ok b) :
    ∃ a t, x.run.run s = (.ok a, t) ∧ ((f a).run.run t).1 = .ok b := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.run, StateT.bind] at h
  change ∃ a t, x s = (.ok a, t) ∧ (f a t).1 = .ok b
  rcases hx : x s with ⟨r, t⟩
  rw [hx] at h
  cases r with
  | error e => simp [Pure.pure, StateT.pure] at h
  | ok a => exact ⟨a, t, rfl, h⟩

theorem bind {x y : Matrix.Work α} {f g : α → Matrix.Work β}
    (hxy : Same x y) (hfg : ∀ a, Same (f a) (g a)) : Same (x >>= f) (y >>= g) := by
  intro s₁ s₂ b₁ b₂ h₁ h₂
  obtain ⟨a₁, t₁, e₁, h₁⟩ := bind_ok x f s₁ b₁ h₁
  obtain ⟨a₂, t₂, e₂, h₂⟩ := bind_ok y g s₂ b₂ h₂
  have : a₁ = a₂ := hxy s₁ s₂ a₁ a₂ (by rw [e₁]) (by rw [e₂])
  subst this
  exact hfg a₁ t₁ t₂ b₁ b₂ h₁ h₂

theorem ite {c₁ c₂ : Prop} {_ : Decidable c₁} {_ : Decidable c₂} {x₁ y₁ x₂ y₂ : Matrix.Work α}
    (h₁₁ : c₁ → c₂ → Same x₁ x₂) (h₁₂ : c₁ → ¬c₂ → Same x₁ y₂)
    (h₂₁ : ¬c₁ → c₂ → Same y₁ x₂) (h₂₂ : ¬c₁ → ¬c₂ → Same y₁ y₂) :
    Same (if c₁ then x₁ else y₁) (if c₂ then x₂ else y₂) := by
  by_cases a : c₁ <;> by_cases b : c₂ <;> simp only [a, b, ite_true, ite_false] <;> simp_all

theorem ite_same {c : Prop} {_ : Decidable c} {x₁ y₁ x₂ y₂ : Matrix.Work α}
    (h₁ : c → Same x₁ x₂) (h₂ : ¬c → Same y₁ y₂) :
    Same (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases a : c <;> simp only [a, ite_true, ite_false] <;> simp_all

/-- Reading the counters is harmless: the continuations may depend on them. -/
theorem get_bind {f g : MatrixStats → Matrix.Work α} (h : ∀ s₁ s₂, Same (f s₁) (g s₂)) :
    Same (get >>= f) (get >>= g) := by
  intro s₁ s₂ a₁ a₂ h₁ h₂
  exact h s₁ s₂ s₁ s₂ a₁ a₂ h₁ h₂

/-- An action that never succeeds is related to every action. -/
theorem of_fails {x : Matrix.Work α} (y : Matrix.Work α) (h : ∀ s a, (x.run.run s).1 ≠ .ok a) :
    Same x y := fun s₁ _ a₁ _ h₁ _ => absurd h₁ (h s₁ a₁)

theorem of_fails_right (x : Matrix.Work α) {y : Matrix.Work α} (h : ∀ s a, (y.run.run s).1 ≠ .ok a) :
    Same x y := fun _ s₂ _ a₂ _ h₂ => absurd h₂ (h s₂ a₂)

theorem forIn_list {γ : Type} (xs : List γ) (init : β)
    {f g : γ → β → Matrix.Work (ForInStep β)} (h : ∀ a b, Same (f a b) (g a b)) :
    Same (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine bind (h a init) fun step => ?_
    cases step with
    | done b => exact pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β)
    {f g : Nat → β → Matrix.Work (ForInStep β)} (h : ∀ a b, Same (f a b) (g a b)) :
    Same (forIn r init f) (forIn r init g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ init h

theorem forIn_array {γ : Type} (xs : Array γ) (init : β)
    {f g : γ → β → Matrix.Work (ForInStep β)} (h : ∀ a b, Same (f a b) (g a b)) :
    Same (forIn xs init f) (forIn xs init g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list _ init h

end Same

/-- An action that never succeeds. -/
def Fails {α : Type} (x : Matrix.Work α) : Prop := ∀ s a, (x.run.run s).1 ≠ .ok a

namespace Fails

variable {α β : Type}

theorem throw (e : MatrixError) : Fails (throw e : Matrix.Work α) := by
  intro s a h
  simp [ExceptT.run_throw] at h

theorem bind (x : Matrix.Work α) {f : α → Matrix.Work β} (h : ∀ a, Fails (f a)) :
    Fails (x >>= f) := by
  intro s b hb
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.run,
    StateT.bind] at hb
  rcases hx : x s with ⟨r, t⟩
  rw [hx] at hb
  cases r with
  | error e => simp [Pure.pure, StateT.pure] at hb
  | ok a => exact h a t b hb

theorem ite {c : Prop} [Decidable c] {x y : Matrix.Work α} (hx : c → Fails x) (hy : ¬c → Fails y) :
    Fails (if c then x else y) := by
  by_cases a : c <;> simp only [a, ite_true, ite_false] <;> simp_all

end Fails

/-- Walk two actions that differ only in their allowances, relating them
pointwise: `Unit` actions, throws, equal returns, shared and differing tests,
binds and loops. -/
macro "same_walk" : tactic => `(tactic| repeat' (first
  | with_reducible exact Same.unit _ _
  | with_reducible exact Same.throw_left _ _
  | with_reducible exact Same.throw_right _ _
  | with_reducible exact Same.throw_bind_left _ _ _
  | with_reducible exact Same.throw_bind_right _ _ _
  | with_reducible exact Same.pure _
  | (with_reducible refine Same.ite_same ?_ ?_) <;> intro _
  | (with_reducible refine Same.ite ?_ ?_ ?_ ?_) <;> intro _ _
  | with_reducible refine Same.get_bind fun _ _ => ?_
  | with_reducible refine Same.bind ?_ fun _ => ?_
  | with_reducible refine Same.forIn_range _ _ fun _ _ => ?_
  | with_reducible refine Same.forIn_list _ _ fun _ _ => ?_
  | with_reducible refine Same.forIn_array _ _ fun _ _ => ?_
  | split))

/-- Show that an action throws on every path, given the hypotheses in context. -/
macro "fails_walk" : tactic => `(tactic| repeat' (first
  | exact Fails.throw _
  | refine Fails.bind _ fun _ => ?_
  | refine Fails.ite (fun _ => ?_) (fun _ => ?_)
  | (exfalso; simp_all; done)))

end HexGroebnerTheory.Refines.Independence
