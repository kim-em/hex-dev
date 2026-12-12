/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Runtime
import all HexGroebner.Runtime
import all HexGroebner.Monomial

@[expose] public section

/-! Relational reasoning about bounded computations on workspaces.

The values of a workspace are its monomial table, except the table's cumulative
`work` counter and its reusable coordinate buffer, and its support scratch; its
statistics are counters. `Rel x y`
says that two successful runs of `x` and `y`, from workspaces with the same
values, return the same value and again leave workspaces with the same values.
It is closed under `bind`, `forIn` and conditionals; reading the workspace is
allowed when the continuations agree on workspaces with the same values, and
the allowance charges `spend` and `allocate` are related for all limits. -/

namespace HexGroebnerTheory.Refines.Independence

open Hex.Groebner

/-- Two workspaces with the same values: equal monomial tables apart from the
table's `work` counter and reusable coordinate buffer, and equal support
scratch. Statistics are unconstrained. -/
def Agree (s₁ s₂ : Workspace) : Prop :=
  { s₁.table with work := 0, workspace := {} } = { s₂.table with work := 0, workspace := {} } ∧
    s₁.support = s₂.support

namespace Agree

theorem refl (s : Workspace) : Agree s s := ⟨rfl, rfl⟩

theorem stats {s₁ s₂ : Workspace} (h : Agree s₁ s₂) (a b : Statistics) :
    Agree { s₁ with statistics := a } { s₂ with statistics := b } := h

theorem degree {s₁ s₂ : Workspace} (h : Agree s₁ s₂) (id : Nat) :
    s₁.table.degree id = s₂.table.degree id := by
  have e₁ : s₁.table.degree id = ({ s₁.table with work := 0, workspace := {} }).degree id := rfl
  have e₂ : s₂.table.degree id = ({ s₂.table with work := 0, workspace := {} }).degree id := rfl
  rw [e₁, e₂, h.1]

end Agree

/-- Two computations return the same value, and leave workspaces with the same
values, whenever both succeed from workspaces with the same values. -/
def Rel {α : Type} (x y : Computation α) : Prop :=
  ∀ s₁ s₂ a₁ a₂ t₁ t₂, Agree s₁ s₂ → x.run.run s₁ = (.ok a₁, t₁) → y.run.run s₂ = (.ok a₂, t₂) →
    a₁ = a₂ ∧ Agree t₁ t₂

namespace Rel

variable {α β : Type}

theorem pure (a : α) : Rel (Pure.pure a : Computation α) (Pure.pure a) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ hs h₁ h₂
  cases h₁; cases h₂
  exact ⟨rfl, hs⟩

private theorem throw_run (e : ComputeError) (s : Workspace) :
    (throw e : Computation α).run.run s = (.error e, s) := rfl

theorem throw_left (e : ComputeError) (y : Computation α) : Rel (throw e) y := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ _ h₁ _
  rw [throw_run] at h₁; cases h₁

theorem throw_right (e : ComputeError) (x : Computation α) : Rel x (throw e) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ _ _ h₂
  rw [throw_run] at h₂; cases h₂

private theorem bind_ok (x : Computation α) (f : α → Computation β) (s : Workspace) (b : β)
    (t : Workspace) (h : (x >>= f).run.run s = (.ok b, t)) :
    ∃ a u, x.run.run s = (.ok a, u) ∧ (f a).run.run u = (.ok b, t) := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.run,
    StateT.bind] at h
  change ∃ a u, x s = (.ok a, u) ∧ f a u = (.ok b, t)
  rcases hx : x s with ⟨r, u⟩
  rw [hx] at h
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, u, rfl, h⟩

theorem throw_bind_left (e : ComputeError) (f : α → Computation β) (y : Computation β) :
    Rel (throw e >>= f) y := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ _ h₁ _
  obtain ⟨a, u, h, -⟩ := bind_ok _ _ _ _ _ h₁
  rw [throw_run] at h; cases h

theorem throw_bind_right (e : ComputeError) (f : α → Computation β) (x : Computation β) :
    Rel x (throw e >>= f) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ _ _ h₂
  obtain ⟨a, u, h, -⟩ := bind_ok _ _ _ _ _ h₂
  rw [throw_run] at h; cases h

theorem bind {x y : Computation α} {f g : α → Computation β}
    (hxy : Rel x y) (hfg : ∀ a, Rel (f a) (g a)) : Rel (x >>= f) (y >>= g) := by
  intro s₁ s₂ b₁ b₂ t₁ t₂ hs h₁ h₂
  obtain ⟨a₁, u₁, e₁, h₁⟩ := bind_ok x f s₁ b₁ t₁ h₁
  obtain ⟨a₂, u₂, e₂, h₂⟩ := bind_ok y g s₂ b₂ t₂ h₂
  obtain ⟨rfl, hu⟩ := hxy s₁ s₂ a₁ a₂ u₁ u₂ hs e₁ e₂
  exact hfg a₁ u₁ u₂ b₁ b₂ t₁ t₂ hu h₁ h₂

/-- Reading the workspace is harmless when the continuations agree on
workspaces with the same values. -/
theorem get_bind {f g : Workspace → Computation α}
    (h : ∀ s₁ s₂, Agree s₁ s₂ → Rel (f s₁) (g s₂)) : Rel (get >>= f) (get >>= g) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ hs h₁ h₂
  exact h s₁ s₂ hs s₁ s₂ a₁ a₂ t₁ t₂ hs h₁ h₂

theorem set {u₁ u₂ : Workspace} (h : Agree u₁ u₂) :
    Rel (MonadStateOf.set u₁ : Computation PUnit) (MonadStateOf.set u₂) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ _ h₁ h₂
  change (Except.ok PUnit.unit, u₁) = _ at h₁
  change (Except.ok PUnit.unit, u₂) = _ at h₂
  cases h₁; cases h₂
  exact ⟨rfl, h⟩

theorem ite {c₁ c₂ : Prop} {_ : Decidable c₁} {_ : Decidable c₂} {x₁ y₁ x₂ y₂ : Computation α}
    (h₁₁ : c₁ → c₂ → Rel x₁ x₂) (h₁₂ : c₁ → ¬c₂ → Rel x₁ y₂)
    (h₂₁ : ¬c₁ → c₂ → Rel y₁ x₂) (h₂₂ : ¬c₁ → ¬c₂ → Rel y₁ y₂) :
    Rel (if c₁ then x₁ else y₁) (if c₂ then x₂ else y₂) := by
  by_cases a : c₁ <;> by_cases b : c₂ <;> simp only [a, b, ite_true, ite_false] <;> simp_all

theorem ite_iff {c₁ c₂ : Prop} {_ : Decidable c₁} {_ : Decidable c₂} {x₁ y₁ x₂ y₂ : Computation α}
    (hc : c₁ ↔ c₂) (h₁ : c₁ → Rel x₁ x₂) (h₂ : ¬c₁ → Rel y₁ y₂) :
    Rel (if c₁ then x₁ else y₁) (if c₂ then x₂ else y₂) := by
  by_cases a : c₁
  · simp only [a, hc.mp a, ite_true]; exact h₁ a
  · simp only [a, mt hc.mpr a, ite_false]; exact h₂ a

/-- A step that only reads the workspace may return different values, provided
the continuations are related for every pair of values. -/
theorem bind_read {x y : Computation α} {f g : α → Computation β}
    (hx : ∀ s a t, x.run.run s = (.ok a, t) → t = s) (hy : ∀ s a t, y.run.run s = (.ok a, t) → t = s)
    (hfg : ∀ a₁ a₂, Rel (f a₁) (g a₂)) : Rel (x >>= f) (y >>= g) := by
  intro s₁ s₂ b₁ b₂ t₁ t₂ hs h₁ h₂
  obtain ⟨a₁, u₁, e₁, k₁⟩ := bind_ok x f s₁ b₁ t₁ h₁
  obtain ⟨a₂, u₂, e₂, k₂⟩ := bind_ok y g s₂ b₂ t₂ h₂
  have q₁ := hx _ _ _ e₁
  have q₂ := hy _ _ _ e₂
  subst q₁ q₂
  exact hfg a₁ a₂ u₁ u₂ b₁ b₂ t₁ t₂ hs k₁ k₂

theorem ite_same {c : Prop} {_ : Decidable c} {x₁ y₁ x₂ y₂ : Computation α}
    (h₁ : c → Rel x₁ x₂) (h₂ : ¬c → Rel y₁ y₂) :
    Rel (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases a : c <;> simp only [a, ite_true, ite_false] <;> simp_all

theorem forIn_list {γ : Type} (xs : List γ) (init : β)
    {f g : γ → β → Computation (ForInStep β)} (h : ∀ a b, Rel (f a b) (g a b)) :
    Rel (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine bind (h a init) fun step => ?_
    cases step with
    | done b => exact pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β)
    {f g : Nat → β → Computation (ForInStep β)} (h : ∀ a b, Rel (f a b) (g a b)) :
    Rel (forIn r init f) (forIn r init g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ init h

theorem forIn_array {γ : Type} (xs : Array γ) (init : β)
    {f g : γ → β → Computation (ForInStep β)} (h : ∀ a b, Rel (f a b) (g a b)) :
    Rel (forIn xs init f) (forIn xs init g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list _ init h

end Rel

/-- Walk two computations that differ only in their allowances. Extra
alternatives (the related primitives of a module) are tried first. -/
syntax "rel_walk" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| rel_walk $[[ $ts,* ]]?) => do
    let ts := (ts.map (·.getElems)).getD #[]
    `(tactic| repeat' (first
      $[| with_reducible refine $ts]*
      | with_reducible exact Rel.throw_left _ _
      | with_reducible exact Rel.throw_right _ _
      | with_reducible exact Rel.throw_bind_left _ _ _
      | with_reducible exact Rel.throw_bind_right _ _ _
      | with_reducible exact Rel.pure _
      | (with_reducible refine Rel.ite_same ?_ ?_) <;> intro _
      | (with_reducible refine Rel.ite ?_ ?_ ?_ ?_) <;> intro _ _
      | with_reducible refine Rel.get_bind fun _ _ _ => ?_
      | with_reducible refine Rel.bind ?_ fun _ => ?_
      | with_reducible refine Rel.forIn_range _ _ fun _ _ => ?_
      | with_reducible refine Rel.forIn_list _ _ fun _ _ => ?_
      | with_reducible refine Rel.forIn_array _ _ fun _ _ => ?_
      | (with_reducible dsimp only)
      | split))

namespace Rel

theorem spend (L₁ L₂ : Limits) (amount : Nat) :
    Rel (Computation.spend L₁ amount) (Computation.spend L₂ amount) := by
  unfold Computation.spend
  rel_walk [Rel.set (Agree.stats ‹_› _ _)]

theorem allocate (L₁ L₂ : Limits) (amount : Nat) :
    Rel (Computation.allocate L₁ amount) (Computation.allocate L₂ amount) := by
  unfold Computation.allocate
  rel_walk [Rel.set (Agree.stats ‹_› _ _)]

theorem inverse (field : PrimeField) (L₁ L₂ : Limits) (a : UInt64) :
    Rel (Computation.inverse field L₁ a) (Computation.inverse field L₂ a) := by
  unfold Computation.inverse
  rel_walk [Rel.spend _ _ _]

end Rel

end HexGroebnerTheory.Refines.Independence
