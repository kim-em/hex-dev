/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Independence.Computation
public import HexGroebnerTheory.Refines.Independence.Eliminate
public import HexGroebner.Symbolic
import all HexGroebner.Symbolic
import all HexGroebner.ColumnMap
import all HexGroebner.Polynomial

@[expose] public section

namespace HexGroebnerTheory.Refines.Independence

open Hex.Groebner

namespace Rel

private theorem zeros (size : Nat) (native : Bool) :
    Rel (ColumnMap.zeros size native) (ColumnMap.zeros size native) := by
  unfold ColumnMap.zeros
  rel_walk

theorem columnMap (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows) (columns : Array Nat) :
    Rel (ColumnMap.build L₁ columns) (ColumnMap.build L₂ columns) := by
  unfold ColumnMap.build ColumnMap.index ColumnMap.buildHash
  rw [h]
  rel_walk [Rel.spend _ _ _, Rel.allocate _ _ _, zeros _ _]

theorem scale (context : Context) (L₁ L₂ : Limits) (p : Polynomial) (factor : UInt64) :
    Rel (p.scale context L₁ factor) (p.scale context L₂ factor) := by
  unfold Polynomial.scale
  rel_walk [Rel.spend _ _ _, Rel.allocate _ _ _]

private theorem row (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (positions : ColumnMap) (p : Polynomial) :
    Rel (SymbolicMatrix.row context L₁ positions p) (SymbolicMatrix.row context L₂ positions p) := by
  unfold SymbolicMatrix.row
  rw [h]
  rel_walk [Rel.spend _ _ _, Rel.allocate _ _ _]

private theorem translate (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (matrix : SymbolicMatrix) (independent : Bool) :
    Rel (SymbolicMatrix.translate context L₁ matrix independent)
      (SymbolicMatrix.translate context L₂ matrix independent) := by
  unfold SymbolicMatrix.translate
  rel_walk [Rel.spend _ _ _, Rel.allocate _ _ _, row _ _ _ h _ _, columnMap _ _ h _]

private theorem decode (context : Context) (L₁ L₂ : Limits) (columns : Array Nat)
    (row : SparseRow) (multiplier : UInt64) (sugar : Nat) (monic : Bool) :
    Rel (SymbolicMatrix.decode context L₁ columns row multiplier sugar monic)
      (SymbolicMatrix.decode context L₂ columns row multiplier sugar monic) := by
  unfold SymbolicMatrix.decode
  rel_walk [Rel.spend _ _ _, Rel.allocate _ _ _, Rel.inverse _ _ _ _, scale _ _ _ _ _]

private theorem matrixLimits_read (limits : Limits) (columns : Nat) (reducers : Array SparseRow)
    (entries inputBytes : Nat) (s : Workspace) (a : MatrixLimits) (t : Workspace)
    (h : (SymbolicMatrix.matrixLimits limits columns reducers entries inputBytes).run.run s =
      (.ok a, t)) : t = s := by
  change (Except.ok _, s) = (Except.ok a, t) at h
  cases h; rfl

private theorem matrixLimits_bind {β : Type} (L₁ L₂ : Limits) (columns : Nat)
    (reducers : Array SparseRow) (entries inputBytes : Nat) {f g : MatrixLimits → Computation β}
    (h : ∀ m₁ m₂, Rel (f m₁) (g m₂)) :
    Rel (SymbolicMatrix.matrixLimits L₁ columns reducers entries inputBytes >>= f)
      (SymbolicMatrix.matrixLimits L₂ columns reducers entries inputBytes >>= g) :=
  bind_read (matrixLimits_read _ _ _ _ _) (matrixLimits_read _ _ _ _ _) h

private theorem outcome {α : Type} {r₁ r₂ : Except MatrixError α}
    (h : ∀ a b, r₁ = .ok a → r₂ = .ok b → a = b) :
    Rel (SymbolicMatrix.matrixOutcome r₁) (SymbolicMatrix.matrixOutcome r₂) := by
  intro s₁ s₂ a₁ a₂ t₁ t₂ hs h₁ h₂
  cases r₁ with
  | error e =>
    exfalso
    cases e with
    | exhausted r => cases r <;> cases h₁
    | _ => cases h₁
  | ok a =>
    cases r₂ with
    | error e =>
      exfalso
      cases e with
      | exhausted r => cases r <;> cases h₂
      | _ => cases h₂
    | ok b =>
      cases h₁; cases h₂
      exact ⟨h _ _ rfl rfl, hs⟩

private theorem map_same {α β : Type} {r₁ r₂ : Except MatrixError α} (F : α → β)
    (h : ∀ a b, r₁ = .ok a → r₂ = .ok b → a = b) :
    ∀ a b, r₁.map F = .ok a → r₂.map F = .ok b → a = b := by
  intro a b h₁ h₂
  cases r₁ <;> cases r₂ <;> simp_all [Except.map]

private theorem interreduce (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (columns : Nat) (rows : Array (SparseRow × UInt64 × Nat)) :
    Rel (SymbolicMatrix.interreduce context L₁ columns rows)
      (SymbolicMatrix.interreduce context L₂ columns rows) := by
  unfold SymbolicMatrix.interreduce
  simp only [h]
  rel_walk [Rel.spend _ _ _, Rel.set (Agree.stats ‹_› _ _),
    matrixLimits_bind _ _ _ _ _ _ fun _ _ => ?_,
    outcome fun _ _ h₁ h₂ => eliminateWith_same _ _ _ _ _ _ _ _ h₁ h₂]

private theorem solve (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (matrix : SymbolicMatrix) (monic independent : Bool) :
    Rel (SymbolicMatrix.solve context L₁ matrix monic independent)
      (SymbolicMatrix.solve context L₂ matrix monic independent) := by
  unfold SymbolicMatrix.solve
  simp only [h]
  cases independent
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals rel_walk [Rel.set (Agree.stats ‹_› _ _), translate _ _ _ h _ _,
          matrixLimits_bind _ _ _ _ _ _ fun _ _ => ?_,
          outcome (map_same _ fun _ _ h₁ h₂ => eliminateWith_same _ _ _ _ _ _ _ _ h₁ h₂),
          outcome (map_same _ fun _ _ h₁ h₂ => reduceRowsWith_same _ _ _ _ _ _ _ _ h₁ h₂),
          interreduce _ _ _ h _ _, decode _ _ _ _ _ _ _ _,
          ite_iff (by simp only [SymbolicMatrix.unitPivot, Agree.degree ‹_›]) (fun _ => ?_) (fun _ => ?_)]

end Rel

private theorem solve_cache (context : Context) (limits : Limits) (columns : Array Nat)
    (reducers : Array SymbolicReducer) (targets : Array BasisElement) (cache : ReducerCache)
    (choices : Std.HashMap Nat Nat) (monic independent : Bool) :
    SymbolicMatrix.solve context limits ⟨columns, reducers, targets, cache, choices⟩ monic independent =
      SymbolicMatrix.solve context limits ⟨columns, reducers, targets, .empty, {}⟩ monic independent := rfl

private theorem solve_same (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (m₁ m₂ : SymbolicMatrix) (hc : m₁.columns = m₂.columns) (hr : m₁.reducers = m₂.reducers)
    (ht : m₁.targets = m₂.targets) (monic independent : Bool) :
    Rel (SymbolicMatrix.solve context L₁ m₁ monic independent)
      (SymbolicMatrix.solve context L₂ m₂ monic independent) := by
  obtain ⟨c, r, t, k₁, h₁⟩ := m₁
  obtain ⟨c', r', t', k₂, h₂⟩ := m₂
  simp only at hc hr ht
  subst hc hr ht
  rw [solve_cache, solve_cache _ L₂]
  exact Rel.solve context L₁ L₂ h _ monic independent

/-- Joint symbolic elimination does not depend on the numeric allowances: two
successful runs on matrices with the same columns, reducers and targets (their
reducer caches and choices are not read), with the same native-row route and from
workspaces with the same values, return the same rows and leave workspaces with
the same values. -/
theorem eliminate_same (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (m₁ m₂ : SymbolicMatrix) (hc : m₁.columns = m₂.columns) (hr : m₁.reducers = m₂.reducers)
    (ht : m₁.targets = m₂.targets) (monic : Bool) :
    Rel (m₁.eliminate context L₁ monic) (m₂.eliminate context L₂ monic) :=
  solve_same context L₁ L₂ h m₁ m₂ hc hr ht monic false

/-- Independent symbolic reduction does not depend on the numeric allowances:
two successful runs on matrices with the same columns, reducers and targets,
with the same native-row route and from workspaces with the same values, return
the same remainders and leave workspaces with the same values. -/
theorem reduce_same (context : Context) (L₁ L₂ : Limits) (h : L₁.nativeRows = L₂.nativeRows)
    (m₁ m₂ : SymbolicMatrix) (hc : m₁.columns = m₂.columns) (hr : m₁.reducers = m₂.reducers)
    (ht : m₁.targets = m₂.targets) :
    Rel (m₁.reduce context L₁) (m₂.reduce context L₂) :=
  solve_same context L₁ L₂ h m₁ m₂ hc hr ht false true

/-- info: 'HexGroebnerTheory.Refines.Independence.eliminate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eliminate_same

/-- info: 'HexGroebnerTheory.Refines.Independence.reduce_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduce_same

end HexGroebnerTheory.Refines.Independence
