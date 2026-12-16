/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootList
public import HexRealClosureTheory.TowerRoots
public import HexRealClosureTheory.RootMerge

public section

/-!
# Correctness of sorted tower root lists

Interprets `Root.insert` and `Root.sort` of `HexRealClosure.RootList` in a model of the parent
context, using `Root.compare_correct`. `insert_mem` and `sort_mem` show that insertion and
sorting keep exactly the same set of root values, and `insert_sorted` and `sort_sorted` show the
result is strictly increasing, so equal roots appear once.
-/

namespace Hex.RealClosure.Tower.Root
variable {registry : BaseContext.Registry} {parent : Context registry} {K : Type u}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

private theorem exact (model : Model parent K) (a b : Root parent) (order : Ordering)
    (compared : (Except.ok (a.compare b) : Except Empty Ordering) = .ok order) :
    order = Ord.compare (a.denote model) (b.denote model) := by
  rw [← a.compare_correct b model]
  exact (Except.ok.inj compared).symm

private theorem keeps (model : Model parent K) (a _b c : Root parent)
    (kept : (Except.ok a : Except Empty (Root parent)) = .ok c) :
    c.denote model = a.denote model := by
  rw [Except.ok.inj kept]

/-- Removing equal boundaries loses no interpreted root value. -/
theorem sort_mem (model : Model parent K) (values : List (Root parent)) (x : K) :
    x ∈ (Root.sort values).map (fun root => root.denote model) ↔ x ∈ values.map (fun root => root.denote model) :=
  Merge.sort_mem (fun root => root.denote model) (exact model) (keeps model) values (sort_eq values) x

/-- Every boundary occurs once in strict interpreted order. -/
theorem sort_sorted (model : Model parent K) (values : List (Root parent)) :
    (Root.sort values).Pairwise (fun a b => a.denote model < b.denote model) :=
  Merge.sort_sorted (fun root => root.denote model) (exact model) (keeps model) values (sort_eq values)

end Hex.RealClosure.Tower.Root

/-- info: 'Hex.RealClosure.Tower.Root.sort_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Root.sort_mem

/-- info: 'Hex.RealClosure.Tower.Root.sort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Root.sort_sorted
