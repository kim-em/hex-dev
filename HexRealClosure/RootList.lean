/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots
public import HexRealClosure.RootMerge

public section

/-!
# Sorted, deduplicated lists of tower roots

`Root.insert` inserts a tower root into an ascending list using `Root.compare`, keeping one
representative of equal roots, and `Root.sort` orders and deduplicates a list of root handles by
natural merge sort.
-/

namespace Hex.RealClosure.Tower.Root
variable {registry : BaseContext.Registry} {parent : Context registry}

/-- Order and deduplicate root handles before constructing arithmetic contexts,
using the existing compatible selected-root comparator. The first handle of
each group of roots equal by value is retained. Concatenated sorted root lists
cost `N - 1` run-detection comparisons plus at most `N ⌈log₂ k⌉` merge
comparisons for `k` lists. -/
@[expose] def sort (roots : List (Root parent)) : List (Root parent) :=
  match Merge.sort (ε := Empty) (fun a b => .ok (a.compare b)) (fun a _ => .ok a) roots with
  | .ok out => out
  | .error e => nomatch e

/-- The total form is the actual merge result. -/
theorem sort_eq (roots : List (Root parent)) :
    Merge.sort (ε := Empty) (fun a b => .ok (a.compare b)) (fun a _ => .ok a) roots =
      .ok (sort roots) := by
  unfold sort
  split
  · rename_i out h
    exact h
  · rename_i e _
    exact nomatch e

end Hex.RealClosure.Tower.Root
