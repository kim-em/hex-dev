/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public section

/-!
# Natural merge sort with a fallible comparator

Root lists are ordered by splitting the input into maximal ascending runs and
merging the runs pairwise in a balanced tree. Run detection makes `N - 1`
comparisons on an input of length `N ≥ 1` (fewer if a diagnostic stops it);
each compares the next element with the current run's retained last element,
which after an accepted tie is the kept representative. Every merge comparison
consumes at least one element and the balanced tree over `k ≥ 1` runs has at
most `⌈log₂ k⌉` levels, so merging costs at most `N ⌈log₂ k⌉` comparisons and
the worst case is `O(N log N)`. Callers that already hold strictly ascending
lists can pass them to `mergeRuns` directly and skip run detection.

The comparator may fail. Failures are returned unchanged. Equal elements are
passed to `same`, which either returns the retained representative or reports
a diagnostic.
-/

namespace Hex.RealClosure.Merge

variable {α : Type u} {ε : Type v}

/-- Merge two ascending runs. -/
@[expose] def merge (cmp : α → α → Except ε Ordering) (same : α → α → Except ε α) :
    List α → List α → Except ε (List α)
  | [], right => .ok right
  | a :: left, [] => .ok (a :: left)
  | a :: left, b :: right =>
    match cmp a b with
    | .error e => .error e
    | .ok .lt =>
      match merge cmp same left (b :: right) with
      | .error e => .error e
      | .ok out => .ok (a :: out)
    | .ok .gt =>
      match merge cmp same (a :: left) right with
      | .error e => .error e
      | .ok out => .ok (b :: out)
    | .ok .eq =>
      match same a b with
      | .error e => .error e
      | .ok kept =>
        match merge cmp same left right with
        | .error e => .error e
        | .ok out => .ok (kept :: out)
termination_by left right => left.length + right.length

/-- Extend the current ascending run, whose earlier elements are stored in
reverse before `last`, and start a new run at each descent. -/
@[expose] def ascend (cmp : α → α → Except ε Ordering) (same : α → α → Except ε α)
    (run : List α) (last : α) : List α → Except ε (List (List α))
  | [] => .ok [(last :: run).reverse]
  | next :: rest =>
    match cmp last next with
    | .error e => .error e
    | .ok .lt => ascend cmp same (last :: run) next rest
    | .ok .eq =>
      match same last next with
      | .error e => .error e
      | .ok kept => ascend cmp same run kept rest
    | .ok .gt =>
      match ascend cmp same [] next rest with
      | .error e => .error e
      | .ok runs => .ok ((last :: run).reverse :: runs)

/-- The maximal ascending runs of the input, in input order. -/
@[expose] def runs (cmp : α → α → Except ε Ordering) (same : α → α → Except ε α) :
    List α → Except ε (List (List α))
  | [] => .ok []
  | first :: rest => ascend cmp same [] first rest

/-- Merge a list of runs by halves, so each element takes part in at most
`⌈log₂ k⌉` merges for `k ≥ 1` runs. Each run must be strictly ascending under
`cmp`; a single run is returned as supplied, without comparisons. -/
@[expose] def mergeRuns (cmp : α → α → Except ε Ordering) (same : α → α → Except ε α) :
    List (List α) → Except ε (List α)
  | [] => .ok []
  | [run] => .ok run
  | first :: second :: rest =>
    match mergeRuns cmp same ((first :: second :: rest).take ((rest.length + 2) / 2)) with
    | .error e => .error e
    | .ok low =>
      match mergeRuns cmp same ((first :: second :: rest).drop ((rest.length + 2) / 2)) with
      | .error e => .error e
      | .ok high => merge cmp same low high
termination_by all => all.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]
  all_goals omega

/-- Sort by natural merging: detect ascending runs, then merge them. -/
@[expose] def sort (cmp : α → α → Except ε Ordering) (same : α → α → Except ε α)
    (values : List α) : Except ε (List α) :=
  match runs cmp same values with
  | .error e => .error e
  | .ok found => mergeRuns cmp same found

/-! ## Preservation when equality is a diagnostic -/

section Strict

variable {cmp : α → α → Except ε Ordering} {same : α → α → Except ε α}

/-- When `same` never succeeds, a successful `merge` returns a permutation of the concatenated
inputs. -/
theorem merge_perm (strict : ∀ a b c, same a b ≠ .ok c) :
    ∀ (left right : List α) {out : List α}, merge cmp same left right = .ok out →
      out.Perm (left ++ right)
  | [], right, out, merged => by
    rw [merge] at merged
    cases merged
    exact List.Perm.refl _
  | a :: left, [], out, merged => by
    rw [merge] at merged
    cases merged
    simp
  | a :: left, b :: right, out, merged => by
    rw [merge] at merged
    cases hc : cmp a b with
    | error e => simp only [hc] at merged; cases merged
    | ok order =>
      cases order with
      | lt =>
        simp only [hc] at merged
        cases hr : merge cmp same left (b :: right) with
        | error e => simp only [hr] at merged; cases merged
        | ok tail =>
          simp only [hr, Except.ok.injEq] at merged
          subst merged
          exact (merge_perm strict left (b :: right) hr).cons a
      | gt =>
        simp only [hc] at merged
        cases hr : merge cmp same (a :: left) right with
        | error e => simp only [hr] at merged; cases merged
        | ok tail =>
          simp only [hr, Except.ok.injEq] at merged
          subst merged
          refine ((merge_perm strict (a :: left) right hr).cons b).trans ?_
          exact List.perm_middle.symm
      | eq =>
        simp only [hc] at merged
        cases hs : same a b with
        | error e => simp only [hs] at merged; cases merged
        | ok kept => exact absurd hs (strict a b kept)
termination_by left right => left.length + right.length

/-- If `same` always returns an error and `ascend` succeeds, its runs flatten to a permutation of
`run.reverse ++ (last :: rest)`. -/
theorem ascend_perm (strict : ∀ a b c, same a b ≠ .ok c) (run : List α) (last : α)
    (rest : List α) {out : List (List α)}
    (split : ascend cmp same run last rest = .ok out) :
    out.flatten.Perm (run.reverse ++ last :: rest) := by
  induction rest generalizing run last out with
  | nil =>
    simp only [ascend, Except.ok.injEq] at split
    subst out
    simp
  | cons next rest ih =>
    cases compared : cmp last next with
    | error e => simp [ascend, compared] at split
    | ok order =>
      cases order with
      | lt =>
        have step : ascend cmp same (last :: run) next rest = .ok out := by
          simpa [ascend, compared] using split
        simpa using ih (last :: run) next step
      | eq =>
        cases hs : same last next with
        | error e => simp [ascend, compared, hs] at split
        | ok kept => exact absurd hs (strict last next kept)
      | gt =>
        cases tail : ascend cmp same [] next rest with
        | error e => simp [ascend, compared, tail] at split
        | ok found =>
          have same' : out = (last :: run).reverse :: found := by
            simpa [ascend, compared, tail] using split.symm
          subst same'
          simpa using (ih [] next tail).append_left (run.reverse ++ [last])

/-- When `same` never succeeds, the runs returned by a successful `runs` flatten to a permutation
of the input. -/
theorem runs_perm (strict : ∀ a b c, same a b ≠ .ok c) (values : List α)
    {out : List (List α)} (split : runs cmp same values = .ok out) :
    out.flatten.Perm values := by
  cases values with
  | nil =>
    simp only [runs, Except.ok.injEq] at split
    simp [← split]
  | cons first rest => simpa using ascend_perm strict [] first rest split

/-- When `same` never succeeds, a successful `mergeRuns` returns a permutation of the flattened
runs. -/
theorem mergeRuns_perm (strict : ∀ a b c, same a b ≠ .ok c) (found : List (List α))
    {out : List α} (merged : mergeRuns cmp same found = .ok out) :
    out.Perm found.flatten := by
  induction found using mergeRuns.induct cmp same generalizing out with
  | case1 =>
    simp only [mergeRuns, Except.ok.injEq] at merged
    simp [← merged]
  | case2 run =>
    simp only [mergeRuns, Except.ok.injEq] at merged
    simp [← merged]
  | case3 first second rest e h ih =>
    rw [mergeRuns, h] at merged
    cases merged
  | case4 first second rest low h e h' ih1 ih2 =>
    rw [mergeRuns, h] at merged
    dsimp only at merged
    rw [h'] at merged
    cases merged
  | case5 first second rest low h high h' ih1 ih2 =>
    have whole : merge cmp same low high = .ok out := by
      rw [mergeRuns, h] at merged
      dsimp only at merged
      rwa [h'] at merged
    refine (merge_perm strict low high whole).trans ?_
    refine ((ih1 h).append (ih2 h')).trans ?_
    rw [← List.flatten_append, List.take_append_drop]

/-- Sorting without accepted duplicates is a permutation of its input. -/
theorem sort_perm (strict : ∀ a b c, same a b ≠ .ok c) (values : List α)
    {out : List α} (sorted : sort cmp same values = .ok out) : out.Perm values := by
  cases found : runs cmp same values with
  | error e => simp [sort, found] at sorted
  | ok found' =>
    have merged : mergeRuns cmp same found' = .ok out := by simpa [sort, found] using sorted
    exact (mergeRuns_perm strict found' merged).trans (runs_perm strict values found)

end Strict

end Hex.RealClosure.Merge
