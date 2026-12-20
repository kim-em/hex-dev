/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Std
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace Hex.List

/-- `merge` with fuel `fuel`, structural on the fuel; `merge` supplies enough. Its
equations are `simp` lemmas, so `simp [merge]` evaluates `merge` on explicit lists. -/
@[simp] def mergeFuel (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeFuel le fuel xs (y :: ys) else y :: mergeFuel le fuel (x :: xs) ys

/-- Stable merge, reducible by the kernel and by the elaborator's `decide`: the recursion
is structural on fuel equal to the total length. -/
def merge (le : α → α → Bool) (xs ys : List α) : List α :=
  mergeFuel le (xs.length + ys.length) xs ys

private theorem mergeFuel_eq (le : α → α → Bool) :
    ∀ (fuel : Nat) (xs ys : List α), xs.length + ys.length ≤ fuel →
      mergeFuel le fuel xs ys = xs.merge ys le
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy; simp [mergeFuel]
  | _ + 1, [], ys, _ => by simp [mergeFuel]
  | _ + 1, x :: xs, [], _ => by simp [mergeFuel]
  | fuel + 1, x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    rw [mergeFuel, _root_.List.cons_merge_cons]
    split
    · rw [mergeFuel_eq le fuel xs (y :: ys) (by simp only [List.length_cons]; omega)]
    · rw [mergeFuel_eq le fuel (x :: xs) ys (by simp only [List.length_cons]; omega)]

theorem merge_eq (le : α → α → Bool) (xs ys : List α) : merge le xs ys = xs.merge ys le :=
  mergeFuel_eq le _ xs ys (Nat.le_refl _)

/-- `merge` for compiled code, without computing the lengths (`merge_eq_mergeImpl`). -/
def mergeImpl (le : α → α → Bool) (xs ys : List α) : List α := xs.merge ys le

@[csimp] theorem merge_eq_mergeImpl : @merge = @mergeImpl := by
  funext α le xs ys
  exact merge_eq le xs ys

/-- Stable merge sort with structural recursion and exposed implementation helpers.
The fuel is the input length, which bounds the depth of its halving recursion. -/
def sort (xs : List α) (le : α → α → Bool) : List α := go le xs.length xs
where
  go (le : α → α → Bool) : Nat → List α → List α
    | 0, xs => xs
    | _ + 1, [] => []
    | _ + 1, [x] => [x]
    | fuel + 1, x :: y :: xs =>
      let all := x :: y :: xs
      let half := (all.length + 1) / 2
      merge le (go le fuel (all.take half)) (go le fuel (all.drop half))

private theorem go_eq (le : α → α → Bool) (fuel : Nat) (xs : List α)
    (h : xs.length ≤ fuel) : sort.go le fuel xs = xs.mergeSort le := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    simp [this, sort.go]
  | succ fuel ih =>
    cases xs with
    | nil => simp [sort.go]
    | cons x xs =>
      cases xs with
      | nil => simp [sort.go]
      | cons y xs =>
        rw [sort.go, _root_.List.mergeSort]
        simp only [_root_.List.MergeSort.Internal.splitInTwo_fst,
          _root_.List.MergeSort.Internal.splitInTwo_snd]
        rw [ih _ (by simp only [List.length_take, List.length_cons] at *; omega),
          ih _ (by simp only [List.length_drop, List.length_cons] at *; omega), merge_eq]

/-- The exposed sort agrees with core's stable merge sort for every comparator. -/
@[simp] theorem sort_eq (le : α → α → Bool) (xs : List α) : sort xs le = xs.mergeSort le :=
  go_eq le xs.length xs (Nat.le_refl _)

/-- Compiled code keeps core's efficient merge-sort implementation. -/
@[csimp] theorem sort_eq_mergeSort : @sort = @List.mergeSort := by
  funext α xs le
  exact sort_eq le xs

end Hex.List
