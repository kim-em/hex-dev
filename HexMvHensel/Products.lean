/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Frame

@[expose] public section

/-!
Ordered products and complementary products over a commutative ring.

The stage loop multiplies factor tuples with left folds and forms the
complementary products with one prefix and one suffix scan.  This module gives
the recursive description of both, their behaviour under multiplicative maps,
and the first-order expansion of a product of corrected factors.
-/

namespace Hex.MvHensel.Frame

open Hex

section CommRing

variable {α : Type} [Lean.Grind.CommRing α]

/-- The ordered product of a list. -/
def prod (xs : List α) : α := xs.foldl (· * ·) 1

/-- `Σ_j a_j b_j`. -/
def dot (as bs : List α) : α := (List.zipWith (· * ·) as bs).foldr (· + ·) 0

theorem foldl_mul_eq (xs : List α) (a : α) :
    xs.foldl (· * ·) a = a * prod xs := by
  unfold prod
  induction xs generalizing a with
  | nil =>
      simp only [List.foldl_nil]
      grind
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (a * x), ih (1 * x)]
      grind

theorem prod_nil : prod ([] : List α) = 1 := rfl

theorem prod_cons (x : α) (xs : List α) : prod (x :: xs) = x * prod xs := by
  unfold prod
  rw [List.foldl_cons, ← prod, foldl_mul_eq]
  grind

theorem dot_cons (a b : α) (as bs : List α) :
    dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

theorem dot_nil_right (as : List α) : dot as ([] : List α) = 0 := by
  cases as <;> rfl

theorem dot_map_left_mul (c : α) :
    ∀ (as bs : List α), dot as (bs.map (c * ·)) = c * dot as bs
  | [], _ => by
      show (0 : α) = c * 0
      grind
  | _ :: _, [] => by
      show (0 : α) = c * 0
      grind
  | a :: as, b :: bs => by
      simp only [List.map_cons, dot_cons]
      rw [dot_map_left_mul c as bs]
      grind

theorem scanl_mul_eq (xs : List α) (a : α) :
    xs.scanl (· * ·) a = (xs.scanl (· * ·) 1).map (a * ·) := by
  induction xs generalizing a with
  | nil =>
      simp only [List.scanl_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      grind
  | cons x xs ih =>
      rw [List.scanl_cons, List.scanl_cons, ih (a * x), ih (1 * x), List.map_cons,
        List.map_map]
      congr 1
      · grind
      · apply List.map_congr_left
        intro z _
        simp only [Function.comp_apply]
        grind

theorem foldr_mul_eq (xs : List α) : xs.foldr (fun x s => x * s) 1 = prod xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, prod_cons]

/-- The suffix products used by `complementProducts`, including the full
product at the head. -/
def suffixes (xs : List α) : List α :=
  (xs.reverse.scanl (fun suffix x => x * suffix) 1).reverse

theorem suffixes_cons (x : α) (xs : List α) :
    suffixes (x :: xs) = (x * prod xs) :: suffixes xs := by
  unfold suffixes
  rw [List.reverse_cons, List.scanl_append, List.reverse_append, List.scanl_singleton,
    List.tail_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.foldl_reverse, foldr_mul_eq]

theorem suffixes_eq (xs : List α) : suffixes xs = prod xs :: (suffixes xs).drop 1 := by
  cases xs with
  | nil => simp [suffixes, prod_nil]
  | cons x xs => rw [suffixes_cons, prod_cons, List.drop_one, List.tail_cons]

theorem complementProducts_eq (xs : List α) :
    complementProducts (· * ·) 1 xs =
      List.zipWith (· * ·) (xs.scanl (· * ·) 1) ((suffixes xs).drop 1) := rfl

theorem complementProducts_nil :
    complementProducts (· * ·) (1 : α) [] = [] := by
  simp [complementProducts_eq, suffixes]

theorem complementProducts_cons (x : α) (xs : List α) :
    complementProducts (· * ·) 1 (x :: xs) =
      prod xs :: (complementProducts (· * ·) 1 xs).map (x * ·) := by
  rw [complementProducts_eq, complementProducts_eq, suffixes_cons, List.drop_one,
    List.tail_cons, List.scanl_cons, suffixes_eq xs, List.zipWith_cons_cons,
    scanl_mul_eq xs (1 * x), List.zipWith_map_left, List.map_zipWith]
  congr 1
  · grind
  · congr 1
    funext a b
    grind

theorem length_complementProducts (xs : List α) :
    (complementProducts (· * ·) 1 xs).length = xs.length := by
  induction xs with
  | nil => rw [complementProducts_nil]
  | cons x xs ih => rw [complementProducts_cons, List.length_cons, List.length_map, ih,
      List.length_cons]

theorem prod_map {β : Type} [Lean.Grind.CommRing β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) (hone : f 1 = 1) (xs : List α) :
    f (prod xs) = prod (xs.map f) := by
  induction xs with
  | nil => exact hone
  | cons x xs ih => rw [prod_cons, List.map_cons, prod_cons, hmul, ih]

theorem complementProducts_map {β : Type} [Lean.Grind.CommRing β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) (hone : f 1 = 1) (xs : List α) :
    (complementProducts (· * ·) 1 xs).map f =
      complementProducts (· * ·) 1 (xs.map f) := by
  induction xs with
  | nil => rw [List.map_nil, complementProducts_nil, List.map_nil, complementProducts_nil]
  | cons x xs ih =>
      rw [complementProducts_cons]
      simp only [List.map_cons]
      rw [complementProducts_cons, prod_map f hmul hone, ← ih, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply]
      exact hmul x z

theorem dot_map {β : Type} [Lean.Grind.CommRing β] (f : α → β)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : f 0 = 0) :
    ∀ (as bs : List α), f (dot as bs) = dot (as.map f) (bs.map f)
  | [], _ => hzero
  | _ :: _, [] => by
      rw [dot_nil_right, List.map_nil, dot_nil_right]
      exact hzero
  | a :: as, b :: bs => by
      rw [dot_cons, List.map_cons, List.map_cons, dot_cons, hadd, hmul, dot_map f hadd hmul hzero]

/-- Mixed partial products for the telescoping difference of two ordered
products: entry `j` is `s_0 ⋯ s_(j-1) · g_(j+1) ⋯ g_(k-1)`. -/
def tele : List α → List α → List α
  | s :: ss, _ :: gs => prod gs :: (tele ss gs).map (s * ·)
  | _, _ => []

theorem prod_sub_prod :
    ∀ (ss gs : List α), ss.length = gs.length →
      prod ss - prod gs = dot (List.zipWith (· - ·) ss gs) (tele ss gs)
  | [], [], _ => by
      show prod ([] : List α) - prod [] = 0
      rw [prod_nil]
      grind
  | s :: ss, g :: gs, h => by
      rw [prod_cons, prod_cons, List.zipWith_cons_cons, tele, dot_cons, dot_map_left_mul,
        ← prod_sub_prod ss gs (by simpa using h)]
      grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem tele_map {β : Type} [Lean.Grind.CommRing β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) (hone : f 1 = 1) :
    ∀ (ss gs : List α) (Fs : List β), ss.map f = Fs → gs.map f = Fs →
      (tele ss gs).map f = complementProducts (· * ·) 1 Fs
  | [], [], [], _, _ => by
      show ([] : List β) = _
      rw [complementProducts_nil]
  | s :: ss, g :: gs, F :: Fs, hs, hg => by
      simp only [List.map_cons, List.cons.injEq] at hs hg
      rw [tele, List.map_cons, complementProducts_cons, prod_map f hmul hone, hg.2, List.map_map,
        ← tele_map f hmul hone ss gs Fs hs.2 hg.2, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply]
      rw [hmul, hs.1]
  | [], _, _ :: _, hs, _ => by simp at hs
  | _ :: _, _, [], hs, _ => by simp at hs
  | _, [], _ :: _, _, hg => by simp at hg
  | _, _ :: _, [], _, hg => by simp at hg

theorem length_tele : ∀ (ss gs : List α), ss.length = gs.length → (tele ss gs).length = ss.length
  | [], [], _ => rfl
  | s :: ss, g :: gs, h => by
      rw [tele, List.length_cons, List.length_map, length_tele ss gs (by simpa using h),
        List.length_cons]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

end CommRing

end Hex.MvHensel.Frame
