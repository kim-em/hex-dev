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

/-- A left multiplicative fold started at `a` is `a * prod xs`. -/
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

/-- The product of the empty list is `1`. -/
theorem prod_nil : prod ([] : List α) = 1 := rfl

/-- The ordered product unfolds as `prod (x :: xs) = x * prod xs`. -/
theorem prod_cons (x : α) (xs : List α) : prod (x :: xs) = x * prod xs := by
  unfold prod
  rw [List.foldl_cons, ← prod, foldl_mul_eq]
  grind

/-- The pairing unfolds as `dot (a :: as) (b :: bs) = a * b + dot as bs`. -/
theorem dot_cons (a b : α) (as bs : List α) :
    dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

/-- Pairing with the empty list gives `0`. -/
theorem dot_nil_right (as : List α) : dot as ([] : List α) = 0 := by
  cases as <;> rfl

/-- Scaling every entry of the second list by `c` scales the pairing by `c`. -/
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

/-- The prefix products started at `a` are `a` times the prefix products started at `1`. -/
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

/-- The right multiplicative fold from `1` agrees with the left-fold product `prod`. -/
theorem foldr_mul_eq (xs : List α) : xs.foldr (fun x s => x * s) 1 = prod xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, prod_cons]

/-- The suffix products used by `complementProducts`, including the full
product at the head. -/
def suffixes (xs : List α) : List α :=
  (xs.reverse.scanl (fun suffix x => x * suffix) 1).reverse

/-- The suffix products of `x :: xs` are `x * prod xs` followed by the suffix products
of `xs`. -/
theorem suffixes_cons (x : α) (xs : List α) :
    suffixes (x :: xs) = (x * prod xs) :: suffixes xs := by
  unfold suffixes
  rw [List.reverse_cons, List.scanl_append, List.reverse_append, List.scanl_singleton,
    List.tail_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.foldl_reverse, foldr_mul_eq]

/-- The head of the suffix product list is the full product. -/
theorem suffixes_eq (xs : List α) : suffixes xs = prod xs :: (suffixes xs).drop 1 := by
  cases xs with
  | nil => simp [suffixes, prod_nil]
  | cons x xs => rw [suffixes_cons, prod_cons, List.drop_one, List.tail_cons]

/-- The complementary products are computed by pairing the prefix products with the
suffix products shifted by one, so entry `j` omits exactly the `j`-th factor. -/
theorem complementProducts_eq (xs : List α) :
    complementProducts (· * ·) 1 xs =
      List.zipWith (· * ·) (xs.scanl (· * ·) 1) ((suffixes xs).drop 1) := rfl

/-- The empty list has no complementary products. -/
theorem complementProducts_nil :
    complementProducts (· * ·) (1 : α) [] = [] := by
  simp [complementProducts_eq, suffixes]

/-- Recursive description of complementary products: for `x :: xs` the first entry is
`prod xs` and the remaining entries are `x` times the complementary products of `xs`. -/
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

/-- There is one complementary product per factor. -/
theorem length_complementProducts (xs : List α) :
    (complementProducts (· * ·) 1 xs).length = xs.length := by
  induction xs with
  | nil => rw [complementProducts_nil]
  | cons x xs ih => rw [complementProducts_cons, List.length_cons, List.length_map, ih,
      List.length_cons]

/-- A multiplicative map sending `1` to `1` commutes with the ordered product. -/
theorem prod_map {β : Type} [Lean.Grind.CommRing β] (f : α → β)
    (hmul : ∀ a b, f (a * b) = f a * f b) (hone : f 1 = 1) (xs : List α) :
    f (prod xs) = prod (xs.map f) := by
  induction xs with
  | nil => exact hone
  | cons x xs ih => rw [prod_cons, List.map_cons, prod_cons, hmul, ih]

/-- A multiplicative map sending `1` to `1` commutes with forming complementary
products; for example, the cofactors of the lifted factors reduce to the cofactors of the
univariate images. -/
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

/-- A ring homomorphism commutes with the pairing `dot`. -/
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

/-- Telescoping identity for a difference of ordered products of equal length:
`prod ss - prod gs = Σ_j (s_j - g_j) · tele ss gs j`. Applied to corrected factors, it
gives the first-order expansion of the product used by Hensel lifting. -/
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

/-- If `ss` and `gs` both map to `Fs` under a multiplicative `f` with `f 1 = 1`, then
the mixed partial products `tele ss gs` map to the complementary products of `Fs`. -/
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

/-- For lists of equal length, `tele ss gs` has one entry per factor. -/
theorem length_tele : ∀ (ss gs : List α), ss.length = gs.length → (tele ss gs).length = ss.length
  | [], [], _ => rfl
  | s :: ss, g :: gs, h => by
      rw [tele, List.length_cons, List.length_map, length_tele ss gs (by simpa using h),
        List.length_cons]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

end CommRing

end Hex.MvHensel.Frame
