/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly
public import HexMvHensel.Hom
import Batteries.Linter.Misc

@[expose] public section

/-!
Coordinate operations for multivariate Hensel lifting.

The factorization algorithms work after translating every variable except a
chosen main variable to put the evaluation point at the origin.  This module
also exposes the recursive univariate image, leading coefficient, and the box
truncation used by the stage loop.  None of these operations depends on gcd or
factorization infrastructure.
-/

namespace Hex.MvHensel

open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp]

/-- One synthetic-division step: fold the next lower coefficient into the
running list of partial values, whose head is the previous partial value. -/
def shiftStep {R : Type} [Lean.Grind.Semiring R] (z coefficient : R) :
    List R → List R
  | [] => [coefficient]
  | next :: rest => (coefficient + z * next) :: next :: rest

/-- One descending synthetic-division pass over low-to-high coefficients.
The prefix below `k` is already final.  A right fold keeps the newly updated
higher coefficient at the head of its accumulator, so every remaining
coefficient is visited exactly once. -/
def shiftPass {R : Type} [Lean.Grind.Semiring R]
    (z : R) (coeffs : List R) (k : Nat) : List R :=
  coeffs.take k ++ (coeffs.drop k).foldr (shiftStep z) []

/-- Translate one dense univariate polynomial by repeated synthetic division,
without materialising powers of the binomial `X + z`. -/
def shiftDense {R : Type} [Lean.Grind.Semiring R] [DecidableEq R]
    (z : R) (p : DensePoly R) : DensePoly R :=
  let coeffs := (List.range p.size).foldl (shiftPass z) p.toArray.toList
  DensePoly.ofList coeffs

/-- Arity-indexed Taylor translation.  The recursive view shifts every
coefficient in the remaining variables, then applies the dense synthetic
division loop in variable zero. -/
structure ShiftOpsAt (n : Nat) where
  /-- Translate every variable of a polynomial by the given vector. -/
  run : (cmp : Mono n → Mono n → Ordering) → [IsMonomialOrder cmp] →
    (Fin n → Int) → MvPoly n Int cmp → MvPoly n Int cmp

/-- The Taylor translation at each arity, defined by recursion on the number of variables:
variable zero is translated by synthetic division after the coefficients have been
translated in the remaining variables. -/
def shiftOps : (n : Nat) → ShiftOpsAt n
  | 0 =>
      { run := fun _ _ _ p => p }
  | n + 1 =>
      let lower := shiftOps n
      { run := fun cmp _ a p =>
          let view := MvPoly.toUnivariate (0 : Fin (n + 1)) Mono.lex p
          let coeffs := view.toArray.toList.map fun coefficient =>
            lower.run Mono.lex (fun j => a j.succ) coefficient
          let translated :=
            if a 0 = 0 then DensePoly.ofList coeffs
            else shiftDense (C (a 0)) (DensePoly.ofList coeffs)
          MvPoly.ofUnivariate (cmp := cmp) (0 : Fin (n + 1)) Mono.lex translated }

/-- Translate every variable by the corresponding component of `a`. -/
def shiftAll [IsMonomialOrder cmp'] (a : Fin n → Int) (p : MvPoly n Int cmp') :
    MvPoly n Int cmp' :=
  (shiftOps n).run cmp' a p

/-- Replacement polynomial for one variable in the affine coordinate shift.
The main variable is fixed; every other variable receives the matching entry
of the point with the main coordinate removed. -/
def shiftVar (i : Fin (n + 1)) (a : Fin n → Int)
    (j : Fin (n + 1)) : MvPoly (n + 1) Int cmp :=
  if h : j = i then X j
  else X j + C (a (remainingIndex i j h))

/-- Substitute `x_(i.succAbove j) ↦ x_(i.succAbove j) + a j`, fixing the
main variable `x_i`. -/
def shift (i : Fin (n + 1)) (a : Fin n → Int)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  shiftAll (fun j => if h : j = i then 0 else a (remainingIndex i j h)) p

/-- Undo `shift i a`. -/
def unshift (i : Fin (n + 1)) (a : Fin n → Int)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  shift i (fun j => -a j) p

/-- The univariate image at `a`, obtained by sparse Horner evaluation of every
coefficient in the recursive view in the non-main variables. -/
def imageAt (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) : DensePoly Int :=
  let q := MvPoly.toUnivariate i cmp' p
  DensePoly.ofCoeffs (q.toArray.map fun c => MvPoly.evalHorner a c)

/-- Leading coefficient in the chosen main variable, as a polynomial in the
remaining variables. -/
def lcIn (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (p : MvPoly (n + 1) Int cmp) : MvPoly n Int cmp' :=
  (MvPoly.toUnivariate i cmp' p).leadingCoeff

/-- Delete every term whose exponent in a non-main variable exceeds the
corresponding component of `d`. -/
def truncate (i : Fin (n + 1)) (d : Fin n → Nat)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  p.restrictBy fun m =>
    decide (∀ j : Fin n, Mono.degreeOf (remainingVar i j) m ≤ d j)

/-- Compiled form of `truncate`.  The lift passes the box `d` as a closure
that reads degrees off the shifted target, so the bounds are tabulated once
per call instead of being re-evaluated at every term. -/
def truncateImpl (i : Fin (n + 1)) (d : Fin n → Nat)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  let bounds := _root_.Vector.ofFn d
  p.restrictBy fun m =>
    decide (∀ j : Fin n, Mono.degreeOf (remainingVar i j) m ≤ bounds[j])

/-- Compile `truncate` to `truncateImpl`, which tabulates the degree box once per call. -/
@[csimp] theorem truncate_eq_truncateImpl :
    @truncate = @truncateImpl := by
  funext n cmp _ i d p
  simp [truncate, truncateImpl]

/-! # Synthetic division computes the Taylor shift -/

section Dense

variable {S : Type} [Lean.Grind.CommRing S] [DecidableEq S]

/-- A synthetic-division sweep at `z` splits off the value at `z` and leaves the
quotient by `X - z`, read in the translated variable `X + z`. -/
theorem foldr_shiftStep (z s : S) (T : List S) :
    ∃ b, (s :: T).foldr (shiftStep z) [] = b :: T.foldr (shiftStep z) [] ∧
      horner ((s :: T).map DensePoly.C) (dX + DensePoly.C z) =
        DensePoly.C b + dX *
          horner ((T.foldr (shiftStep z) []).map DensePoly.C)
            (dX + DensePoly.C z) := by
  induction T generalizing s with
  | nil =>
      refine ⟨s, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, List.foldr_nil, horner]
      grind
  | cons t T ih =>
      obtain ⟨b, hb, he⟩ := ih t
      refine ⟨s + z * b, ?_, ?_⟩
      · rw [List.foldr_cons, hb]
        rfl
      · rw [List.map_cons, horner, he, hb, List.map_cons,
          horner, C_add, C_mul]
        generalize horner ((T.foldr (shiftStep z) []).map DensePoly.C)
          (dX + DensePoly.C z) = H
        generalize (dX : DensePoly S) = D
        grind

/-- A synthetic-division sweep preserves the number of coefficients. -/
theorem length_foldr_shiftStep (z : S) (T : List S) :
    (T.foldr (shiftStep z) []).length = T.length := by
  induction T with
  | nil => rfl
  | cons s T ih =>
      obtain ⟨b, hb, -⟩ := foldr_shiftStep z s T
      rw [hb, List.length_cons, ih, List.length_cons]

/-- A synthetic-division pass preserves the number of coefficients. -/
theorem length_shiftPass (z : S) (L : List S) (k : Nat) :
    (shiftPass z L k).length = L.length := by
  unfold shiftPass
  rw [List.length_append, length_foldr_shiftStep, List.length_take,
    List.length_drop]
  omega

/-- One pass moves one finished coefficient out of the translated suffix. -/
theorem shiftPass_inv (z : S) (L : List S) (k : Nat) :
    horner (((shiftPass z L k).take (k + 1)).map DensePoly.C) dX +
        dX ^ (k + 1) * horner (((shiftPass z L k).drop (k + 1)).map DensePoly.C)
          (dX + DensePoly.C z) =
      horner ((L.take k).map DensePoly.C) dX +
        dX ^ k * horner ((L.drop k).map DensePoly.C) (dX + DensePoly.C z) := by
  cases h : L.drop k with
  | nil =>
      have hle : L.length ≤ k := List.drop_eq_nil_iff.mp h
      have hpass : shiftPass z L k = L := by
        unfold shiftPass
        rw [h, List.foldr_nil, List.append_nil, List.take_of_length_le hle]
      rw [hpass, List.take_of_length_le (by omega),
        List.drop_of_length_le (by omega), List.take_of_length_le hle]
      simp only [List.map_nil, horner]
      grind
  | cons s T =>
      have hlt : k < L.length := by
        have := congrArg List.length h
        rw [List.length_drop, List.length_cons] at this
        omega
      obtain ⟨b, hb, he⟩ := foldr_shiftStep z s T
      have hA : (L.take k).length = k := by
        rw [List.length_take]
        omega
      have hpass : shiftPass z L k =
          L.take k ++ b :: T.foldr (shiftStep z) [] := by
        unfold shiftPass
        rw [h, hb]
      rw [hpass, List.take_append, List.drop_append, hA,
        List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
        show k + 1 - k = 1 by omega, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.nil_append, List.map_append,
        horner_append, List.length_map, hA, he]
      simp only [List.map_cons, List.map_nil, horner]
      generalize horner ((T.foldr (shiftStep z) []).map DensePoly.C)
        (dX + DensePoly.C z) = H
      generalize horner ((L.take k).map DensePoly.C) dX = E
      generalize (dX : DensePoly S) = D
      grind

/-- The executable synthetic-division loop computes the Taylor shift. -/
theorem shiftDense_eq (z : S) (p : DensePoly S) :
    shiftDense z p = taylor z p := by
  have hfold : ∀ (j : Nat) (L : List S),
      ((List.range j).foldl (shiftPass z) L).length = L.length ∧
      horner ((((List.range j).foldl (shiftPass z) L).take j).map
          DensePoly.C) dX +
        dX ^ j * horner ((((List.range j).foldl (shiftPass z) L).drop j).map
          DensePoly.C) (dX + DensePoly.C z) =
        horner (L.map DensePoly.C) (dX + DensePoly.C z) := by
    intro j L
    induction j with
    | zero =>
        refine ⟨rfl, ?_⟩
        simp only [List.range_zero, List.foldl_nil, List.take_zero,
          List.drop_zero, List.map_nil, horner]
        grind
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        refine ⟨by rw [length_shiftPass, ih.1], ?_⟩
        rw [shiftPass_inv, ih.2]
  obtain ⟨hlen, hval⟩ := hfold p.size p.toList
  rw [DensePoly.length_toList] at hlen
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
    List.map_nil, horner] at hval
  rw [taylor_eq_horner, ← hval, ← ofList_eq_horner,
    (by grind : ∀ x y : DensePoly S, x + y * 0 = x)]
  rfl

end Dense

/-- Coefficients of an image are evaluations of recursive coefficients. -/
theorem imageAt_coeff (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) (k : Nat) :
    (imageAt i cmp' a p).coeff k =
      MvPoly.evalHorner a ((MvPoly.toUnivariate i cmp' p).coeff k) := by
  unfold imageAt
  rw [DensePoly.coeff_ofCoeffs]
  have hzero : MvPoly.evalHorner a (0 : MvPoly n Int cmp') = 0 := by
    rw [MvPoly.evalHorner_eq, MvPoly.eval_eq]
    rfl
  have hmap : ∀ (A : Array (MvPoly n Int cmp')),
      (A.map fun c => MvPoly.evalHorner a c).getD k 0 =
        MvPoly.evalHorner a (A.getD k 0) := by
    intro A
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_map]
    cases h : A[k]? <;> simp [hzero]
  calc
    _ = MvPoly.evalHorner a
        ((MvPoly.toUnivariate i cmp' p).toArray.getD k 0) := hmap _
    _ = _ := congrArg (MvPoly.evalHorner a)
      (DensePoly.toArray_getD (MvPoly.toUnivariate i cmp' p) k)

/-! # Evaluating the image in one pass

`imageAt` builds the recursive view, one polynomial in the remaining
variables per power of the main variable, and then evaluates each. The
compiled form `imageAtFast` adds each term's value at the point directly into
an integer coefficient array, in the same term order. -/

/-- The value at `a` of the monomial `u` with the main variable removed,
read without building the shorter exponent vector. -/
def remainingProd (i : Fin (n + 1)) (a : Fin n → Int) (u : Mono (n + 1)) : Int :=
  (List.finRange n).foldl
    (fun acc j => acc * Mono.powBySq (a j) (Mono.degreeOf (remainingVar i j) u)) 1

/-- `remainingProd` is the value at `a` of the monomial with the main variable
removed. -/
theorem remainingProd_eq (i : Fin (n + 1)) (a : Fin n → Int) (u : Mono (n + 1)) :
    remainingProd i a u = Mono.prod a (removeVar i u) := by
  unfold remainingProd Mono.prod
  congr 1
  funext acc j
  congr 2
  change u[remainingVar i j] = (removeVar i u)[j]
  unfold removeVar remainingVar
  simp only [Fin.getElem_fin, Hex.Vector.getElem_ofFn' _ j.val j.isLt]
  split <;> rfl

/-- Add one term's value at `a` into its main-variable coefficient. -/
def imageStep (i : Fin (n + 1)) (a : Fin n → Int) (coeffs : Array Int)
    (term : Mono (n + 1) × Int) : Array Int :=
  let e := Mono.degreeOf i term.1
  coeffs.set! e (coeffs.getD e 0 + term.2 * remainingProd i a term.1)

/-- `imageAt`, evaluated term by term. -/
@[nolint unusedArguments]
def imageAtFast (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) : DensePoly Int :=
  let size := p.foldTerms (fun bound m _ => max bound (Mono.degreeOf i m + 1)) 0
  DensePoly.ofCoeffs (p.foldTerms (fun coeffs m c => imageStep i a coeffs (m, c))
    (Array.replicate size 0))

/-- `foldTerms` folds over the terms in `termsList` order. -/
theorem foldTerms_eq {α R : Type} {k : Nat} {order : Mono k → Mono k → Ordering}
    [Zero R] [Std.TransCmp order] [Std.LawfulEqCmp order]
    (f : α → Mono k → R → α) (init : α) (p : MvPoly k R order) :
    p.foldTerms f init = p.termsList.foldl (fun acc t => f acc t.1 t.2) init := by
  unfold MvPoly.foldTerms MvPoly.termsList
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]

/-- After `set! e v`, `getD` reads `v` at an in-bounds `e` and the old entry
everywhere else. -/
theorem getD_set! {α : Type} (A : Array α) (e k : Nat) (v d : α) :
    (A.set! e v).getD k d = if e = k ∧ e < A.size then v else A.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!,
    Array.getElem?_setIfInBounds]
  by_cases h : e = k
  · subst h
    by_cases hs : e < A.size
    · simp [hs]
    · simp [hs]
  · simp [h]

/-- Folding `imageStep` over terms adds each term's value at `a` into its
main-variable coefficient. -/
theorem imageStep_fold [IsMonomialOrder cmp'] (i : Fin (n + 1)) (a : Fin n → Int) :
    ∀ (terms : List (Mono (n + 1) × Int)) (A : Array (MvPoly n Int cmp'))
      (B : Array Int), A.size = B.size →
      (∀ k, B.getD k 0 = MvPoly.eval a (A.getD k 0)) →
      (∀ k, (terms.foldl (imageStep i a) B).getD k 0 =
        MvPoly.eval a ((terms.foldl
          (fun coeffs term => toUnivariateStep (cmp' := cmp') i coeffs term) A).getD k 0))
  | [], _, _, _, h => h
  | term :: terms, A, B, hsize, h => by
      simp only [List.foldl_cons]
      apply imageStep_fold i a terms
      · simp [imageStep, toUnivariateStep, hsize]
      · intro k
        unfold imageStep toUnivariateStep
        dsimp only
        rw [getD_set!, getD_set!, ← hsize]
        split
        · rename_i hk
          obtain ⟨rfl, _⟩ := hk
          rw [h, MvPoly.eval, MvPoly.eval, MvPoly.eval₂_addMonomial id a rfl (fun _ _ => rfl),
            remainingProd_eq]
          rfl
        · exact h k

/-- `imageAtFast` computes `imageAt`. -/
@[csimp] theorem imageAt_eq_fast : @imageAt = @imageAtFast := by
  funext n cmp _ i cmp' _ a p
  apply DensePoly.ext_coeff
  intro k
  rw [imageAt_coeff, MvPoly.evalHorner_eq]
  unfold imageAtFast MvPoly.toUnivariate MvPoly.toUnivariateCoeffs
  rw [DensePoly.coeff_ofCoeffs, DensePoly.coeff_ofCoeffs, foldTerms_eq, foldTerms_eq,
    show List.foldl (fun acc t => max acc (Mono.degreeOf i t.fst + 1)) 0 p.termsList =
      toUnivariateSize i p.termsList from rfl]
  refine (imageStep_fold i a _ _ _ (by simp) ?_ k).symm
  intro j
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
    Array.getElem?_replicate]
  split
  · simp only [Option.getD_some, MvPoly.eval_eq]
    rfl
  · simp only [Option.getD_none, MvPoly.eval_eq]
    rfl

/-! # Translation is a ring homomorphism -/

section Translate

/-- With main variable `0`, the `k`-th remaining variable is `k.succ`. -/
theorem remainingVar_zero {m : Nat} (k : Fin m) :
    remainingVar (0 : Fin (m + 1)) k = k.succ := by
  apply Fin.ext
  unfold remainingVar
  simp

/-- Taylor translation sends `0` to `0`. -/
@[simp] theorem shiftAll_zero : ∀ {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int),
    shiftAll a (0 : MvPoly m Int ord) = 0
  | 0, _, _, _ => rfl
  | m + 1, ord, _, a => by
      show ofUnivariate (cmp := ord) 0 Mono.lex
        (if a 0 = 0 then DensePoly.ofList
          ((toUnivariate 0 Mono.lex (0 : MvPoly (m + 1) Int ord)).toArray.toList.map
            (shiftAll (cmp' := Mono.lex) fun k => a k.succ))
        else shiftDense (C (a 0)) (DensePoly.ofList
          ((toUnivariate 0 Mono.lex (0 : MvPoly (m + 1) Int ord)).toArray.toList.map
            (shiftAll (cmp' := Mono.lex) fun k => a k.succ)))) = 0
      rw [toUnivariate_zero]
      have hnil : (0 : DensePoly (MvPoly m Int Mono.lex)).toArray.toList = [] := rfl
      rw [hnil, List.map_nil, DensePoly.ofList_nil]
      split
      · exact ofU_zero 0
      · rw [shiftDense_eq, taylor_zero]
        exact ofU_zero 0

/-- The recursive view of the translation in variable zero. -/
theorem shiftAll_succ {m : Nat} {ord : Mono (m + 1) → Mono (m + 1) → Ordering}
    [IsMonomialOrder ord] (a : Fin (m + 1) → Int) (p : MvPoly (m + 1) Int ord) :
    shiftAll a p = ofUnivariate (cmp := ord) 0 Mono.lex
      (taylor (C (a 0)) (denseMapCoeffs
        (shiftAll (cmp' := Mono.lex) fun k => a k.succ)
        (toUnivariate 0 Mono.lex p))) := by
  show ofUnivariate (cmp := ord) 0 Mono.lex
    (if a 0 = 0 then DensePoly.ofList
      ((toUnivariate 0 Mono.lex p).toArray.toList.map
        (shiftAll (cmp' := Mono.lex) fun k => a k.succ))
    else shiftDense (C (a 0)) (DensePoly.ofList
      ((toUnivariate 0 Mono.lex p).toArray.toList.map
        (shiftAll (cmp' := Mono.lex) fun k => a k.succ)))) = _
  rw [ofList_map _ (shiftAll_zero _)]
  split
  · rename_i ha
    rw [ha, MvPoly.C_zero, taylor_origin]
  · rw [shiftDense_eq]

/-- Taylor translation is additive. -/
theorem shiftAll_add : ∀ {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) (p q : MvPoly m Int ord),
    shiftAll a (p + q) = shiftAll a p + shiftAll a q
  | 0, _, _, _, _, _ => rfl
  | m + 1, _, _, a, p, q => by
      rw [shiftAll_succ, shiftAll_succ, shiftAll_succ, toUnivariate_add,
        denseMapCoeffs_add _ (shiftAll_zero _) (shiftAll_add _), taylor_add,
        ofU_add]

/-- Taylor translation is multiplicative, so with `shiftAll_add` it is a ring
homomorphism. -/
theorem shiftAll_mul : ∀ {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) (p q : MvPoly m Int ord),
    shiftAll a (p * q) = shiftAll a p * shiftAll a q
  | 0, _, _, _, _, _ => rfl
  | m + 1, _, _, a, p, q => by
      rw [shiftAll_succ, shiftAll_succ, shiftAll_succ, toUnivariate_mul,
        denseMapCoeffs_mul _ (shiftAll_zero _) (shiftAll_add _)
          (shiftAll_mul _),
        taylor_mul, ofU_mul]

/-- Taylor translation fixes constants. -/
@[simp] theorem shiftAll_C : ∀ {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) (c : Int),
    shiftAll a (C c : MvPoly m Int ord) = C c
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, a, c => by
      rw [shiftAll_succ, toU_C, denseMap_C _ (shiftAll_zero _), shiftAll_C,
        taylor_C, ofU_C]

/-- Taylor translation fixes `1`. -/
theorem shiftAll_one {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) :
    shiftAll a (1 : MvPoly m Int ord) = 1 :=
  shiftAll_C a 1

/-- Taylor translation by `a` sends the variable `X j` to `X j + C (a j)`. -/
theorem shiftAll_X : ∀ {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) (j : Fin m),
    shiftAll a (X j : MvPoly m Int ord) = X j + C (a j)
  | 0, _, _, _, j => j.elim0
  | m + 1, _, _, a, j => by
      rw [shiftAll_succ]
      by_cases hj : j = 0
      · subst hj
        rw [toU_X_self, denseMap_dX _ (shiftAll_zero _) (shiftAll_one _),
          taylor_dX, ofU_add, ofU_dX, ofU_C]
      · have hsucc : (remainingIndex 0 j hj).succ = j := by
          have h := remainingVar_remainingIndex 0 j hj
          rwa [remainingVar_zero] at h
        rw [toU_X_ne 0 j hj, denseMap_C _ (shiftAll_zero _), shiftAll_X,
          taylor_C, Hex.MvHensel.C_add, ofU_add, ofU_C_X, ofU_C, hsucc]

/-- Translations compose by adding their vectors. -/
theorem shiftAll_shiftAll {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (b c : Fin m → Int) (p : MvPoly m Int ord) :
    shiftAll c (shiftAll b p) = shiftAll (fun j => b j + c j) p := by
  refine hom_ext (fun p => shiftAll c (shiftAll b p))
    (shiftAll (fun j => b j + c j)) ?_ (shiftAll_add _) ?_ (shiftAll_mul _)
    ?_ ?_ p
  · intro p q
    rw [shiftAll_add, shiftAll_add]
  · intro p q
    rw [shiftAll_mul, shiftAll_mul]
  · intro x
    rw [shiftAll_C, shiftAll_C, shiftAll_C]
  · intro j
    rw [shiftAll_X, shiftAll_add, shiftAll_X, shiftAll_C, shiftAll_X, MvC_add]
    grind

/-- Translating by a vector and then by its negative is the identity. -/
theorem shiftAll_cancel {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (b c : Fin m → Int) (h : ∀ j, b j + c j = 0)
    (p : MvPoly m Int ord) :
    shiftAll c (shiftAll b p) = p := by
  rw [shiftAll_shiftAll]
  refine hom_ext (shiftAll (fun j => b j + c j)) (fun p => p)
    (shiftAll_add _) (fun _ _ => rfl) (shiftAll_mul _) (fun _ _ => rfl)
    (shiftAll_C _) ?_ p
  intro j
  rw [shiftAll_X, h j, MvPoly.C_zero]
  grind

/-- The recursive view in any main variable of a translation. -/
theorem toU_shiftAll {m : Nat} {ord : Mono (m + 1) → Mono (m + 1) → Ordering}
    [IsMonomialOrder ord] (i : Fin (m + 1))
    (cmp' : Mono m → Mono m → Ordering) [IsMonomialOrder cmp']
    (b : Fin (m + 1) → Int) (p : MvPoly (m + 1) Int ord) :
    toUnivariate i cmp' (shiftAll b p) =
      taylor (C (b i)) (denseMapCoeffs
        (shiftAll (cmp' := cmp') fun k => b (remainingVar i k))
        (toUnivariate i cmp' p)) := by
  refine hom_ext (fun p => toUnivariate i cmp' (shiftAll b p))
    (fun p => taylor (C (b i)) (denseMapCoeffs
      (shiftAll (cmp' := cmp') fun k => b (remainingVar i k))
      (toUnivariate i cmp' p))) ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro p q
    rw [shiftAll_add, toUnivariate_add]
  · intro p q
    rw [toUnivariate_add, denseMapCoeffs_add _ (shiftAll_zero _)
      (shiftAll_add _), taylor_add]
  · intro p q
    rw [shiftAll_mul, toUnivariate_mul]
  · intro p q
    rw [toUnivariate_mul, denseMapCoeffs_mul _ (shiftAll_zero _)
      (shiftAll_add _) (shiftAll_mul _), taylor_mul]
  · intro x
    rw [shiftAll_C, toU_C, denseMap_C _ (shiftAll_zero _), shiftAll_C,
      taylor_C]
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [shiftAll_X, toUnivariate_add, toU_X_self, toU_C,
        denseMap_dX _ (shiftAll_zero _) (shiftAll_one _), taylor_dX]
    · rw [shiftAll_X, toUnivariate_add, toU_X_ne i j hj, toU_C,
        denseMap_C _ (shiftAll_zero _), shiftAll_X, taylor_C,
        Hex.MvHensel.C_add, remainingVar_remainingIndex]

/-- Evaluating a translation at the origin evaluates at the translation
vector. -/
theorem eval_shiftAll {m : Nat} {ord : Mono m → Mono m → Ordering}
    [IsMonomialOrder ord] (a : Fin m → Int) (p : MvPoly m Int ord) :
    MvPoly.eval (fun _ => 0) (shiftAll a p) = MvPoly.eval a p := by
  refine hom_ext (fun p => MvPoly.eval (fun _ => 0) (shiftAll a p))
    (MvPoly.eval a) ?_ (Hex.MvHensel.eval_add a) ?_ (Hex.MvHensel.eval_mul a)
    ?_ ?_ p
  · intro p q
    rw [shiftAll_add, Hex.MvHensel.eval_add]
  · intro p q
    rw [shiftAll_mul, Hex.MvHensel.eval_mul]
  · intro x
    rw [shiftAll_C, eval_C, eval_C]
  · intro j
    rw [shiftAll_X, Hex.MvHensel.eval_add, eval_X, eval_C, eval_X]
    omega

/-- Taylor translation does not increase the degree in any variable. -/
theorem degreeOf_shiftAll_le {m : Nat}
    {ord : Mono (m + 1) → Mono (m + 1) → Ordering} [IsMonomialOrder ord]
    (j : Fin (m + 1)) (b : Fin (m + 1) → Int) (p : MvPoly (m + 1) Int ord) :
    MvPoly.degreeOf j (shiftAll b p) ≤ MvPoly.degreeOf j p := by
  rw [degreeOf_eq_natDegree j (Mono.lex : Mono m → Mono m → Ordering)
      (shiftAll b p),
    degreeOf_eq_natDegree j (Mono.lex : Mono m → Mono m → Ordering) p,
    toU_shiftAll, DensePoly.natDegree_eq_size_sub_one,
    DensePoly.natDegree_eq_size_sub_one]
  have h1 := size_taylor_le (C (b j)) (denseMapCoeffs
    (shiftAll (cmp' := (Mono.lex : Mono m → Mono m → Ordering))
      fun k => b (remainingVar j k))
    (toUnivariate j Mono.lex p))
  have h2 := size_denseMap_le
    (shiftAll (cmp' := (Mono.lex : Mono m → Mono m → Ordering))
      fun k => b (remainingVar j k))
    (toUnivariate j Mono.lex p)
  omega

end Translate

/-- The translation vector used by `shift i a` has component `0` at the main variable. -/
theorem shiftVec_self (i : Fin (n + 1)) (a : Fin n → Int) :
    (if h : i = i then (0 : Int) else a (remainingIndex i i h)) = 0 := by
  simp

/-- Restricted to the non-main variables, the translation vector used by `shift i a` is `a`. -/
theorem shiftVec_remaining (i : Fin (n + 1)) (a : Fin n → Int) :
    (fun k => if h : remainingVar i k = i then (0 : Int)
      else a (remainingIndex i (remainingVar i k) h)) = a := by
  funext k
  simp [remainingVar_ne]

/-! The coordinate laws used by the lift. -/

/-- `unshift i a` is a left inverse of `shift i a`. -/
@[simp] theorem shift_unshift (i : Fin (n + 1)) (a : Fin n → Int)
    (p : MvPoly (n + 1) Int cmp) :
    unshift i a (shift i a p) = p := by
  unfold unshift shift
  refine shiftAll_cancel _ _ (fun j => ?_) p
  by_cases h : j = i <;> simp [h] <;> omega

/-- `unshift i a` is a right inverse of `shift i a`. -/
@[simp] theorem unshift_shift (i : Fin (n + 1)) (a : Fin n → Int)
    (p : MvPoly (n + 1) Int cmp) :
    shift i a (unshift i a p) = p := by
  simpa [unshift] using shift_unshift i (fun j => -a j) p

/-- Shifting the non-main variables is additive. -/
theorem shift_add (i : Fin (n + 1)) (a : Fin n → Int)
    (p q : MvPoly (n + 1) Int cmp) :
    shift i a (p + q) = shift i a p + shift i a q :=
  shiftAll_add _ p q

/-- Shifting the non-main variables is multiplicative, so factorizations of the target
transport to factorizations of the shifted target. -/
theorem shift_mul (i : Fin (n + 1)) (a : Fin n → Int)
    (p q : MvPoly (n + 1) Int cmp) :
    shift i a (p * q) = shift i a p * shift i a q :=
  shiftAll_mul _ p q

/-- Shifting the non-main variables preserves the degree in every variable, so degree
bounds for the lift can be read off before or after the shift. -/
theorem degreeOf_shift (i j : Fin (n + 1)) (a : Fin n → Int)
    (p : MvPoly (n + 1) Int cmp) :
    MvPoly.degreeOf j (shift i a p) = MvPoly.degreeOf j p := by
  unfold shift
  apply Nat.le_antisymm (degreeOf_shiftAll_le j _ p)
  have h := degreeOf_shiftAll_le j
    (fun k => -(fun j : Fin (n + 1) => if h : j = i then (0 : Int)
      else a (remainingIndex i j h)) k)
    (shiftAll (fun j : Fin (n + 1) => if h : j = i then (0 : Int)
      else a (remainingIndex i j h)) p)
  rwa [shiftAll_cancel _ _ (fun j => Int.add_right_neg _)] at h

/-- The leading coefficient in the main variable of `shift i a p` is the Taylor translation
by `a` of the leading coefficient of `p`. -/
theorem lcIn_shift (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) :
    lcIn i cmp' (shift i a p) = shiftAll a (lcIn i cmp' p) := by
  unfold lcIn shift
  rw [toU_shiftAll, shiftVec_self, MvPoly.C_zero, taylor_origin,
    shiftVec_remaining]
  refine leadingCoeff_denseMap _ (shiftAll_zero _) (fun x hx => ?_) _
  rw [← shiftAll_cancel a (fun k => -a k) (fun j => Int.add_right_neg _) x,
    hx, shiftAll_zero]

/-- Specializing the shifted polynomial at the origin gives the same univariate image as
specializing the original polynomial at `a`. -/
theorem imageAt_shift (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (p : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (shift i a p) = imageAt i cmp' a p := by
  apply DensePoly.ext_coeff
  intro k
  rw [imageAt_coeff, imageAt_coeff]
  unfold shift
  rw [toU_shiftAll, shiftVec_self, MvPoly.C_zero, taylor_origin,
    shiftVec_remaining, coeff_denseMapCoeffs _ (shiftAll_zero _),
    MvPoly.evalHorner_eq, MvPoly.evalHorner_eq, eval_shiftAll]

/-- Truncation has the expected coefficient projection. -/
theorem coeff_truncate (i : Fin (n + 1)) (d : Fin n → Nat)
    (m : Mono (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    MvPoly.coeff m (truncate i d p) =
      if ∀ j : Fin n, Mono.degreeOf (remainingVar i j) m ≤ d j then
        MvPoly.coeff m p
      else 0 := by
  unfold truncate
  rw [MvPoly.coeff_restrictBy]
  simp only [decide_eq_true_eq]

end Hex.MvHensel
