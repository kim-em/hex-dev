/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateOrder
public import HexGroebnerTheory.Order
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Forall2

public section

namespace HexGroebnerTheory.Certificate
open Hex

private theorem degree_eq_sum {n : Nat} (m : Mono n) : Mono.degree m = m.toList.sum := by
  have mapped : (List.finRange n).map (fun i => m[i]) = m.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Vector.getElem_toList]
  rw [← mapped, List.sum_eq_foldl_nat, List.foldl_map]
  rfl

/-- Component list comparison is exactly the existing lawful monomial comparison. -/
theorem baseCompare_eq {n : Nat} (order : Hex.Groebner.BaseOrder) (a b : Mono n) :
    Hex.Groebner.Certificate.baseCompare order a.toList b.toList = order.cmp n a b := by
  cases order with
  | lex => simp [Hex.Groebner.Certificate.baseCompare, Hex.Groebner.BaseOrder.cmp,
      Mono.lex, Hex.MvPoly.Kernel.expCmp_eq_compare, List.compare_eq_compareLex]
  | grlex => simp [Hex.Groebner.Certificate.baseCompare, Hex.Groebner.BaseOrder.cmp,
      Mono.grlex, Mono.lex, compareLex, degree_eq_sum, Hex.MvPoly.Kernel.expCmp_eq_compare, List.compare_eq_compareLex]
  | grevlex =>
    simp [Hex.Groebner.Certificate.baseCompare, Hex.Groebner.BaseOrder.cmp,
      Mono.grevlex, Mono.revlex, compareLex, degree_eq_sum]

/-- Dropping the first `start` exponents gives the remaining-variable block. -/
theorem drop_toList {n : Nat} (start : Nat) (m : Mono n) :
    m.toList.drop start = (Mono.restrict start (n - start) m).toList := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hin : start + i < n := by simp at hi; omega
    simp [Vector.getElem_toList, Mono.getElem_restrict _ _ _ _ (by simp at hj; exact hj), hin]

/-- A clipped prefix of the remaining exponents is the clipped block. -/
theorem take_drop_toList {n : Nat} (start size : Nat) (m : Mono n) :
    (m.toList.drop start).take size =
      (Mono.restrict start (min size (n - start)) m).toList := by
  rw [drop_toList]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < min size (n - start) := by simpa using hj
    have hin : start + i < n := by omega
    simp [Vector.getElem_toList, Mono.getElem_restrict _ _ _ _ hi',
      Mono.getElem_restrict _ _ _ _ (show i < n - start by omega), hin]

/-- Blocks past the arity compare equal, leaving the lexicographic tie-break. -/
private theorem blockCmp_of_le {n start : Nat} (h : n ≤ start)
    (blocks : List (Hex.Groebner.BaseOrder × Nat)) (rest : Hex.Groebner.BaseOrder) (a b : Mono n) :
    Hex.Groebner.TermOrder.blockCmp n start blocks rest a b = Mono.lex a b := by
  have hblock (k : Nat) : Mono.restrict start k a = Mono.restrict start k b := by
    apply Vector.ext
    intro i hi
    rw [Mono.getElem_restrict _ _ _ _ hi, Mono.getElem_restrict _ _ _ _ hi]
    simp [show ¬ start + i < n by omega]
  induction blocks generalizing start with
  | nil =>
    simp only [Hex.Groebner.TermOrder.blockCmp, compareLex, Mono.onBlock, hblock,
      Std.ReflCmp.compare_self, Ordering.eq_then]
  | cons block blocks ih =>
    obtain ⟨order, size⟩ := block
    simp only [Hex.Groebner.TermOrder.blockCmp, compareLex, Mono.onBlock, hblock,
      Std.ReflCmp.compare_self, Ordering.eq_then]
    exact ih (by omega) (fun k => by
      apply Vector.ext
      intro i hi
      rw [Mono.getElem_restrict _ _ _ _ hi, Mono.getElem_restrict _ _ _ _ hi]
      simp [show ¬ start + min size (n - start) + i < n by omega])

private theorem blockCompare_eq {n : Nat} (start : Nat) (blocks : List (Hex.Groebner.BaseOrder × Nat))
    (rest : Hex.Groebner.BaseOrder) (a b : Mono n) :
    Hex.Groebner.Certificate.blockCompare a.toList b.toList blocks rest (n - start)
        (a.toList.drop start) (b.toList.drop start) =
      Hex.Groebner.TermOrder.blockCmp n start blocks rest a b := by
  have hlex : Hex.MvPoly.Kernel.expCmp a.toList b.toList = Mono.lex a b := by
    simp [Mono.lex, Hex.MvPoly.Kernel.expCmp_eq_compare, List.compare_eq_compareLex]
  induction blocks generalizing start with
  | nil =>
    simp only [Hex.Groebner.Certificate.blockCompare, Hex.Groebner.TermOrder.blockCmp,
      compareLex, Mono.onBlock, drop_toList, baseCompare_eq, hlex]
  | cons block blocks ih =>
    obtain ⟨order, size⟩ := block
    by_cases h : n ≤ start
    · simp only [Hex.Groebner.Certificate.blockCompare, show n - start = 0 by omega, ite_true, hlex]
      exact (blockCmp_of_le h _ rest a b).symm
    · have hk : min (min size (n - start)) (n - start) = min size (n - start) := by omega
      have hm : n - start - min size (n - start) = n - (start + min size (n - start)) := by omega
      have htake (m : Mono n) : (m.toList.drop start).take (min size (n - start)) =
          (Mono.restrict start (min size (n - start)) m).toList := by
        rw [take_drop_toList, hk]
      have hdrop (m : Mono n) : (m.toList.drop start).drop (min size (n - start)) =
          m.toList.drop (start + min size (n - start)) := by
        rw [List.drop_drop, Nat.add_comm]
      simp only [Hex.Groebner.Certificate.blockCompare, show ¬ n - start = 0 by omega, ite_false,
        Hex.Groebner.TermOrder.blockCmp, compareLex, Mono.onBlock, htake, hdrop, hm,
        baseCompare_eq, ih]

/-- List comparison is exactly the existing lawful monomial comparison. -/
theorem compare_eq {n : Nat} (order : Hex.Groebner.TermOrder)
    (a b : Mono n) :
    Hex.Groebner.Certificate.compare order a.toList b.toList = order.cmp n a b := by
  cases order with
  | lex => exact baseCompare_eq .lex a b
  | grlex => exact baseCompare_eq .grlex a b
  | grevlex => exact baseCompare_eq .grevlex a b
  | block blocks rest _ =>
    simpa only [Hex.Groebner.Certificate.compare, Hex.Groebner.TermOrder.cmp, List.drop_zero,
      Vector.length_toList, Nat.sub_zero] using blockCompare_eq 0 blocks rest a b

/-- Fixed-arity serialized exponents have the existing monomial comparison. -/
theorem compare_mono {n : Nat} (order : Hex.Groebner.TermOrder) {a b : List Nat}
    (ha : a.length = n) (hb : b.length = n) :
    Hex.Groebner.Certificate.compare order a b =
      order.cmp n (Hex.MvPoly.Kernel.mono n a) (Hex.MvPoly.Kernel.mono n b) := by
  simpa only [Hex.MvPoly.Kernel.toList_mono ha, Hex.MvPoly.Kernel.toList_mono hb] using
    compare_eq order (Hex.MvPoly.Kernel.mono n a) (Hex.MvPoly.Kernel.mono n b)

private theorem divides_forall₂ (a b : List Nat) :
    Hex.Groebner.Certificate.divides a b = true ↔ List.Forall₂ (· ≤ ·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [Hex.Groebner.Certificate.divides]
  | cons a as ih =>
    cases b <;> simp [Hex.Groebner.Certificate.divides, List.forall₂_cons, ih]

/-- Checked list divisibility is exactly pointwise exponent divisibility. -/
theorem divides_mono {n : Nat} {a b : List Nat} (ha : a.length = n) (hb : b.length = n) :
    Hex.Groebner.Certificate.divides a b = true ↔
      HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n a) ≤
        HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n b) := by
  rw [divides_forall₂, Finsupp.le_def]
  simp only [HexMvPolyTheory.monoEquiv_apply, Hex.MvPoly.Kernel.get_mono]
  constructor
  · intro h i
    have hia : i.val < a.length := by omega
    have hib : i.val < b.length := by omega
    simpa [List.getD_eq_getElem?_getD, hia, hib] using h.get hia hib
  · intro h
    apply List.forall₂_of_length_eq_of_get (ha.trans hb.symm)
    intro i hi hj
    have hin : i < n := by omega
    simpa [List.getD_eq_getElem?_getD, hi, hj] using h ⟨i, hin⟩

end HexGroebnerTheory.Certificate
