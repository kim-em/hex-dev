/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.Normalization
public import HexReflectTheory.Carrier
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof interfaces for coordinate projection and positive denominator clearing. -/

namespace Hex.RealFormula

open scoped HexMvPolyTheory

/-- One step of `projectMono`, at a source coordinate `i` with exponent `k`. -/
def projectStep (σ : Fin m → Option (Fin n)) (acc : Option (Mono n)) (t : Fin m × Nat) :
    Option (Mono n) :=
  if t.2 = 0 then acc else
  match acc, σ t.1 with
  | some v, some j => some (v.set j (v[j] + t.2))
  | _, _ => none

/-- The image under `σ` of the monomial `e`, the exponents of coordinates with
a common image added, or `none` when `e` has a positive exponent at a
coordinate outside the scope, whose term `project` drops. Only the coordinates
with a positive exponent are looked up in `σ`. -/
def projectMono (σ : Fin m → Option (Fin n)) (e : Mono m) : Option (Mono n) :=
  projectMono.go σ (Vector.replicate n 0) ((List.finRange m).zip e.toList)
where
  /-- The fold of `projectStep` from `some v`, stopping at the first rejection. -/
  go (σ : Fin m → Option (Fin n)) (v : Mono n) : List (Fin m × Nat) → Option (Mono n)
    | [] => some v
    | t :: ts => if t.2 = 0 then go σ v ts else
      match σ t.1 with
      | some j => go σ (v.set j (v[j] + t.2)) ts
      | none => none

/-! # Collecting terms in the kernel

`MvPoly.ofTerms` is the insertion fold, and only its compiled form sorts. A
kernel reduction of it costs quadratic time in the number of terms, which
projection meets in its common case, an order-preserving renaming, whose terms
arrive increasing. `Collect.normalize` builds the same term list by structural
recursion: it splits the terms into maximal strictly monotone runs, summing
equal neighbours, and merges the runs pairwise for 64 rounds, then folds any
remaining runs in from the right. For `t` terms in at most `2 ^ 64` runs this
costs `O(t log t)` term comparisons and coefficient additions, and `O(t)` for
terms that arrive in increasing or decreasing order. -/

namespace Collect

open Hex.MvPoly.Terms (Sorted get? sumAt opt)

variable {n : Nat} (cmp : Mono n → Mono n → Ordering)

/-- The merge of `x :: xs` into `ys`, where `merge` is the merge of `xs`. -/
def mergeGo (x : Mono n × Int) (xs : List (Mono n × Int))
    (merge : List (Mono n × Int) → List (Mono n × Int)) :
    List (Mono n × Int) → List (Mono n × Int)
  | [] => x :: xs
  | y :: ys =>
    match cmp x.1 y.1 with
    | .lt => x :: merge (y :: ys)
    | .gt => y :: mergeGo x xs merge ys
    | .eq =>
      let c := x.2 + y.2
      if c = 0 then merge ys else (x.1, c) :: merge ys

/-- `Terms.merge` with addition, by structural recursion. -/
def merge : List (Mono n × Int) → List (Mono n × Int) → List (Mono n × Int)
  | [], ys => ys
  | x :: xs, ys => mergeGo cmp x xs (merge xs) ys

/-- Merge adjacent pairs. -/
def pairs : List (List (Mono n × Int)) → List (List (Mono n × Int))
  | a :: b :: rest => merge cmp a b :: pairs rest
  | l => l

/-- Merge from the right. -/
def mergeList : List (List (Mono n × Int)) → List (Mono n × Int)
  | [] => []
  | a :: l => merge cmp a (mergeList l)

/-- Merge pairwise, `fuel` rounds, then from the right. -/
def mergeAll : Nat → List (List (Mono n × Int)) → List (Mono n × Int)
  | _, [] => []
  | _, [a] => a
  | 0, l => mergeList cmp l
  | k + 1, l => mergeAll k (pairs cmp l)

/-- The terms with a nonzero coefficient. -/
def nonzero : List (Mono n × Int) → List (Mono n × Int)
  | [] => []
  | t :: ts => if t.2 = 0 then nonzero ts else t :: nonzero ts

/-- The reverse of the terms with a nonzero coefficient, onto `acc`. -/
def revNonzero : List (Mono n × Int) → List (Mono n × Int) → List (Mono n × Int)
  | [], acc => acc
  | t :: ts, acc => revNonzero ts (if t.2 = 0 then acc else t :: acc)

/-- A finished run, stored latest first, as an increasing list without zero
coefficients. -/
def emit (dir : Ordering) (l : List (Mono n × Int)) : List (Mono n × Int) :=
  match dir with
  | .gt => nonzero l
  | _ => revNonzero l []

/-- Continue the run `last :: rest`, stored latest first. Each step of the run
compares as `dir`: `.lt` increasing, `.gt` decreasing, and `.eq` for a run of
one term, which may continue in either direction. A term equal to `last` is
added to it. -/
def runs (dir : Ordering) (last : Mono n × Int) (rest : List (Mono n × Int)) :
    List (Mono n × Int) → List (List (Mono n × Int))
  | [] => [emit dir (last :: rest)]
  | t :: ts =>
    match cmp last.1 t.1, dir with
    | .eq, _ => runs dir (last.1, last.2 + t.2) rest ts
    | .lt, .gt => emit .gt (last :: rest) :: runs .eq t [] ts
    | .gt, .lt => emit .lt (last :: rest) :: runs .eq t [] ts
    | o, _ => runs o t (last :: rest) ts

/-- The sorted term list with the coefficients of equal monomials summed and
zero sums dropped: `Terms.ofList`, by structural recursion. Sixty-four rounds of
pairwise merging suffice for `2 ^ 64` runs; any more are merged from the right. -/
def normalize : List (Mono n × Int) → List (Mono n × Int)
  | [] => []
  | [t] => if t.2 = 0 then [] else [t]
  | t :: ts => mergeAll cmp 64 (runs cmp .eq t [] ts)

variable {cmp} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- `merge` is `Terms.merge` with coefficient addition, so the structural recursion
inherits the sortedness and coefficient lemmas of `Terms.merge`. -/
private theorem merge_eq (xs ys : List (Mono n × Int)) :
    merge cmp xs ys = MvPoly.Terms.merge cmp (· + ·) xs ys := by
  induction xs generalizing ys with
  | nil => simp only [merge, MvPoly.Terms.merge]
  | cons x xs ihx =>
    induction ys with
    | nil => simp only [merge, mergeGo, MvPoly.Terms.merge]
    | cons y ys ihy =>
      simp only [merge, mergeGo, ihx] at ihy ⊢
      rw [MvPoly.Terms.merge]
      split <;> rename_i h <;> simp only [h, ihy]

/-- A term list in normal form: sorted, with nonzero coefficients. -/
private def Normal (l : List (Mono n × Int)) : Prop :=
  Sorted cmp l ∧ ∀ t ∈ l, t.2 ≠ 0

/-- The coefficient a term list stores at `k`. -/
private def coef (k : Mono n) (l : List (Mono n × Int)) : Int :=
  (get? cmp k l).getD 0

omit [Std.TransCmp cmp] in
/-- On a term list in normal form the stored coefficient at `k` is `opt (coef k l)`:
a monomial is absent exactly when its coefficient is zero. -/
private theorem get?_eq_opt {l : List (Mono n × Int)} (h : Normal (cmp := cmp) l) (k : Mono n) :
    get? cmp k l = opt (coef (cmp := cmp) k l) := by
  unfold coef opt
  cases hk : get? cmp k l with
  | none => simp
  | some c =>
    have := h.2 _ ((MvPoly.Terms.get?_eq_some_iff h.1).mp hk)
    simp [this]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- The empty term list is in normal form. -/
private theorem normal_nil : Normal (cmp := cmp) [] := ⟨List.Pairwise.nil, by simp⟩

omit [Std.LawfulEqCmp cmp] in
/-- Merging two term lists in normal form gives a term list in normal form. -/
private theorem normal_merge {a b : List (Mono n × Int)} (ha : Normal (cmp := cmp) a)
    (hb : Normal (cmp := cmp) b) : Normal (cmp := cmp) (merge cmp a b) := by
  rw [merge_eq]
  exact ⟨MvPoly.Terms.sorted_merge ha.1 hb.1, MvPoly.Terms.nonzero_merge ha.2 hb.2⟩

/-- On term lists in normal form, merging adds the coefficients at every monomial. -/
private theorem coef_merge {a b : List (Mono n × Int)} (ha : Normal (cmp := cmp) a)
    (hb : Normal (cmp := cmp) b) (k : Mono n) :
    coef (cmp := cmp) k (merge cmp a b) = coef (cmp := cmp) k a + coef (cmp := cmp) k b := by
  unfold coef
  rw [merge_eq, MvPoly.Terms.get?_merge ha.1 hb.1]
  cases get? cmp k a <;> cases get? cmp k b <;> simp only [MvPoly.Terms.mergeOpt] <;>
    try split
  all_goals simp_all

/-- The total coefficient at `k` of a list of term lists. -/
private def total (k : Mono n) (L : List (List (Mono n × Int))) : Int :=
  (L.map (coef (cmp := cmp) k)).sum

/-- Merging adjacent pairs keeps every term list in normal form and preserves the
total coefficient at every monomial. -/
private theorem pairs_spec : ∀ (L : List (List (Mono n × Int))), (∀ l ∈ L, Normal (cmp := cmp) l) →
    (∀ l ∈ pairs cmp L, Normal (cmp := cmp) l) ∧
      ∀ k, total (cmp := cmp) k (pairs cmp L) = total (cmp := cmp) k L
  | [], _ => ⟨by simp [pairs], fun _ => rfl⟩
  | [a], h => ⟨by simpa [pairs] using h, fun _ => rfl⟩
  | a :: b :: rest, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    obtain ⟨ih₁, ih₂⟩ := pairs_spec rest (fun l hl => h l (by simp [hl]))
    refine ⟨?_, fun k => ?_⟩
    · intro l hl
      simp only [pairs, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact normal_merge ha hb
      · exact ih₁ l hl
    · have := ih₂ k
      simp only [total, pairs, List.map_cons, List.sum_cons] at this ⊢
      rw [coef_merge ha hb, this]
      omega

/-- Merging normal-form term lists from the right gives a term list in normal form
whose coefficient at every monomial is their total. -/
private theorem mergeList_spec : ∀ (L : List (List (Mono n × Int))), (∀ l ∈ L, Normal (cmp := cmp) l) →
    Normal (cmp := cmp) (mergeList cmp L) ∧
      ∀ k, coef (cmp := cmp) k (mergeList cmp L) = total (cmp := cmp) k L
  | [], _ => ⟨normal_nil, fun _ => by simp [mergeList, coef, total, get?]⟩
  | a :: l, h => by
    have ha := h a (by simp)
    obtain ⟨ih₁, ih₂⟩ := mergeList_spec l (fun l hl => h l (by simp [hl]))
    refine ⟨normal_merge ha ih₁, fun k => ?_⟩
    simp only [mergeList, total, List.map_cons, List.sum_cons]
    rw [coef_merge ha ih₁, ih₂]
    rfl

/-- Merging normal-form term lists by `mergeAll`, with any number of pairwise rounds,
gives a term list in normal form whose coefficient at every monomial is their total. -/
private theorem mergeAll_spec : ∀ (fuel : Nat) (L : List (List (Mono n × Int))),
    (∀ l ∈ L, Normal (cmp := cmp) l) →
    Normal (cmp := cmp) (mergeAll cmp fuel L) ∧
      ∀ k, coef (cmp := cmp) k (mergeAll cmp fuel L) = total (cmp := cmp) k L
  | _, [], _ => ⟨by simpa only [mergeAll] using normal_nil, fun _ => by
      simp [mergeAll, coef, total, get?]⟩
  | _, [a], h => ⟨by simpa [mergeAll] using h, fun _ => by simp [mergeAll, total]⟩
  | 0, a :: b :: l, h => by
    simpa only [mergeAll] using mergeList_spec (a :: b :: l) h
  | k + 1, a :: b :: l, h => by
    obtain ⟨hp₁, hp₂⟩ := pairs_spec (a :: b :: l) h
    obtain ⟨ih₁, ih₂⟩ := mergeAll_spec k _ hp₁
    exact ⟨by simpa only [mergeAll] using ih₁, fun j => by
      simp only [mergeAll]; rw [ih₂, hp₂]⟩

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- The empty term list sums to zero at every monomial. -/
private theorem sumAt_nil (k : Mono n) : sumAt k ([] : List (Mono n × Int)) = 0 := rfl

/-- A left fold adding the coefficients is its start value plus their sum. -/
private theorem foldl_add (a : Int) (l : List (Mono n × Int)) :
    l.foldl (fun a t => a + t.2) a = a + (l.map Prod.snd).sum := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- The sum at `k` of a cons: the head's coefficient if its monomial is `k`, plus the
sum at `k` of the tail. -/
private theorem sumAt_cons (k : Mono n) (t : Mono n × Int) (l : List (Mono n × Int)) :
    sumAt k (t :: l) = (if t.1 = k then t.2 else 0) + sumAt k l := by
  simp only [sumAt, List.filter_cons, foldl_add]
  split <;> simp_all [List.map_cons, List.sum_cons]

/-- The sum of the coefficients at a monomial does not depend on the order of the terms. -/
private theorem sumAt_perm (k : Mono n) {l₁ l₂ : List (Mono n × Int)} (h : l₁.Perm l₂) :
    sumAt k l₁ = sumAt k l₂ := by
  simp only [sumAt, foldl_add]
  rw [((h.filter _).map _).sum_eq]

/-- Dropping zero coefficients does not change the sum at any monomial. -/
private theorem sumAt_filter (k : Mono n) (l : List (Mono n × Int)) :
    sumAt k (l.filter (·.2 != 0)) = sumAt k l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.filter_cons]
    by_cases h : t.2 = 0
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ih, sumAt_cons]
      split <;> omega
    · simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true, sumAt_cons, ih]

/-- `revNonzero l acc` is the terms of `l` with a nonzero coefficient, reversed,
followed by `acc`. -/
private theorem revNonzero_eq (l acc : List (Mono n × Int)) :
    revNonzero l acc = (l.filter (·.2 != 0)).reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons t l ih =>
    rw [revNonzero, ih, List.filter_cons]
    by_cases h : t.2 = 0 <;> simp [h]

/-- The sum at `k` is zero when no term has the monomial `k`. -/
private theorem sumAt_eq_zero {k : Mono n} {l : List (Mono n × Int)} (h : ∀ u ∈ l, u.1 ≠ k) :
    sumAt k l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [sumAt_cons, ite_eq_right (h t (by simp)), ih (fun u hu => h u (by simp [hu]))]
    rfl

omit [Std.TransCmp cmp] in
/-- On a sorted term list, the stored coefficient at `k` is the sum of the
coefficients at `k`. -/
private theorem coef_eq_sumAt {l : List (Mono n × Int)} (h : Sorted cmp l) (k : Mono n) :
    coef (cmp := cmp) k l = sumAt k l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [MvPoly.Terms.sorted_cons] at h
    unfold coef at ih ⊢
    rw [MvPoly.Terms.get?_cons, sumAt_cons]
    by_cases hk : k = t.1
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl, sumAt_eq_zero]
      · simp
      · intro u hu he
        have := h.1 u hu
        rw [he, Std.ReflCmp.compare_self (cmp := cmp)] at this
        cases this
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.symm), ih h.2, Int.zero_add]

/-- `nonzero` is the filter of the terms with a nonzero coefficient. -/
private theorem nonzero_eq (l : List (Mono n × Int)) : nonzero l = l.filter (·.2 != 0) := by
  induction l with
  | nil => rfl
  | cons t l ih => by_cases h : t.2 = 0 <;> simp [nonzero, h, ih]

/-- A run stored latest first, each step comparing as `dir`. -/
private def Strict (dir : Ordering) (l : List (Mono n × Int)) : Prop :=
  match dir with
  | .lt => l.Pairwise fun a b => cmp b.1 a.1 = .lt
  | .gt => Sorted cmp l
  | .eq => l.length ≤ 1

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- A list of at most one element is pairwise related by any relation. -/
private theorem pairwise_of_length {R : Mono n × Int → Mono n × Int → Prop} {l : List (Mono n × Int)}
    (h : l.length ≤ 1) : l.Pairwise R := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _
  | _ :: _ :: _, h => simp at h

omit [Std.LawfulEqCmp cmp] in
/-- A term above the latest term of a run that is not decreasing extends it to an
increasing run. -/
private theorem strict_inc {dir : Ordering} {last t : Mono n × Int} {rest : List (Mono n × Int)}
    (h : Strict (cmp := cmp) dir (last :: rest)) (hlt : cmp last.1 t.1 = .lt)
    (hd : dir ≠ .gt) : Strict (cmp := cmp) .lt (t :: last :: rest) := by
  have hr : (last :: rest).Pairwise fun a b => cmp b.1 a.1 = .lt := by
    cases dir with
    | lt => exact h
    | eq => exact pairwise_of_length h
    | gt => exact absurd rfl hd
  refine List.Pairwise.cons ?_ hr
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hlt
  · exact Std.TransCmp.lt_trans (List.rel_of_pairwise_cons hr hb) hlt

omit [Std.LawfulEqCmp cmp] in
/-- A term below the latest term of a run that is not increasing extends it to a
decreasing run. -/
private theorem strict_dec {dir : Ordering} {last t : Mono n × Int} {rest : List (Mono n × Int)}
    (h : Strict (cmp := cmp) dir (last :: rest)) (hgt : cmp last.1 t.1 = .gt)
    (hd : dir ≠ .lt) : Strict (cmp := cmp) .gt (t :: last :: rest) := by
  have hr : Sorted cmp (last :: rest) := by
    cases dir with
    | gt => exact h
    | eq => exact pairwise_of_length h
    | lt => exact absurd rfl hd
  have hlt := Std.OrientedCmp.lt_of_gt hgt
  refine List.Pairwise.cons ?_ hr
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hlt
  · exact Std.TransCmp.lt_trans hlt (List.rel_of_pairwise_cons hr hb)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- A run stays strict when its latest term is replaced by a term with the same monomial. -/
private theorem strict_head {dir : Ordering} {a a' : Mono n × Int} {rest : List (Mono n × Int)}
    (h : Strict (cmp := cmp) dir (a :: rest)) (he : a'.1 = a.1) :
    Strict (cmp := cmp) dir (a' :: rest) := by
  cases dir <;> simp only [Strict, List.pairwise_cons, List.length_cons, he] at h ⊢ <;> exact h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- A strict run is emitted as a term list in normal form with the same sum at every
monomial. -/
private theorem emit_spec {dir : Ordering} {l : List (Mono n × Int)} (h : Strict (cmp := cmp) dir l) :
    Normal (cmp := cmp) (emit dir l) ∧ ∀ k, sumAt k (emit dir l) = sumAt k l := by
  have hrev : (l.Pairwise fun a b => cmp b.1 a.1 = .lt) →
      Normal (cmp := cmp) (revNonzero l []) ∧ ∀ k, sumAt k (revNonzero l []) = sumAt k l := by
    intro hl
    rw [revNonzero_eq, List.append_nil]
    refine ⟨⟨List.pairwise_reverse.mpr (hl.filter _), fun t ht => ?_⟩, fun k => ?_⟩
    · simpa using (List.mem_filter.mp (List.mem_reverse.mp ht)).2
    · rw [sumAt_perm k (List.reverse_perm _), sumAt_filter]
  cases dir with
  | gt =>
    simp only [emit, nonzero_eq]
    refine ⟨⟨List.Pairwise.filter _ h, fun t ht => ?_⟩, fun k => sumAt_filter k l⟩
    simpa using (List.mem_filter.mp ht).2
  | lt => exact hrev h
  | eq => exact hrev (pairwise_of_length h)

/-- Splitting into runs gives term lists in normal form whose sums at every monomial
add up to the sum of the current run and of the terms still to read. -/
private theorem runs_spec : ∀ (dir : Ordering) (last : Mono n × Int) (rest ts : List (Mono n × Int)),
    Strict (cmp := cmp) dir (last :: rest) →
    (∀ r ∈ runs cmp dir last rest ts, Normal (cmp := cmp) r) ∧
      ∀ k, ((runs cmp dir last rest ts).map (sumAt k)).sum =
        sumAt k (last :: rest) + sumAt k ts
  | dir, last, rest, [], h => by
    obtain ⟨h₁, h₂⟩ := emit_spec h
    refine ⟨by simpa [runs] using h₁, fun k => ?_⟩
    simp [runs, h₂, sumAt_nil]
  | dir, last, rest, t :: ts, h => by
    have hbreak : (∀ r ∈ emit dir (last :: rest) :: runs cmp .eq t [] ts, Normal (cmp := cmp) r) ∧
        ∀ k, ((emit dir (last :: rest) :: runs cmp .eq t [] ts).map (sumAt k)).sum =
          sumAt k (last :: rest) + sumAt k (t :: ts) := by
      have hrun := emit_spec h
      obtain ⟨ih₁, ih₂⟩ := runs_spec .eq t [] ts (by simp [Strict])
      refine ⟨fun r hr => ?_, fun k => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hrun.1
        · exact ih₁ r hr
      · rw [List.map_cons, List.sum_cons, ih₂, hrun.2, sumAt_cons k t [], sumAt_cons k t ts,
          sumAt_nil]
        omega
    have hcont : ∀ o, Strict (cmp := cmp) o (t :: last :: rest) →
        (∀ r ∈ runs cmp o t (last :: rest) ts, Normal (cmp := cmp) r) ∧
          ∀ k, ((runs cmp o t (last :: rest) ts).map (sumAt k)).sum =
            sumAt k (last :: rest) + sumAt k (t :: ts) := by
      intro o ho
      obtain ⟨ih₁, ih₂⟩ := runs_spec o t (last :: rest) ts ho
      refine ⟨ih₁, fun k => ?_⟩
      rw [ih₂, sumAt_cons k t (last :: rest), sumAt_cons k t ts]
      omega
    cases hc : cmp last.1 t.1 with
    | eq =>
      have he : last.1 = t.1 := Std.LawfulEqCmp.eq_of_compare hc
      obtain ⟨ih₁, ih₂⟩ := runs_spec dir (last.1, last.2 + t.2) rest ts (strict_head h rfl)
      have hr : runs cmp dir last rest (t :: ts) = runs cmp dir (last.1, last.2 + t.2) rest ts := by
        cases dir <;> simp only [runs, hc]
      rw [hr]
      refine ⟨ih₁, fun k => ?_⟩
      rw [ih₂, sumAt_cons k (last.1, _) rest, sumAt_cons k last rest, sumAt_cons k t ts]
      simp only [he]
      by_cases hk : t.1 = k <;> simp only [hk, ite_true, ite_false] <;> omega
    | lt =>
      cases dir with
      | gt => simpa only [runs, hc] using hbreak
      | lt => simpa only [runs, hc] using hcont .lt (strict_inc h hc (by decide))
      | eq => simpa only [runs, hc] using hcont .lt (strict_inc h hc (by decide))
    | gt =>
      cases dir with
      | lt => simpa only [runs, hc] using hbreak
      | gt => simpa only [runs, hc] using hcont .gt (strict_dec h hc (by decide))
      | eq => simpa only [runs, hc] using hcont .gt (strict_dec h hc (by decide))

/-- `normalize` builds the insertion fold's term list. -/
theorem normalize_eq_ofList (ts : List (Mono n × Int)) :
    normalize cmp ts = MvPoly.Terms.ofList cmp ts := by
  match ts with
  | [] => rfl
  | [t] =>
    by_cases h : t.2 = 0 <;> simp [normalize, MvPoly.Terms.ofList, MvPoly.Terms.insert, h]
  | t :: u :: ts =>
    obtain ⟨hr₁, hr₂⟩ := runs_spec .eq t [] (u :: ts) (cmp := cmp) (by simp [Strict])
    obtain ⟨h₁, h₂⟩ := mergeAll_spec 64 _ hr₁
    apply MvPoly.Terms.ext h₁.1 (MvPoly.Terms.sorted_ofList _)
    intro k
    rw [get?_eq_opt h₁, h₂, MvPoly.Terms.get?_ofList]
    have : total (cmp := cmp) k (runs cmp .eq t [] (u :: ts)) = sumAt k (t :: u :: ts) := by
      rw [total, List.map_congr_left (fun r hr => coef_eq_sumAt (hr₁ r hr).1 k), hr₂,
        sumAt_cons k t [], sumAt_cons k t (u :: ts), sumAt_nil]
      omega
    rw [this]
    rfl

end Collect

/-- The renamed terms of `p` under `σ`, a dropped term omitted. -/
def projectTerms (σ : Fin m → Option (Fin n)) (p : Poly m) : List (Mono n × Int) :=
  p.termsList.filterMap fun t => (projectMono σ t.1).map (·, t.2)

/-- Project a sealed polynomial environment into one binder scope. Coordinates
outside that scope are set to zero, rather than becoming new parameters: a term
with a positive exponent at one of them is dropped, and every other term is
renamed by `projectMono`. This is the substitution `x i := (σ i).elim 0 X`,
computed term by term without polynomial multiplication. The renamed terms are
collected by `Collect.normalize`, which the kernel reduces with `O(t log t)` term
comparisons and coefficient additions for `t` terms, and `O(t)` when the
renaming keeps or reverses their order. Compiled code uses `MvPoly.ofTerms`,
which sorts at most once (`project_eq_impl`). -/
def Poly.project (σ : Fin m → Option (Fin n)) (p : Poly m) : Poly n :=
  let ts := projectTerms σ p
  { terms := (Collect.normalize Mono.lex ts).toArray
    sorted := by
      rw [List.toList_toArray, Collect.normalize_eq_ofList]
      exact MvPoly.Terms.sorted_ofList ts
    nonzero := by
      rw [List.toList_toArray, Collect.normalize_eq_ofList]
      exact MvPoly.Terms.nonzero_ofList ts }

/-- Compiled `Poly.project`: one sort and one combining pass. -/
def Poly.projectImpl (σ : Fin m → Option (Fin n)) (p : Poly m) : Poly n :=
  MvPoly.ofTerms (projectTerms σ p)

/-- `Poly.project` equals its compiled form `Poly.projectImpl`. As a `csimp` lemma
it lets compiled code collect terms with one sort, while the kernel reduces
`Collect.normalize`. -/
@[csimp] theorem Poly.project_eq_impl : @Poly.project = @Poly.projectImpl := by
  funext m n σ p
  apply MvPoly.termsList_inj
  rw [Poly.projectImpl, MvPoly.termsList_ofTerms]
  unfold Poly.project MvPoly.termsList
  rw [List.toList_toArray, Collect.normalize_eq_ofList]

/-- Once `projectStep` has rejected a monomial it stays rejected. -/
private theorem foldl_projectStep_none (σ : Fin m → Option (Fin n)) :
    ∀ L : List (Fin m × Nat), L.foldl (projectStep σ) none = none
  | [] => rfl
  | t :: L => by
    simp only [List.foldl_cons]
    have : projectStep σ none t = none := by unfold projectStep; split <;> rfl
    rw [this, foldl_projectStep_none σ L]

/-- The loop `projectMono.go` is the fold of `projectStep` from `some v`. -/
private theorem projectMono.go_eq (σ : Fin m → Option (Fin n)) :
    ∀ (v : Mono n) (L : List (Fin m × Nat)),
      projectMono.go σ v L = L.foldl (projectStep σ) (some v)
  | v, [] => rfl
  | v, t :: L => by
    simp only [projectMono.go, List.foldl_cons, projectStep]
    by_cases h0 : t.2 = 0
    · simp only [h0, ↓reduceIte, projectMono.go_eq σ v L]
    · simp only [h0, ↓reduceIte]
      cases σ t.1 with
      | some j => exact projectMono.go_eq σ _ L
      | none => exact (foldl_projectStep_none σ L).symm

/-- Raising the exponent of coordinate `j` by `k` multiplies the value of a monomial
by `x j ^ k`. -/
private theorem prod_set [CommSemiring S] (x : Fin n → S) (v : Mono n) (j : Fin n) (k : Nat) :
    Mono.prod x (v.set j (v[j] + k)) = Mono.prod x v * x j ^ k := by
  rw [HexMvPolyTheory.monoProd_eq_prod, HexMvPolyTheory.monoProd_eq_prod]
  have hw : ∀ i : Fin n, HexMvPolyTheory.monoEquiv (v.set j (v[j] + k)) i =
      HexMvPolyTheory.monoEquiv v i + if i = j then k else 0 := by
    intro i
    simp only [HexMvPolyTheory.monoEquiv_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : (j : Nat) ≠ i := fun e => h (Fin.ext e.symm)
      simp [h', h]
  simp_rw [hw, pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [pow_ite]

/-- The invariant of the projection fold from `some v`: a result `some e'` has the
value of `v` times the substituted powers of the coordinates read, and `none`
means that product is zero, since a positive power of a dropped coordinate is zero. -/
private theorem foldl_projectStep [CommSemiring S] (σ : Fin m → Option (Fin n)) (x : Fin n → S) :
    ∀ (L : List (Fin m × Nat)) (v : Mono n),
      match L.foldl (projectStep σ) (some v) with
      | some e' => Mono.prod x e' =
          Mono.prod x v * (L.map fun t => (σ t.1).elim 0 x ^ t.2).prod
      | none => (L.map fun t => (σ t.1).elim 0 x ^ t.2).prod = 0
  | [], v => by simp
  | t :: L, v => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    by_cases h0 : t.2 = 0
    · have hs : projectStep σ (some v) t = some v := by simp [projectStep, h0]
      rw [hs, h0, pow_zero, one_mul]
      exact foldl_projectStep σ x L v
    · cases hσ : σ t.1 with
      | none =>
        have hs : projectStep σ (some v) t = none := by simp [projectStep, h0, hσ]
        rw [hs, foldl_projectStep_none]
        simp [zero_pow h0]
      | some j =>
        have hs : projectStep σ (some v) t = some (v.set j (v[j] + t.2)) := by
          simp [projectStep, h0, hσ]
        rw [hs]
        have ih := foldl_projectStep σ x L (v.set j (v[j] + t.2))
        split at ih
        · rename_i e' he
          rw [he]
          simp only [Option.elim_some]
          rw [ih, prod_set]; ring
        · rename_i he
          rw [he]
          simp only
          rw [ih, mul_zero]

/-- Zipping the coordinates with a monomial's exponents pairs each coordinate with its
exponent. -/
private theorem zip_finRange (e : Mono m) :
    (List.finRange m).zip e.toList = (List.finRange m).map fun i => (i, e[i]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- `projectMono` evaluates as the substitution: the renamed monomial has the
value of the original one under the projected valuation, and a dropped one has
the value zero. -/
theorem projectMono_spec [CommSemiring S] (σ : Fin m → Option (Fin n)) (x : Fin n → S)
    (e : Mono m) :
    match projectMono σ e with
    | some e' => Mono.prod x e' = Mono.prod (fun i => (σ i).elim 0 x) e
    | none => Mono.prod (fun i => (σ i).elim 0 x) e = 0 := by
  have key : Mono.prod (fun i => (σ i).elim 0 x) e =
      (((List.finRange m).zip e.toList).map fun t => (σ t.1).elim 0 x ^ t.2).prod := by
    rw [HexMvPolyTheory.monoProd_eq_prod, zip_finRange, List.map_map, Fin.prod_univ_def]
    simp [HexMvPolyTheory.monoEquiv_apply, Function.comp_def]
  have h := foldl_projectStep σ x ((List.finRange m).zip e.toList) (Vector.replicate n 0)
  unfold projectMono
  rw [projectMono.go_eq]
  cases he : ((List.finRange m).zip e.toList).foldl (projectStep σ)
      (some (Vector.replicate n 0)) with
  | some e' =>
    rw [he] at h
    simp only
    rw [h, key]
    have : Mono.prod x (Vector.replicate n 0) = 1 := by
      rw [HexMvPolyTheory.monoProd_eq_prod]; simp [HexMvPolyTheory.monoEquiv_apply]
    rw [this, one_mul]
  | none =>
    rw [he] at h
    simp only
    rw [key, h]

/-- Projection evaluates as the substitution `x i := (σ i).elim 0 ρ`. -/
theorem Poly.project_correct (σ : Fin m → Option (Fin n)) (p : Poly m) (ρ : Fin n → ℝ) :
    (p.project σ).eval ρ = p.eval (fun i => (σ i).elim 0 ρ) := by
  let φ := Int.castRingHom ℝ
  let step (acc : Poly n) (t : Mono m × Int) : Poly n :=
    match projectMono σ t.1 with
    | some e' => acc.addMonomial e' t.2
    | none => acc
  have go : ∀ (L : List (Mono m × Int)) (acc : Poly n),
      MvPoly.eval₂ φ ρ (L.foldl step acc) =
        L.foldl (fun s t => s + φ t.2 * Mono.prod (fun i => (σ i).elim 0 ρ) t.1)
          (MvPoly.eval₂ φ ρ acc) := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons t L ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      have hspec := projectMono_spec σ ρ t.1
      simp only [step]
      cases he : projectMono σ t.1 with
      | some e' =>
        rw [he] at hspec
        simp only
        rw [MvPoly.eval₂_addMonomial _ _ (map_zero φ) (map_add φ), hspec]
      | none =>
        rw [he] at hspec
        simp only
        rw [hspec, mul_zero, add_zero]
  have hfold : ∀ (L : List (Mono m × Int)) (acc : Poly n),
      (L.filterMap fun t => (projectMono σ t.1).map (·, t.2)).foldl
        (fun p t => p.addMonomial t.1 t.2) acc = L.foldl step acc := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons t L ih =>
      intro acc
      cases he : projectMono σ t.1 <;> simp [step, he, ih]
  rw [Poly.project_eq_impl]
  unfold projectImpl projectTerms eval MvPoly.ofTerms
  rw [hfold, MvPoly.eval₂_eq _ _ p]
  have := go p.termsList 0
  rw [MvPoly.eval₂_zero _ _ (map_zero φ)] at this
  exact this

/-- The semantics of a single scoped atom, by definition. Stating it lets the
reifier compose proofs without a definitional-equality search, which can
unfold the atom's polynomial instead of reducing the structure projection. -/
theorem Scoped.toProp_atom {n : Nat} (p : Poly n) (c : Cmp) (ρ : Fin n → ℝ) :
    Scoped.toProp (.matrix (.atom ⟨p, c⟩)) ρ ↔ c.toProp (p.eval ρ) := Iff.rfl

/-- Source comparisons use the same orientation as integer atom differences. -/
def Cmp.rel (c : Cmp) (a b : ℝ) : Prop :=
  match c with
  | .eq => a = b | .ne => a ≠ b | .lt => a < b
  | .le => a ≤ b | .gt => b < a | .ge => b ≤ a

/-! Each comparison's relation stated in the source's own form. The reifier
ends every atom with one of these, so the kernel instantiates a lemma instead
of searching for the definitional equality: on a large term that search can
unfold `Real.lt` and then the term itself, past the kernel's recursion limit. -/

/-- `Cmp.eq.rel a b` is `a = b`. -/
theorem Cmp.rel_eq (a b : ℝ) : Cmp.eq.rel a b ↔ a = b := Iff.rfl
/-- `Cmp.ne.rel a b` is `a ≠ b`. -/
theorem Cmp.rel_ne (a b : ℝ) : Cmp.ne.rel a b ↔ a ≠ b := Iff.rfl
/-- `Cmp.lt.rel a b` is `a < b`. -/
theorem Cmp.rel_lt (a b : ℝ) : Cmp.lt.rel a b ↔ a < b := Iff.rfl
/-- `Cmp.le.rel a b` is `a ≤ b`. -/
theorem Cmp.rel_le (a b : ℝ) : Cmp.le.rel a b ↔ a ≤ b := Iff.rfl
/-- `Cmp.gt.rel a b` is `a > b`. -/
theorem Cmp.rel_gt (a b : ℝ) : Cmp.gt.rel a b ↔ a > b := Iff.rfl
/-- `Cmp.ge.rel a b` is `a ≥ b`. -/
theorem Cmp.rel_ge (a b : ℝ) : Cmp.ge.rel a b ↔ a ≥ b := Iff.rfl

/-- Positive denominator clearing preserves a comparison: if `(a - b) * d = p` with
`0 < d`, then the sign condition `c.toProp p` holds iff `c.rel a b`. This relates
an atom's cleared integer polynomial to the source comparison `a ⋈ b`. -/
theorem Cmp.clear_correct (c : Cmp) {a b p : ℝ} {d : Nat}
    (hd : 0 < d) (hp : (a - b) * d = p) : c.toProp p ↔ c.rel a b := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd'
  rw [← hp, mul_comm]
  cases c <;> simp [toProp, rel, mul_neg_iff, mul_nonpos_iff, sub_eq_zero,
    hd', hd0, hd'.le, not_lt_of_ge hd'.le, not_le_of_gt hd']

/-- A comparison of `a - b` with zero is the source comparison `c.rel a b`. -/
theorem Cmp.toProp_sub (c : Cmp) (a b : ℝ) : c.toProp (a - b) ↔ c.rel a b :=
  c.clear_correct Nat.one_pos (by simp)

namespace Denominator

/-- A coordinate is cleared to itself over the denominator `1`. -/
theorem leaf (a : ℝ) : a * (1 : Nat) = a := by simp

/-- A scalar that `norm_num` evaluates to the rational `n / d` is cleared to the
integer `n` over the denominator `d`. -/
theorem scalar {a : ℝ} {n : Int} {d : Nat} (h : Mathlib.Meta.NormNum.IsRat a n d) :
    a * d = n := by
  rw [h.to_raw_eq]
  exact div_mul_cancel₀ _ h.den_nz

/-- Restates the cleared integer `Int.negOfNat n` as the real `-n`, the form
`div_neg` takes for a negative divisor. -/
theorem negative {a : ℝ} {n d : Nat} (h : a * d = (Int.negOfNat n : ℤ)) :
    a * d = -(n : ℝ) := by simpa using h

/-- Restates the cleared integer `Int.ofNat n` as the real `n`, the form `div_pos`
takes for a positive divisor. -/
theorem natural {a : ℝ} {n d : Nat} (h : a * d = (Int.ofNat n : ℤ)) :
    a * d = (n : ℝ) := by simpa using h

/-- A sum cleared by a common multiple `l = d * u = e * v` of the two
denominators; the reifier uses the least common multiple. -/
theorem add {a b p q : ℝ} {d e l u v : Nat} (ha : a * d = p) (hb : b * e = q)
    (hu : d * u = l) (hv : e * v = l) : (a + b) * (l : Nat) = p * u + q * v := by
  rw [← ha, ← hb, add_mul]
  nth_rewrite 1 [← hu]
  rw [← hv, Nat.cast_mul, Nat.cast_mul]; ring

/-- A difference cleared by a common multiple `l = d * u = e * v` of the two
denominators; the reifier uses the least common multiple. -/
theorem sub {a b p q : ℝ} {d e l u v : Nat} (ha : a * d = p) (hb : b * e = q)
    (hu : d * u = l) (hv : e * v = l) : (a - b) * (l : Nat) = p * u - q * v := by
  rw [← ha, ← hb, sub_mul]
  nth_rewrite 1 [← hu]
  rw [← hv, Nat.cast_mul, Nat.cast_mul]; ring

/-- A product is cleared over the product of the two denominators. -/
theorem mul {a b p q : ℝ} {d e : Nat} (ha : a * d = p) (hb : b * e = q) :
    (a * b) * (d * e : Nat) = p * q := by
  rw [← ha, ← hb, Nat.cast_mul]; ring

/-- A negation is cleared over the same denominator, with the numerator negated. -/
theorem neg {a p : ℝ} {d : Nat} (ha : a * d = p) : (-a) * d = -p := by
  rw [← ha]; ring

/-- The power rule states the new denominator as the literal `n`, so no
later elaboration step has to evaluate `d ^ k`: Lean's elaborator refuses to
evaluate a literal power above `exponentiation.threshold`. -/
theorem pow {a p : ℝ} {d : Nat} (ha : a * d = p) (k n : Nat) (hn : d ^ k = n) :
    a ^ k * (n : Nat) = p ^ k := by
  rw [← hn, ← ha, Nat.cast_pow, mul_pow]

/-- The power rule at the denominator `1`, with no power of `d` to evaluate: the
kernel declines `Nat.pow` at an exponent of `2 ^ 32` or more even for the base
`1`. -/
theorem pow_unit {a p : ℝ} {d : Nat} (ha : a * d = p) (hd : d = 1) (k : Nat) :
    a ^ k * (1 : Nat) = p ^ k := by
  subst hd; rw [← ha]; simp

/-- A quotient by a scalar `b` that clears to the positive integer `k` over `e` is
cleared over `d * k`, with numerator `p * e`. -/
theorem div_pos {a b p : ℝ} {d e k : Nat} (ha : a * d = p)
    (hb : b * e = k) (hk : 0 < k) :
    (a / b) * (d * k : Nat) = p * e := by
  have hb0 : b ≠ 0 := by
    intro h
    have : (k : ℝ) = 0 := by simpa [h] using hb.symm
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) this
  rw [Nat.cast_mul, ← hb, ← ha]
  calc a / b * ((d : ℝ) * (b * e)) = (a / b * b) * (d * e) := by ring
       _ = (a * d) * e := by rw [div_mul_cancel₀ _ hb0]; ring

/-- A quotient by a scalar `b` that clears to the negative integer `-k` over `e` is
cleared over `d * k`, with numerator `-p * e`: the sign of the divisor moves into
the numerator. -/
theorem div_neg {a b p : ℝ} {d e k : Nat} (ha : a * d = p)
    (hb : b * e = -(k : ℝ)) (hk : 0 < k) :
    (a / b) * (d * k : Nat) = (-p) * e := by
  have h := div_pos (neg ha) (a := -a) (b := -b)
    (by simpa using congrArg Neg.neg hb) hk
  simpa using h

end Denominator

/-- Transport a reified scoped proof to the caller's arbitrary free valuation. -/
theorem Scoped.transport (p : Scoped n) (a b : Fin n → ℝ) (source : Prop)
    (hab : a = b) (h : p.toProp a ↔ source) : p.toProp b ↔ source := hab ▸ h

/-- A scoped implication, encoded as `¬p ∨ q`, holds at `ρ` iff `p` implies `q` at `ρ`. -/
theorem Scoped.imp_correct (p q : Scoped n) (ρ : Fin n → ℝ) :
    (p.imp q).toProp ρ ↔ (p.toProp ρ → q.toProp ρ) := by
  simp [imp, toProp, imp_iff_not_or]

/-- A scoped biconditional holds at `ρ` iff its operands are equivalent at `ρ`. The
reifier cites it so that the kernel instantiates a lemma rather than unfolding
`Scoped.toProp`. -/
theorem Scoped.iff_correct (p q : Scoped n) (ρ : Fin n → ℝ) :
    (p.iff q).toProp ρ ↔ (p.toProp ρ ↔ q.toProp ρ) := Iff.rfl

/-- The quantifier-free formula of a scoped formula without binders. -/
def Scoped.toQF? : Scoped n → Option (QF n)
  | .matrix p => some p
  | .not p =>
    match p.toQF? with
    | some a => some (.not a)
    | none => none
  | .and p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (.and a b)
    | _, _ => none
  | .or p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (.or a b)
    | _, _ => none
  | .iff p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (.iff a b)
    | _, _ => none
  | .quant _ _ => none

/-- A quantifier-free matrix is its own quantifier-free formula. -/
theorem Scoped.toQF?_matrix (p : QF n) : (Scoped.matrix p).toQF? = some p := rfl

/-- `toQF?` commutes with negation. -/
theorem Scoped.toQF?_not {p : Scoped n} {a : QF n} (h : p.toQF? = some a) :
    p.not.toQF? = some a.not := by
  simp only [toQF?, h]

/-- `toQF?` commutes with conjunction. -/
theorem Scoped.toQF?_and {p q : Scoped n} {a b : QF n} (hp : p.toQF? = some a)
    (hq : q.toQF? = some b) : (p.and q).toQF? = some (a.and b) := by
  simp only [toQF?, hp, hq]

/-- `toQF?` commutes with disjunction. -/
theorem Scoped.toQF?_or {p q : Scoped n} {a b : QF n} (hp : p.toQF? = some a)
    (hq : q.toQF? = some b) : (p.or q).toQF? = some (a.or b) := by
  simp only [toQF?, hp, hq]

/-- `toQF?` takes `Scoped.imp` to `QF.imp`. -/
theorem Scoped.toQF?_imp {p q : Scoped n} {a b : QF n} (hp : p.toQF? = some a)
    (hq : q.toQF? = some b) : (p.imp q).toQF? = some (a.imp b) := by
  simp only [Scoped.imp, toQF?, hp, hq, QF.imp]

/-- `toQF?` commutes with biconditional. -/
theorem Scoped.toQF?_iff {p q : Scoped n} {a b : QF n} (hp : p.toQF? = some a)
    (hq : q.toQF? = some b) : (p.iff q).toQF? = some (a.iff b) := by
  simp only [toQF?, hp, hq]

/-- A scoped formula without binders and its quantifier-free form `q`
(`toQF? p = some q`) have the same truth value at every valuation, so the reifier's
equivalence for `p` also holds for `q` with `QF` semantics. -/
theorem Scoped.toQF?_correct {p : Scoped n} {q : QF n} (h : p.toQF? = some q)
    (ρ : Fin n → ℝ) : q.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix p => cases h; rfl
  | not p ih =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i h'
    exact not_congr (ih h' ρ)
  | and p r ihp ihr | or p r ihp ihr =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i hp hr
    first | exact and_congr (ihp hp ρ) (ihr hr ρ) | exact or_congr (ihp hp ρ) (ihr hr ρ)
  | iff p r ihp ihr =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i hp hr
    exact iff_congr (ihp hp ρ) (ihr hr ρ)
  | quant _ _ => cases h

end Hex.RealFormula
