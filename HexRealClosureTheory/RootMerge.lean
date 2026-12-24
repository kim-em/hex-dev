/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootMerge
public import Mathlib.Order.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup

public section

/-!
# Correctness of the natural merge sort

For an interpretation `v` into a linear order, a comparator whose successful
results agree with `compare` on interpreted values, and an equality handler
that retains an interpreted representative, a successful sort is strictly
increasing and has exactly the interpreted input values. If the comparator
always succeeds with the interpreted order and the interpreted input has no
duplicates, then the sort succeeds even when equality is a diagnostic.
-/

namespace Hex.RealClosure.Merge

variable {α : Type u} {ε : Type v} {β : Type w} [LinearOrder β]
variable {cmp : α → α → Except ε Ordering} {same : α → α → Except ε α} (v : α → β)

private theorem below (a : α) {l out : List α}
    (lower : ∀ y ∈ l, v a < v y)
    (mem : ∀ x, x ∈ out.map v ↔ x ∈ l.map v) : ∀ y ∈ out, v a < v y := by
  intro y hy
  obtain ⟨z, hz, same⟩ := List.mem_map.mp ((mem (v y)).mp (List.mem_map_of_mem hy))
  exact same ▸ lower z hz

section Sound

variable (exact : ∀ a b o, cmp a b = .ok o → o = compare (v a) (v b))
variable (keeps : ∀ a b c, same a b = .ok c → v c = v a)

include exact keeps

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), a
successful `merge` has the same set of interpreted values as `left ++ right`. -/
theorem merge_mem :
    ∀ (left right : List α) {out : List α}, merge cmp same left right = .ok out →
      ∀ x, x ∈ out.map v ↔ x ∈ (left ++ right).map v
  | [], right, out, merged => by
    rw [merge] at merged
    cases merged
    simp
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
          intro x
          have ih := merge_mem left (b :: right) hr x
          simp only [List.map_cons, List.mem_cons, ih, List.cons_append, List.map_append,
            List.mem_append] at *
      | gt =>
        simp only [hc] at merged
        cases hr : merge cmp same (a :: left) right with
        | error e => simp only [hr] at merged; cases merged
        | ok tail =>
          simp only [hr, Except.ok.injEq] at merged
          subst merged
          intro x
          have ih := merge_mem (a :: left) right hr x
          simp only [List.map_cons, List.mem_cons, ih, List.cons_append, List.map_append,
            List.mem_append] at *
          tauto
      | eq =>
        have equal : v a = v b := compare_eq_iff_eq.mp (exact a b .eq hc).symm
        simp only [hc] at merged
        cases hs : same a b with
        | error e => simp only [hs] at merged; cases merged
        | ok kept =>
          simp only [hs] at merged
          cases hr : merge cmp same left right with
          | error e => simp only [hr] at merged; cases merged
          | ok tail =>
            simp only [hr, Except.ok.injEq] at merged
            subst merged
            intro x
            have ih := merge_mem left right hr x
            have kv := keeps a b kept hs
            simp only [List.map_cons, List.mem_cons, ih, List.cons_append, List.map_append,
              List.mem_append, kv, ← equal] at *
            tauto
termination_by left right => left.length + right.length

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), a
successful `merge` of two lists strictly increasing in the interpreted order is strictly
increasing in that order. -/
theorem merge_sorted :
    ∀ (left right : List α) {out : List α},
      left.Pairwise (fun a b => v a < v b) → right.Pairwise (fun a b => v a < v b) →
      merge cmp same left right = .ok out → out.Pairwise (fun a b => v a < v b)
  | [], right, out, _, sr, merged => by
    rw [merge] at merged
    cases merged
    exact sr
  | a :: left, [], out, sl, _, merged => by
    rw [merge] at merged
    cases merged
    exact sl
  | a :: left, b :: right, out, sl, sr, merged => by
    obtain ⟨al, sl'⟩ := List.pairwise_cons.mp sl
    obtain ⟨br, sr'⟩ := List.pairwise_cons.mp sr
    rw [merge] at merged
    cases hc : cmp a b with
    | error e => simp only [hc] at merged; cases merged
    | ok order =>
      cases order with
      | lt =>
        have less : v a < v b := compare_lt_iff_lt.mp (exact a b .lt hc).symm
        simp only [hc] at merged
        cases hr : merge cmp same left (b :: right) with
        | error e => simp only [hr] at merged; cases merged
        | ok tail =>
          simp only [hr, Except.ok.injEq] at merged
          subst merged
          refine List.pairwise_cons.mpr ⟨?_, merge_sorted left (b :: right) sl' sr hr⟩
          refine below v a (l := left ++ b :: right) ?_ (merge_mem v exact keeps left (b :: right) hr)
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact al y hy
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact less
            · exact less.trans (br y hy)
      | gt =>
        have greater : v b < v a := compare_gt_iff_gt.mp (exact a b .gt hc).symm
        simp only [hc] at merged
        cases hr : merge cmp same (a :: left) right with
        | error e => simp only [hr] at merged; cases merged
        | ok tail =>
          simp only [hr, Except.ok.injEq] at merged
          subst merged
          refine List.pairwise_cons.mpr ⟨?_, merge_sorted (a :: left) right sl sr' hr⟩
          refine below v b (l := a :: left ++ right) ?_ (merge_mem v exact keeps (a :: left) right hr)
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact greater
            · exact greater.trans (al y hy)
          · exact br y hy
      | eq =>
        have equal : v a = v b := compare_eq_iff_eq.mp (exact a b .eq hc).symm
        simp only [hc] at merged
        cases hs : same a b with
        | error e => simp only [hs] at merged; cases merged
        | ok kept =>
          simp only [hs] at merged
          cases hr : merge cmp same left right with
          | error e => simp only [hr] at merged; cases merged
          | ok tail =>
            simp only [hr, Except.ok.injEq] at merged
            subst merged
            refine List.pairwise_cons.mpr ⟨?_, merge_sorted left right sl' sr' hr⟩
            rw [keeps a b kept hs]
            refine below v a (l := left ++ right) ?_ (merge_mem v exact keeps left right hr)
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact al y hy
            · exact equal ▸ br y hy
termination_by left right => left.length + right.length

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), the
runs returned by a successful `ascend` together have the same set of interpreted values as
`run.reverse ++ last :: rest`. -/
theorem ascend_mem (run : List α) (last : α) (rest : List α) {out : List (List α)}
    (split : ascend cmp same run last rest = .ok out) :
    ∀ x, x ∈ out.flatten.map v ↔ x ∈ (run.reverse ++ last :: rest).map v := by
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
        intro x
        rw [ih (last :: run) next step x]
        simp
      | eq =>
        have equal : v last = v next := compare_eq_iff_eq.mp (exact last next .eq compared).symm
        cases hs : same last next with
        | error e => simp [ascend, compared, hs] at split
        | ok kept =>
          have step : ascend cmp same run kept rest = .ok out := by
            simpa [ascend, compared, hs] using split
          intro x
          rw [ih run kept step x]
          have kv := keeps last next kept hs
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, kv, ← equal]
          tauto
      | gt =>
        cases tail : ascend cmp same [] next rest with
        | error e => simp [ascend, compared, tail] at split
        | ok found =>
          have same' : out = (last :: run).reverse :: found := by
            simpa [ascend, compared, tail] using split.symm
          subst same'
          intro x
          have h := ih [] next tail x
          simp only [List.reverse_nil, List.nil_append] at h
          simp only [List.flatten_cons, List.map_append, List.mem_append, h, List.reverse_cons,
            List.map_cons, List.mem_cons, List.map_nil, List.not_mem_nil, or_false, or_assoc]

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), if
`run.reverse ++ [last]` is strictly increasing in the interpreted order, then every run
returned by a successful `ascend` is strictly increasing in that order. -/
theorem ascend_sorted (run : List α) (last : α) (rest : List α) {out : List (List α)}
    (ordered : (run.reverse ++ [last]).Pairwise (fun a b => v a < v b))
    (split : ascend cmp same run last rest = .ok out) :
    ∀ r ∈ out, r.Pairwise (fun a b => v a < v b) := by
  induction rest generalizing run last out with
  | nil =>
    simp only [ascend, Except.ok.injEq] at split
    subst out
    simpa using ordered
  | cons next rest ih =>
    cases compared : cmp last next with
    | error e => simp [ascend, compared] at split
    | ok order =>
      cases order with
      | lt =>
        have less : v last < v next := compare_lt_iff_lt.mp (exact last next .lt compared).symm
        have step : ascend cmp same (last :: run) next rest = .ok out := by
          simpa [ascend, compared] using split
        refine ih (last :: run) next ?_ step
        rw [List.reverse_cons, List.pairwise_append]
        refine ⟨ordered, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rcases List.mem_append.mp ha with ha | ha
        · exact (List.pairwise_append.mp ordered).2.2 a ha last (by simp) |>.trans less
        · rw [List.mem_singleton] at ha
          exact ha ▸ less
      | eq =>
        have equal : v last = v next := compare_eq_iff_eq.mp (exact last next .eq compared).symm
        cases hs : same last next with
        | error e => simp [ascend, compared, hs] at split
        | ok kept =>
          have step : ascend cmp same run kept rest = .ok out := by
            simpa [ascend, compared, hs] using split
          refine ih run kept ?_ step
          have kv := keeps last next kept hs
          rw [List.pairwise_append] at ordered ⊢
          refine ⟨ordered.1, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          rw [kv]
          exact ordered.2.2 a ha last (by simp)
      | gt =>
        cases tail : ascend cmp same [] next rest with
        | error e => simp [ascend, compared, tail] at split
        | ok found =>
          have same' : out = (last :: run).reverse :: found := by
            simpa [ascend, compared, tail] using split.symm
          subst same'
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · simpa using ordered
          · exact ih [] next (by simp) tail r hr

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), the
runs returned by a successful `runs` together have the same set of interpreted values as the
input. -/
theorem runs_mem (values : List α) {out : List (List α)} (split : runs cmp same values = .ok out) :
    ∀ x, x ∈ out.flatten.map v ↔ x ∈ values.map v := by
  cases values with
  | nil =>
    simp only [runs, Except.ok.injEq] at split
    simp [← split]
  | cons first rest => simpa using ascend_mem v exact keeps [] first rest split

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), every
run returned by a successful `runs` is strictly increasing in the interpreted order. -/
theorem runs_sorted (values : List α) {out : List (List α)} (split : runs cmp same values = .ok out) :
    ∀ r ∈ out, r.Pairwise (fun a b => v a < v b) := by
  cases values with
  | nil =>
    simp only [runs, Except.ok.injEq] at split
    simp [← split]
  | cons first rest => exact ascend_sorted v exact keeps [] first rest (by simp) split

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), a
successful `mergeRuns` has the same set of interpreted values as the concatenated runs. -/
theorem mergeRuns_mem (found : List (List α)) {out : List α}
    (merged : mergeRuns cmp same found = .ok out) :
    ∀ x, x ∈ out.map v ↔ x ∈ found.flatten.map v := by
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
    intro x
    rw [merge_mem v exact keeps low high whole x, List.map_append, List.mem_append, ih1 h, ih2 h',
      ← List.mem_append, ← List.map_append, ← List.flatten_append, List.take_append_drop]

/-- Assuming `exact` (successful comparisons agree with the interpreted order) and `keeps`
(a successful equality result has the interpreted value of its first argument), a
successful `mergeRuns` of runs strictly increasing in the interpreted order is strictly
increasing in that order. -/
theorem mergeRuns_sorted (found : List (List α)) {out : List α}
    (ordered : ∀ r ∈ found, r.Pairwise (fun a b => v a < v b))
    (merged : mergeRuns cmp same found = .ok out) : out.Pairwise (fun a b => v a < v b) := by
  induction found using mergeRuns.induct cmp same generalizing out with
  | case1 =>
    simp only [mergeRuns, Except.ok.injEq] at merged
    simp [← merged]
  | case2 run =>
    simp only [mergeRuns, Except.ok.injEq] at merged
    exact merged ▸ ordered run (by simp)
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
    exact merge_sorted v exact keeps low high
      (ih1 (fun r hr => ordered r (List.mem_of_mem_take hr)) h)
      (ih2 (fun r hr => ordered r (List.mem_of_mem_drop hr)) h') whole

/-- A successful sort has exactly the interpreted input values. -/
theorem sort_mem (values : List α) {out : List α} (sorted : sort cmp same values = .ok out) :
    ∀ x, x ∈ out.map v ↔ x ∈ values.map v := by
  cases found : runs cmp same values with
  | error e => simp [sort, found] at sorted
  | ok found' =>
    have merged : mergeRuns cmp same found' = .ok out := by simpa [sort, found] using sorted
    intro x
    rw [mergeRuns_mem v exact keeps found' merged x, runs_mem v exact keeps values found x]

/-- A successful sort is strictly increasing in the interpreted order. -/
theorem sort_sorted (values : List α) {out : List α} (sorted : sort cmp same values = .ok out) :
    out.Pairwise (fun a b => v a < v b) := by
  cases found : runs cmp same values with
  | error e => simp [sort, found] at sorted
  | ok found' =>
    have merged : mergeRuns cmp same found' = .ok out := by simpa [sort, found] using sorted
    exact mergeRuns_sorted v exact keeps found' (runs_sorted v exact keeps values found) merged

end Sound

section Success

variable (exact : ∀ a b, cmp a b = .ok (compare (v a) (v b)))

include exact

/-- If the comparator always returns the comparison of the interpreted values (`exact`),
`merge` succeeds whenever the interpreted values of `left ++ right` are pairwise distinct;
the equality handler is never called. -/
theorem merge_success :
    ∀ (left right : List α), ((left ++ right).map v).Nodup →
      ∃ out, merge cmp same left right = .ok out
  | [], right, _ => ⟨right, by rw [merge]⟩
  | a :: left, [], _ => ⟨a :: left, by rw [merge]⟩
  | a :: left, b :: right, distinct => by
    have different : v a ≠ v b := by
      intro equal
      have := List.nodup_iff_pairwise_ne.mp distinct
      simp only [List.cons_append, List.map_cons, List.map_append, List.pairwise_cons,
        List.mem_append, List.mem_cons, List.mem_map] at this
      exact this.1 (v b) (Or.inr (Or.inl rfl)) equal
    rw [merge, exact a b]
    rcases lt_or_gt_of_ne different with less | greater
    · rw [compare_lt_iff_lt.mpr less]
      have sub : ((left ++ b :: right).map v).Nodup := by
        simpa using (List.nodup_cons.mp (by simpa using distinct)).2
      obtain ⟨out, h⟩ := merge_success left (b :: right) sub
      exact ⟨a :: out, by simp only [h]⟩
    · rw [compare_gt_iff_gt.mpr greater]
      have sub : ((a :: left ++ right).map v).Nodup := by
        have p : ((a :: left ++ b :: right).map v).Perm (v b :: (a :: left ++ right).map v) := by
          simpa using (List.perm_middle (a := v b) (l₁ := (a :: left).map v)
            (l₂ := right.map v))
        exact (List.nodup_cons.mp (p.nodup_iff.mp distinct)).2
      obtain ⟨out, h⟩ := merge_success (a :: left) right sub
      exact ⟨b :: out, by simp only [h]⟩
termination_by left right => left.length + right.length

/-- If the comparator always returns the comparison of the interpreted values (`exact`),
`ascend` succeeds whenever the interpreted values of `run.reverse ++ last :: rest` are
pairwise distinct. -/
theorem ascend_success (run : List α) (last : α) (rest : List α)
    (distinct : ((run.reverse ++ last :: rest).map v).Nodup) :
    ∃ out, ascend cmp same run last rest = .ok out := by
  induction rest generalizing run last with
  | nil => exact ⟨_, rfl⟩
  | cons next rest ih =>
    have different : v last ≠ v next := by
      intro equal
      have := (List.nodup_append.mp (by simpa using distinct)).2.1
      simp only [List.nodup_cons, List.mem_cons] at this
      exact this.1 (Or.inl equal)
    rcases lt_or_gt_of_ne different with less | greater
    · obtain ⟨out, h⟩ := ih (last :: run) next (by simpa using distinct)
      exact ⟨out, by simp only [ascend, exact, compare_lt_iff_lt.mpr less, h]⟩
    · have tailDistinct : (([] : List α).reverse ++ next :: rest).map v |>.Nodup := by
        have := (List.nodup_append.mp (by simpa using distinct)).2.1
        simpa using (List.nodup_cons.mp this).2
      obtain ⟨found, h⟩ := ih [] next tailDistinct
      exact ⟨(last :: run).reverse :: found,
        by simp only [ascend, exact, compare_gt_iff_gt.mpr greater, h]⟩

omit exact [LinearOrder β] in
private theorem nodup_halves (found : List (List α)) (n : Nat) (distinct : (found.flatten.map v).Nodup) :
    ((found.take n).flatten.map v).Nodup ∧ ((found.drop n).flatten.map v).Nodup := by
  rw [← List.take_append_drop n found, List.flatten_append, List.map_append] at distinct
  exact ⟨(List.nodup_append.mp distinct).1, (List.nodup_append.mp distinct).2.1⟩

/-- If the comparator always succeeds with the interpreted order (`exact`), the equality
handler never succeeds (`strict`), and the concatenated runs have pairwise distinct
interpreted values, then `mergeRuns` succeeds. -/
theorem mergeRuns_success (strict : ∀ a b c, same a b ≠ .ok c) (found : List (List α)) (distinct : (found.flatten.map v).Nodup) :
    ∃ out, mergeRuns cmp same found = .ok out := by
  induction found using mergeRuns.induct cmp same with
  | case1 => exact ⟨[], by rw [mergeRuns]⟩
  | case2 run => exact ⟨run, by rw [mergeRuns]⟩
  | case3 first second rest e h ih =>
    obtain ⟨_, h'⟩ := ih (nodup_halves v _ _ distinct).1
    rw [h] at h'
    cases h'
  | case4 first second rest low h e h' ih1 ih2 =>
    obtain ⟨_, h''⟩ := ih2 (nodup_halves v _ _ distinct).2
    rw [h'] at h''
    cases h''
  | case5 first second rest low h high h' ih1 ih2 =>
    have pl := mergeRuns_perm strict _ h
    have ph := mergeRuns_perm strict _ h'
    have whole : ((low ++ high).map v).Nodup := by
      refine ((pl.append ph).map v).nodup_iff.mpr ?_
      rwa [← List.flatten_append, List.take_append_drop]
    obtain ⟨out, merged⟩ := merge_success v exact low high whole
    refine ⟨out, ?_⟩
    rw [mergeRuns, h]
    dsimp only
    rw [h']
    exact merged

/-- With an exact comparator, distinct interpreted inputs never reach the
equality diagnostic, so the sort succeeds. -/
theorem sort_success (strict : ∀ a b c, same a b ≠ .ok c) (values : List α) (distinct : (values.map v).Nodup) :
    ∃ out, sort cmp same values = .ok out := by
  cases values with
  | nil => exact ⟨[], by rw [sort, runs]; dsimp only; rw [mergeRuns]⟩
  | cons first rest =>
    obtain ⟨found, split⟩ := ascend_success v exact [] first rest (by simpa using distinct)
    have p := runs_perm strict (first :: rest) split
    obtain ⟨out, merged⟩ := mergeRuns_success v exact strict found ((p.map v).nodup_iff.mpr distinct)
    exact ⟨out, by simp only [sort, runs, split, merged]⟩

end Success

end Hex.RealClosure.Merge
