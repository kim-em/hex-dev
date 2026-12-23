/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

@[expose] public section

/-!
A merge sort of `(degree, value)` pairs by degree, written by structural recursion so
that the kernel reduces it directly (core `List.mergeSort` is well founded, and `decide +kernel`
does not reduce it).

The input is split into its maximal runs of nonincreasing degree (`runs`), which are merged in
rounds (`mergeAll`). Kernel lists of polynomials are in descending lexicographic order of the
exponents, so a list of terms read by their last exponent has at most one run per value of the
earlier exponents, and a univariate member is a single run. For `T` pairs in `R` runs the sort takes
`O(T (1 + log R))` comparisons. The result is sorted (`sorted_sort`), a permutation of the input
(`perm_sort`), and keeps the pairs of each degree in the reverse of their input order
(`ofDeg_sort`).
-/

namespace Hex.Coverings.DegreeSort

open List

variable {α : Type}

/-- Merge two lists sorted by degree; on equal degrees the left pair comes first. Structural in
the first list, and `go` in the second. -/
def merge : List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [], ys => ys
  | x :: xs, ys => go x xs (merge xs) ys
where
  /-- `go x xs m ys` merges `x :: xs` with `ys`, where `m` merges `xs` with any list. -/
  go (x : Nat × α) (xs : List (Nat × α)) (m : List (Nat × α) → List (Nat × α)) :
      List (Nat × α) → List (Nat × α)
    | [] => x :: xs
    | y :: ys => if x.1 ≤ y.1 then x :: m (y :: ys) else y :: go x xs m ys

/-- The maximal runs of nonincreasing degree, each reversed into nondecreasing order; the runs
come out in reverse order, so their concatenation is the reversed input (`flatten_runs`). -/
def runs : List (Nat × α) → List (List (Nat × α))
  | [] => []
  | a :: l => go a.1 [a] [] l
where
  /-- `go d cur done l`: `cur` is the current run, nondecreasing with first degree `d`, and
  `done` holds the finished runs. -/
  go (d : Nat) (cur : List (Nat × α)) (done : List (List (Nat × α))) :
      List (Nat × α) → List (List (Nat × α))
    | [] => cur :: done
    | a :: l => if a.1 ≤ d then go a.1 (a :: cur) done l else go a.1 [a] (cur :: done) l

/-- Merge adjacent pairs of runs. -/
def mergePairs : List (List (Nat × α)) → List (List (Nat × α))
  | a :: b :: rest => merge a b :: mergePairs rest
  | l => l

/-- Merge a list of sorted runs into one, by rounds of `mergePairs`. `n` rounds suffice for
`2 ^ n` runs; with fewer rounds the rest is merged one run at a time. -/
def mergeAll : Nat → List (List (Nat × α)) → List (Nat × α)
  | _, [] => []
  | _, [a] => a
  | 0, l => l.foldr merge []
  | n + 1, l => mergeAll n (mergePairs l)

/-- Sort by degree, merging the runs of the input (`runs`). -/
def sort (l : List (Nat × α)) : List (Nat × α) :=
  let rs := runs l
  mergeAll rs.length rs

/-- The values of a list sorted by degree, grouped by degree: entry `d` holds the values of
degree `d`, in reverse order (`getD_groups`). One pass, `O(T + D)` steps for `T` pairs of degree
at most `D`. -/
def groups : List (Nat × α) → List (List α)
  | [] => []
  | (e, v) :: l => List.replicate e [] ++ go e [v] l
where
  /-- `go i acc l`: the groups from degree `i` on, with `acc` the group of degree `i` so far. -/
  go (i : Nat) (acc : List α) : List (Nat × α) → List (List α)
    | [] => [acc]
    | (e, v) :: l =>
      if e == i then go i (v :: acc) l else acc :: (List.replicate (e - i - 1) [] ++ go e [v] l)

/-! # Correctness -/

/-- Sorted by degree. -/
def Sorted (l : List (Nat × α)) : Prop := l.Pairwise fun a b => a.1 ≤ b.1

/-- The pairs of degree `d`. -/
def ofDeg (d : Nat) (l : List (Nat × α)) : List (Nat × α) := l.filter fun u => u.1 == d

/-- `ofDeg d` distributes over `++`. -/
theorem ofDeg_append (d : Nat) (l l' : List (Nat × α)) : ofDeg d (l ++ l') = ofDeg d l ++ ofDeg d l' :=
  filter_append ..

/-- `ofDeg d` commutes with `List.reverse`. -/
theorem ofDeg_reverse (d : Nat) (l : List (Nat × α)) : ofDeg d l.reverse = (ofDeg d l).reverse :=
  filter_reverse ..

/-- `merge` is core `List.merge` with the comparison `a.1 ≤ b.1`. -/
theorem merge_eq : ∀ xs ys : List (Nat × α),
    merge xs ys = List.merge xs ys (fun a b => decide (a.1 ≤ b.1))
  | [], ys => by simp [merge]
  | x :: xs, ys => by
    induction ys with
    | nil => simp [merge, merge.go]
    | cons y ys ih =>
      show merge.go x xs (merge xs) (y :: ys) = _
      rw [merge.go, List.cons_merge_cons, merge_eq xs]
      by_cases h : x.1 ≤ y.1
      · simp [h]
      · simp only [h, ite_false, decide_false, Bool.false_eq_true]
        exact congrArg _ ih

/-- If `xs` and `ys` are sorted by degree, so is `merge xs ys`. -/
theorem sorted_merge {xs ys : List (Nat × α)} (hx : Sorted xs) (hy : Sorted ys) :
    Sorted (merge xs ys) := by
  rw [merge_eq]
  have := List.pairwise_merge (le := fun a b : Nat × α => decide (a.1 ≤ b.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total a.1 b.1) xs ys
    (hx.imp fun h => by simpa using h) (hy.imp fun h => by simpa using h)
  exact this.imp fun h => by simpa using h

/-- `merge xs ys` is a permutation of `xs ++ ys`. -/
theorem perm_merge (xs ys : List (Nat × α)) : (merge xs ys).Perm (xs ++ ys) := by
  rw [merge_eq]
  exact List.merge_perm_append _

/-- Merging keeps the pairs of each degree in order, those of the left list first. -/
theorem ofDeg_merge (d : Nat) : ∀ {xs ys : List (Nat × α)}, Sorted xs →
    ofDeg d (merge xs ys) = ofDeg d xs ++ ofDeg d ys
  | [], ys, _ => by simp [merge, ofDeg]
  | x :: xs, ys, hx => by
    induction ys with
    | nil => simp [merge, merge.go, ofDeg]
    | cons y ys ih =>
      show ofDeg d (merge.go x xs (merge xs) (y :: ys)) = _
      have hx' := List.pairwise_cons.1 hx
      rw [merge.go]
      by_cases h : x.1 ≤ y.1
      · rw [ite_eq_left h, ofDeg, filter_cons, ← ofDeg, ofDeg_merge d hx'.2]
        simp only [ofDeg, filter_cons]
        split <;> simp
      · rw [ite_eq_right h, ofDeg, filter_cons, ← ofDeg]
        have ih' : ofDeg d (merge.go x xs (merge xs) ys) = ofDeg d (x :: xs) ++ ofDeg d ys := ih
        rw [ih']
        by_cases hy : y.1 = d
        · have hnil : ofDeg d (x :: xs) = [] := by
            simp only [ofDeg, filter_eq_nil_iff, mem_cons, beq_iff_eq]
            rintro u (rfl | hu) rfl
            · omega
            · have := hx'.1 u hu; omega
          rw [hnil]
          simp [hy, ofDeg]
        · simp [hy, ofDeg]

/-- The runs of `runs.go d cur done l` concatenate to `l.reverse`, then `cur`, then the
finished runs `done`. -/
theorem flatten_runs_go : ∀ (l : List (Nat × α)) (d : Nat) (cur : List (Nat × α))
    (done : List (List (Nat × α))),
    (runs.go d cur done l).flatten = l.reverse ++ cur ++ done.flatten
  | [], _, cur, done => by simp [runs.go]
  | a :: l, d, cur, done => by
    rw [runs.go]
    split
    · rw [flatten_runs_go]; simp
    · rw [flatten_runs_go]; simp

/-- The runs of `l` concatenate to `l.reverse`. -/
theorem flatten_runs (l : List (Nat × α)) : (runs l).flatten = l.reverse := by
  cases l with
  | nil => rfl
  | cons a l => simp [runs, flatten_runs_go]

/-- If `cur` is sorted with every degree at least `d`, and every run in `done` is sorted, then
every run of `runs.go d cur done l` is sorted. -/
theorem sorted_runs_go : ∀ (l : List (Nat × α)) (d : Nat) (cur : List (Nat × α))
    (done : List (List (Nat × α))), Sorted cur → (∀ u ∈ cur, d ≤ u.1) →
    (∀ r ∈ done, Sorted r) → ∀ r ∈ runs.go d cur done l, Sorted r
  | [], d, cur, done, hc, _, hd => by
    simp only [runs.go, mem_cons]
    rintro r (rfl | hr)
    · exact hc
    · exact hd r hr
  | a :: l, d, cur, done, hc, hcd, hd => by
    rw [runs.go]
    split
    · rename_i h
      refine sorted_runs_go l a.1 (a :: cur) done
        (List.pairwise_cons.2 ⟨fun u hu => Nat.le_trans h (hcd u hu), hc⟩) ?_ hd
      intro u hu
      rcases mem_cons.1 hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hcd u hu)
    · refine sorted_runs_go l a.1 [a] (cur :: done) (List.pairwise_singleton ..) (by simp) ?_
      intro r hr
      rcases mem_cons.1 hr with rfl | hr
      · exact hc
      · exact hd r hr

/-- Every run of `l` is sorted by degree. -/
theorem sorted_runs (l : List (Nat × α)) : ∀ r ∈ runs l, Sorted r := by
  cases l with
  | nil => simp [runs]
  | cons a l =>
    exact sorted_runs_go l a.1 [a] [] (List.pairwise_singleton ..) (by simp) (by simp)

/-- What `mergePairs`, `mergeAll` and `sort` preserve: sortedness of the runs, and the
concatenation up to permutation and degree by degree. -/
theorem mergePairs_spec : ∀ rs : List (List (Nat × α)), (∀ r ∈ rs, Sorted r) →
    (∀ r ∈ mergePairs rs, Sorted r) ∧ (mergePairs rs).flatten.Perm rs.flatten ∧
      ∀ d, ofDeg d (mergePairs rs).flatten = ofDeg d rs.flatten
  | [], _ => by simp [mergePairs]
  | [a], h => ⟨h, Perm.refl _, fun _ => rfl⟩
  | a :: b :: rest, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    obtain ⟨h1, h2, h3⟩ := mergePairs_spec rest (fun r hr => h r (by simp [hr]))
    refine ⟨?_, ?_, fun d => ?_⟩
    · simp only [mergePairs, mem_cons]
      rintro r (rfl | hr)
      · exact sorted_merge ha hb
      · exact h1 r hr
    · simp only [mergePairs, flatten_cons]
      simpa [List.append_assoc] using (perm_merge a b).append h2
    · simp only [mergePairs, flatten_cons, ofDeg_append, ofDeg_merge d ha, h3, List.append_assoc]

/-- If every run in `rs` is sorted, merging them one at a time (`rs.foldr merge []`) gives a
sorted permutation of their concatenation with the same pairs of each degree, in the same
order. -/
theorem foldr_merge_spec : ∀ rs : List (List (Nat × α)), (∀ r ∈ rs, Sorted r) →
    Sorted (rs.foldr merge []) ∧ (rs.foldr merge []).Perm rs.flatten ∧
      ∀ d, ofDeg d (rs.foldr merge []) = ofDeg d rs.flatten
  | [], _ => by simp [Sorted]
  | a :: rs, h => by
    have ha := h a (by simp)
    obtain ⟨h1, h2, h3⟩ := foldr_merge_spec rs (fun r hr => h r (by simp [hr]))
    refine ⟨sorted_merge ha h1, (perm_merge _ _).trans (h2.append_left a), fun d => ?_⟩
    simp only [foldr_cons, flatten_cons, ofDeg_merge d ha, ofDeg_append, h3]

/-- If every run in `rs` is sorted, then for any number `n` of rounds `mergeAll n rs` is a sorted
permutation of their concatenation with the same pairs of each degree, in the same order. -/
theorem mergeAll_spec : ∀ (n : Nat) (rs : List (List (Nat × α))), (∀ r ∈ rs, Sorted r) →
    Sorted (mergeAll n rs) ∧ (mergeAll n rs).Perm rs.flatten ∧
      ∀ d, ofDeg d (mergeAll n rs) = ofDeg d rs.flatten
  | n, [], _ => by cases n <;> simp [mergeAll, Sorted]
  | n, [a], h => by
    have ha := h a (by simp)
    cases n <;> exact ⟨by simpa [mergeAll] using ha, by simp [mergeAll], fun _ => by simp [mergeAll]⟩
  | 0, a :: b :: rest, h => foldr_merge_spec _ h
  | n + 1, a :: b :: rest, h => by
    obtain ⟨h1, h2, h3⟩ := mergePairs_spec _ h
    obtain ⟨h4, h5, h6⟩ := mergeAll_spec n _ h1
    exact ⟨h4, h5.trans h2, fun d => (h6 d).trans (h3 d)⟩

/-- `sort l` is sorted by degree, is a permutation of `l`, and lists the pairs of each degree in
the reverse of their order in `l`. -/
theorem sort_spec (l : List (Nat × α)) :
    Sorted (sort l) ∧ (sort l).Perm l ∧ ∀ d, ofDeg d (sort l) = (ofDeg d l).reverse := by
  obtain ⟨h1, h2, h3⟩ := mergeAll_spec (runs l).length _ (sorted_runs l)
  rw [flatten_runs] at h2 h3
  exact ⟨h1, h2.trans (reverse_perm l), fun d => (h3 d).trans (ofDeg_reverse d l)⟩

/-- `sort l` is sorted by degree. -/
theorem sorted_sort (l : List (Nat × α)) : Sorted (sort l) := (sort_spec l).1

/-- `sort l` is a permutation of `l`. -/
theorem perm_sort (l : List (Nat × α)) : (sort l).Perm l := (sort_spec l).2.1

/-- `sort l` lists the pairs of degree `d` in the reverse of their order in `l`. -/
theorem ofDeg_sort (d : Nat) (l : List (Nat × α)) : ofDeg d (sort l) = (ofDeg d l).reverse :=
  (sort_spec l).2.2 d

/-- Entry `n` (default `[]`) of `List.replicate i [] ++ L` is `[]` for `n < i` and entry `n - i`
of `L` otherwise. -/
theorem getD_replicate_append (i n : Nat) (L : List (List α)) :
    (List.replicate i [] ++ L).getD n [] = if n < i then [] else L.getD (n - i) [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : n < i
  · simp [h]
  · simp [h]

/-- If every pair of `l` has degree greater than `d` (`h`), then `l` has no pairs of degree `d`. -/
theorem ofDeg_eq_nil {d : Nat} {l : List (Nat × α)} (h : ∀ u ∈ l, d < u.1) : ofDeg d l = [] := by
  simp only [ofDeg, filter_eq_nil_iff, beq_iff_eq]
  intro u hu e
  have := h u hu
  omega

/-- If `l` is sorted with every degree at least `i`, then entry `n` (default `[]`) of
`List.replicate i [] ++ groups.go i acc l` is the values of degree `n` in `l`, reversed,
followed by `acc` when `n = i`. -/
theorem getD_groups_go : ∀ (l : List (Nat × α)) (i : Nat) (acc : List α), Sorted l →
    (∀ u ∈ l, i ≤ u.1) → ∀ n, (List.replicate i [] ++ groups.go i acc l).getD n [] =
      ((ofDeg n l).map (·.2)).reverse ++ (if n = i then acc else [])
  | [], i, acc, _, _, n => by
    rw [groups.go, getD_replicate_append]
    by_cases h : n < i
    · simp [h, ofDeg, Nat.ne_of_lt h]
    · by_cases h' : n = i
      · subst h'; simp [ofDeg]
      · have : n - i ≠ 0 := by omega
        simp [h, h', ofDeg, List.getD_eq_getElem?_getD, this]
  | (e, v) :: l, i, acc, hs, hi, n => by
    have hs' := List.pairwise_cons.1 hs
    have hie : i ≤ e := hi _ (mem_cons_self ..)
    rw [groups.go]
    split
    · rename_i h
      have he : e = i := by simpa using h
      subst he
      rw [getD_groups_go l e (v :: acc) hs'.2 (fun u hu => hs'.1 u hu) n]
      by_cases hn : n = e
      · subst hn; simp [ofDeg]
      · simp [ofDeg, hn, Ne.symm hn]
    · rename_i h
      have he : e ≠ i := by simpa using h
      have ih := getD_groups_go l e [v] hs'.2 (fun u hu => hs'.1 u hu) n
      rw [getD_replicate_append] at ih
      rw [getD_replicate_append]
      by_cases hn : n < i
      · have h1 : n < e := by omega
        simp only [hn, ite_true, h1] at ih ⊢
        simp [ofDeg_eq_nil (d := n) (l := (e, v) :: l) (fun u hu => by
          rcases mem_cons.1 hu with rfl | hu
          · exact h1
          · exact Nat.lt_of_lt_of_le h1 (hs'.1 u hu)), Nat.ne_of_lt hn]
      · by_cases hn' : n = i
        · subst hn'
          have h1 : n < e := by omega
          simp [ofDeg_eq_nil (d := n) (l := (e, v) :: l) (fun u hu => by
            rcases mem_cons.1 hu with rfl | hu
            · exact h1
            · exact Nat.lt_of_lt_of_le h1 (hs'.1 u hu))]
        · have hni : n - i = (n - i - 1) + 1 := by omega
          rw [ite_eq_right hn, hni, List.getD_cons_succ, getD_replicate_append]
          rw [ite_eq_right hn']
          have hk : n - i - 1 - (e - i - 1) = n - e := by omega
          by_cases he' : n < e
          · have h2 : n - i - 1 < e - i - 1 := by omega
            simp only [h2, ite_true]
            rw [ofDeg_eq_nil (d := n) (l := (e, v) :: l) (fun u hu => by
              rcases mem_cons.1 hu with rfl | hu
              · exact he'
              · exact Nat.lt_of_lt_of_le he' (hs'.1 u hu))]
            simp
          · have h2 : ¬ n - i - 1 < e - i - 1 := by omega
            simp only [h2, ite_false, hk]
            simp only [he', ite_false] at ih
            rw [ih]
            by_cases hne : n = e
            · subst hne; simp [ofDeg]
            · simp [ofDeg, hne, Ne.symm hne]

/-- If `l` is sorted by degree (`hl`), entry `n` (default `[]`) of `groups l` is the values of
the pairs of degree `n`, in reverse order. -/
theorem getD_groups {l : List (Nat × α)} (hl : Sorted l) (n : Nat) :
    (groups l).getD n [] = ((ofDeg n l).map (·.2)).reverse := by
  match l, hl with
  | [], _ => simp [groups, ofDeg]
  | (e, v) :: l, hl =>
    have hs' := List.pairwise_cons.1 hl
    rw [groups, getD_groups_go l e [v] hs'.2 (fun u hu => hs'.1 u hu) n]
    by_cases hn : n = e
    · subst hn; simp [ofDeg]
    · simp [ofDeg, hn, Ne.symm hn]

end Hex.Coverings.DegreeSort
