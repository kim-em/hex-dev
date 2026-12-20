/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Compare
import all HexGroebner.Runtime

/-! The stable merge sort of identifiers.

The private bottom-up merge sort `sortIds` returns a permutation of its input
(`sortIds_perm`), sorted non-increasingly by `MonomialTable.compare` (`sortIds_sorted`)
and strictly decreasing when the identifiers have pairwise distinct exponent vectors
(`sortIds_lt`). Each pass merges adjacent runs with `List.merge`; the comparison is a
total preorder because it is `TermOrder.cmp` on exponent vectors. The public theorems
lift this to successful runs of `Computation.sort` and `Computation.sortSupport`, which
change only the work counter and, for `sortSupport`, the support queue. The `sortIds`
facts mention a private definition and are reached with `import all`. -/


namespace HexGroebnerTheory.Refines
open Hex Hex.Groebner
open List (Perm)
local infixl:50 " ~ " => List.Perm

/-- The run `src[i:j]` of an array as a list. -/
def run (src : Array Nat) (i j : Nat) : List Nat := (src.toList.drop i).take (j - i)

theorem run_cons {src : Array Nat} {i j : Nat} (h : i < j) (hj : j ≤ src.size) :
    run src i j = src[i]! :: run src (i + 1) j := by
  unfold run
  rw [List.drop_eq_getElem_cons (by simp; omega), show j - i = (j - (i + 1)) + 1 by omega,
    List.take_succ_cons]
  simp [getElem!_pos src i (by omega)]

theorem run_nil (src : Array Nat) {i j : Nat} (h : j ≤ i) : run src i j = [] := by
  simp [run, show j - i = 0 by omega]

theorem set_take {dst : Array Nat} {out : Nat} (h : out < dst.size) (x : Nat) :
    (dst.set! out x).toList.take (out + 1) = dst.toList.take out ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1
    by_cases hi : i < out
    · rw [List.getElem_append_left (by simp; omega)]
      simp [Nat.ne_of_gt hi]
    · have : i = out := by omega
      subst this
      rw [List.getElem_append_right (by simp)]
      simp

theorem set_drop {dst : Array Nat} {out stop : Nat} (h : out < stop) (x : Nat) :
    (dst.set! out x).toList.drop stop = dst.toList.drop stop := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_set]
    omega

/-- The merge order of `mergeRuns`: the left run wins unless strictly below. -/
def descending (T : MonomialTable) (order : TermOrder) (a b : Nat) : Bool := T.compare order a b != .lt

theorem mergeRuns_eq (T : MonomialTable) (order : TermOrder) (src : Array Nat) (middle stop : Nat)
    (hstop : stop ≤ src.size) :
    ∀ (k : Nat) (dst : Array Nat) (left right out : Nat), stop - out = k → left ≤ middle →
      middle ≤ right → right ≤ stop → dst.size = src.size →
      out + (middle - left) + (stop - right) = stop →
      (MonomialTable.mergeRuns T order src middle stop dst left right out).toList =
        dst.toList.take out ++ List.merge (run src left middle) (run src right stop) (descending T order) ++
          dst.toList.drop stop := by
  intro k
  induction k with
  | zero =>
    intro dst left right out hk hl hm hr hd hc
    rw [MonomialTable.mergeRuns]
    simp only [show ¬ out < stop by omega, ite_false]
    rw [ run_nil src (by omega), run_nil src (by omega)]
    simp only [List.merge_right, List.append_nil]
    rw [show out = stop by omega, List.take_append_drop]
  | succ k ih =>
    intro dst left right out hk hl hm hr hd hc
    rw [MonomialTable.mergeRuns]
    simp only [show out < stop by omega, ite_true]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcond
      have hlm := hcond.1
      rw [ih _ (left + 1) right (out + 1) (by omega) (by omega) hm hr (by simp [hd]) (by omega),
        set_take (by omega), set_drop (by omega), run_cons (i := left) (j := middle) hlm (by omega)]
      by_cases hright : right < stop
      · rw [run_cons (i := right) hright hstop, List.cons_merge_cons_pos]
        · simp
        · have := hcond.2
          simp only [show ¬ right ≥ stop by omega, false_or] at this
          simp [descending, this]
      · rw [run_nil src (by omega : stop ≤ right)]
        simp
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
        not_and, not_or] at hcond
      have hright : right < stop := by
        by_cases hlm : left < middle
        · have := (hcond hlm).1; omega
        · omega
      rw [ih _ left (right + 1) (out + 1) (by omega) hl (by omega) (by omega) (by simp [hd]) (by omega),
        set_take (by omega), set_drop (by omega), run_cons (i := right) hright hstop]
      by_cases hlm : left < middle
      · rw [run_cons (i := left) (j := middle) hlm (by omega), List.cons_merge_cons_neg]
        · simp
        · simp [descending, (hcond hlm).2]
      · rw [run_nil src (by omega : middle ≤ left)]
        simp

theorem le_trans {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (a b c : Nat) : descending T order a b = true → descending T order b c = true → descending T order a c = true := by
  simp only [descending, compare_eq hT, bne_iff_ne, ne_eq]
  intro h1 h2
  have h1' : (order.cmp n (vec T n a) (vec T n b)).isGE := by
    cases h : order.cmp n (vec T n a) (vec T n b) <;> simp_all
  have h2' : (order.cmp n (vec T n b) (vec T n c)).isGE := by
    cases h : order.cmp n (vec T n b) (vec T n c) <;> simp_all
  have := Std.TransCmp.isGE_trans h1' h2'
  intro h; rw [h] at this; exact absurd this (by decide)

theorem le_total {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (a b : Nat) : (descending T order a b || descending T order b a) = true := by
  simp only [descending, compare_eq hT, Bool.or_eq_true, bne_iff_ne, ne_eq]
  by_cases h : order.cmp n (vec T n a) (vec T n b) = .lt
  · right; rw [Std.OrientedCmp.eq_swap (cmp := order.cmp n), h]; decide
  · left; exact h

/-- Runs of width `w` in the prefix `a[:c]` are non-increasing for `r`. -/
def Runs (r : Nat → Nat → Bool) (w : Nat) (a : Array Nat) (c : Nat) : Prop :=
  ∀ i j x y, i < j → j < c → a[i]? = some x → a[j]? = some y → i / w = j / w → r x y = true

theorem getElem_run {src : Array Nat} {i j p : Nat} (hj : j ≤ src.size)
    (hp : p < (run src i j).length) : (run src i j)[p] = src[i + p]'(by simp [run] at hp; omega) := by
  simp [run]

theorem length_run {src : Array Nat} {i j : Nat} (hj : j ≤ src.size) :
    (run src i j).length = j - i := by
  simp [run]; omega

theorem run_pairwise {r : Nat → Nat → Bool} {w : Nat} {src : Array Nat} {c : Nat}
    (h : Runs r w src c) {i j : Nat} (hj : j ≤ src.size) (hjc : j ≤ c)
    (hblock : ∀ p, i ≤ p → p < j → p / w = i / w) :
    (run src i j).Pairwise (fun a b => r a b = true) := by
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  rw [getElem_run hj, getElem_run hj]
  have hq' := hq; rw [length_run hj] at hq'
  exact h (i + p) (i + q) _ _ (by omega) (by omega) (Array.getElem?_eq_getElem _)
    (Array.getElem?_eq_getElem _)
    ((hblock _ (by omega) (by omega)).trans (hblock _ (by omega) (by omega)).symm)

/-- Merge of block `b` in the pass with run width `w` over an array of size `N`. -/
def passStep (T : MonomialTable) (order : TermOrder) (src : Array Nat) (N w : Nat)
    (d : Array Nat) (b : Nat) : Array Nat :=
  MonomialTable.mergeRuns T order src (min (b * 2 * w + w) N) (min (b * 2 * w + 2 * w) N) d
    (b * 2 * w) (min (b * 2 * w + w) N) (b * 2 * w)

/-- Invariant after the first blocks of a pass: the merged prefix `d[:c]` permutes
`src[:c]` and has non-increasing runs of width `2 * w`. -/
structure PassInv (T : MonomialTable) (order : TermOrder) (src : Array Nat) (N w : Nat)
    (d : Array Nat) (c : Nat) : Prop where
  size : d.size = N
  perm : d.toList.take c ~ src.toList.take c
  runs : Runs (descending T order) (2 * w) d c

theorem run_append (src : Array Nat) {i m j : Nat} (him : i ≤ m) (hmj : m ≤ j) :
    run src i m ++ run src m j = (src.toList.drop i).take (j - i) := by
  unfold run
  rw [show j - i = (m - i) + (j - m) by omega, List.take_add, List.drop_drop,
    show i + (m - i) = m by omega]

theorem div_block {p w q : Nat} (h1 : q * w ≤ p) (h2 : p < q * w + w) :
    p / w = q :=
  Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)

theorem passStep_inv {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    {src d : Array Nat} {N w k : Nat} (hN : src.size = N) (hw : 0 < w)
    (hsrc : Runs (descending T order) w src N) (hk : k * 2 * w < N)
    (hinv : PassInv T order src N w d (k * 2 * w)) :
    PassInv T order src N w (passStep T order src N w d k) (min ((k + 1) * 2 * w) N) := by
  have hstop : min ((k + 1) * 2 * w) N = min (k * 2 * w + 2 * w) N := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [hstop]
  generalize hs : k * 2 * w = start at *
  have hm := mergeRuns_eq T order src (min (start + w) N) (min (start + 2 * w) N) (by omega)
    _ d start (min (start + w) N) start rfl (by omega) (Nat.le_refl _) (by omega)
    (by rw [hinv.size, hN]) (by omega)
  simp only [passStep, hs]
  generalize MonomialTable.mergeRuns T order src (min (start + w) N) (min (start + 2 * w) N) d start
    (min (start + w) N) start = d' at hm ⊢
  generalize hM : List.merge (run src start (min (start + w) N))
    (run src (min (start + w) N) (min (start + 2 * w) N)) (descending T order) = M at hm
  have hlenM : M.length = min (start + 2 * w) N - start := by
    rw [← hM, List.length_merge, length_run (by omega), length_run (by omega)]; omega
  have hd := hinv.size
  have hA : (d.toList.take start).length = start := by simp; omega
  have hsize : d'.size = N := by
    have := congrArg List.length hm
    simp only [Array.length_toList, List.length_append, List.length_take, List.length_drop,
      hlenM, Array.length_toList] at this
    omega
  have hleft : ∀ i, i < start → d'[i]? = d[i]? := by
    intro i hi
    rw [← Array.getElem?_toList, hm, List.append_assoc, List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hi, Array.getElem?_toList]
  have hmid : ∀ i, start ≤ i → d'[i]? = M[i - start]? ∨ min (start + 2 * w) N ≤ i := by
    intro i hi
    by_cases hi' : i < min (start + 2 * w) N
    · left
      rw [← Array.getElem?_toList, hm, List.append_assoc, List.getElem?_append_right (by omega),
        hA, List.getElem?_append_left (by omega)]
    · right; omega
  refine ⟨hsize, ?_, ?_⟩
  · have htake : d'.toList.take (min (start + 2 * w) N) = d.toList.take start ++ M := by
      rw [hm, List.take_left' (by simp only [List.length_append, hA, hlenM]; omega)]
    rw [htake, show min (start + 2 * w) N = start + (min (start + 2 * w) N - start) by omega,
      List.take_add, ← run_append src (m := min (start + w) N) (by omega) (by omega)]
    exact hinv.perm.append (hM ▸ List.merge_perm_append _)
  · have hpair : M.Pairwise (fun a b => descending T order a b = true) := by
      rw [← hM]
      exact List.pairwise_merge (le_trans hT order) (le_total hT order) _ _
        (run_pairwise hsrc (by omega) (by omega) (fun p hp hp' => by
          rw [div_block (q := k * 2) (by rw [hs]; omega) (by rw [hs]; omega),
            div_block (q := k * 2) (by rw [hs]) (by rw [hs]; omega)]))
        (run_pairwise hsrc (by omega) (by omega) (fun p hp hp' => by
          rw [div_block (q := k * 2 + 1) (by rw [Nat.add_mul, hs]; omega)
              (by rw [Nat.add_mul, hs]; omega),
            div_block (q := k * 2 + 1) (by rw [Nat.add_mul, hs]; omega)
              (by rw [Nat.add_mul, hs]; omega)]))
    intro i j x y hij hj hx hy hblk
    have hk2 : start = k * (2 * w) := by rw [← hs, Nat.mul_assoc]
    by_cases hjs : j < start
    · rw [hleft i (by omega)] at hx
      rw [hleft j hjs] at hy
      exact hinv.runs i j x y hij hjs hx hy hblk
    by_cases his : start ≤ i
    · rcases hmid i his with hx' | hx'
      · rcases hmid j (by omega) with hy' | hy'
        · rw [hx'] at hx
          rw [hy'] at hy
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hy
          exact List.pairwise_iff_getElem.mp hpair _ _ hi' hj' (by omega)
        · omega
      · omega
    · exfalso
      have h1 : i / (2 * w) < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have h2 : k ≤ j / (2 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega

/-- Number of blocks of width `2 * w` covering `N` entries. -/
abbrev blocks (N w : Nat) : Nat := (N + 2 * w - 1) / (2 * w)

theorem block_lt {N w k : Nat} (hw : 0 < w) (hk : k < blocks N w) : k * 2 * w < N := by
  have h := Nat.div_mul_le_self (N + 2 * w - 1) (2 * w)
  have h' : (k + 1) * (2 * w) ≤ blocks N w * (2 * w) := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h'
  unfold blocks at h'
  omega

theorem blocks_cover (N w : Nat) (hw : 0 < w) : N ≤ blocks N w * 2 * w := by
  have h := Nat.lt_div_mul_add (a := N + 2 * w - 1) (b := 2 * w) (by omega)
  rw [Nat.mul_assoc]
  unfold blocks
  omega

/-- One complete pass merges adjacent runs of width `w` into runs of width `2 * w`. -/
theorem pass_inv {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    {src dst : Array Nat} {N w : Nat} (hN : src.size = N) (hw : 0 < w)
    (hsrc : Runs (descending T order) w src N) (hd : dst.size = N) :
    PassInv T order src N w ((List.range' 0 (blocks N w)).foldl (passStep T order src N w) dst) N := by
  have key : ∀ k ≤ blocks N w,
      PassInv T order src N w ((List.range' 0 k).foldl (passStep T order src N w) dst)
        (min (k * 2 * w) N) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hd, by simp, fun i j x y hij hj => absurd hj (by simp)⟩
    | succ k ih =>
      intro hk
      have hlt := block_lt hw (Nat.lt_of_succ_le hk)
      have h := ih (by omega)
      rw [show min (k * 2 * w) N = k * 2 * w by omega] at h
      rw [List.range'_concat, List.foldl_append]
      simp only [Nat.zero_add, Nat.one_mul, List.foldl_cons, List.foldl_nil]
      exact passStep_inv hT order hN hw hsrc hlt h
  have := key _ (Nat.le_refl _)
  rwa [show min (blocks N w * 2 * w) N = N from Nat.min_eq_right (blocks_cover N w hw)] at this

/-- One iteration of the outer loop of `sortIds` on `(source, destination, width)`. -/
def sortStep (T : MonomialTable) (order : TermOrder) (N : Nat) (_ : Nat)
    (s : Array Nat × Array Nat × Nat) : Id (ForInStep (Array Nat × Array Nat × Nat)) :=
  if s.2.2 ≥ N then pure (ForInStep.done (s.1, s.2.1, s.2.2))
  else pure (ForInStep.yield
    ((List.range' 0 (blocks N s.2.2)).foldl (passStep T order s.1 N s.2.2) s.2.1, s.1, s.2.2 * 2))

/-- Result invariant of the outer loop started at `src`. -/
structure SortInv (T : MonomialTable) (order : TermOrder) (src : Array Nat) (N : Nat)
    (r : Array Nat × Array Nat × Nat) : Prop where
  size : r.1.size = N
  perm : r.1.toList ~ src.toList
  runs : Runs (descending T order) r.2.2 r.1 N
  wide : N ≤ r.2.2

theorem sort_loop {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder) (N : Nat) :
    ∀ (L : List Nat) (src dst : Array Nat) (t : Nat), src.size = N → dst.size = N →
      Runs (descending T order) (2 ^ t) src N → t + L.length = N.log2 + 1 →
      SortInv T order src N (forIn (m := Id) L (src, dst, 2 ^ t) (sortStep T order N)).run := by
  intro L
  induction L with
  | nil =>
    intro src dst t hs hd hr hl
    rw [List.forIn_nil]
    refine ⟨hs, List.Perm.refl _, hr, ?_⟩
    have := Nat.lt_log2_self (n := N)
    simp only [List.length_nil, Nat.add_zero] at hl
    rw [← hl] at this
    exact Nat.le_of_lt this
  | cons x L ih =>
    intro src dst t hs hd hr hl
    rw [List.forIn_cons]
    by_cases hw : 2 ^ t ≥ N
    · simp only [sortStep, hw, ite_true]
      exact ⟨hs, List.Perm.refl _, hr, hw⟩
    · simp only [sortStep, hw, ite_false]
      have hp := pass_inv hT order hs (Nat.two_pow_pos t) hr hd
      have hsz := hp.size
      have hperm := hp.perm
      rw [List.take_of_length_le (by simp [hsz]), List.take_of_length_le (by simp [hs])] at hperm
      have hruns := hp.runs
      rw [show 2 * 2 ^ t = 2 ^ (t + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at hruns
      have := ih _ src (t + 1) hsz hs hruns (by simp at hl; omega)
      rw [show 2 ^ t * 2 = 2 ^ (t + 1) from (Nat.pow_succ ..).symm]
      exact ⟨this.size, this.perm.trans hperm, this.runs, this.wide⟩

theorem sortIds_eq (T : MonomialTable) (order : TermOrder) (ids : Array Nat) :
    Computation.sortIds T order ids =
      (forIn (m := Id) (List.range' 0 (ids.size.log2 + 1)) (ids, Array.replicate ids.size 0, 2 ^ 0)
        (sortStep T order ids.size)).run.1 := by
  rw [Computation.sortIds, MonomialTable.sortDescending_eq]
  unfold MonomialTable.sortPortable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, Nat.pow_zero]
  rfl

theorem sortIds_inv {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (ids : Array Nat) :
    (Computation.sortIds T order ids).size = ids.size ∧
      (Computation.sortIds T order ids).toList ~ ids.toList ∧
      ∀ i j x y, i < j → j < ids.size → (Computation.sortIds T order ids)[i]? = some x →
        (Computation.sortIds T order ids)[j]? = some y → descending T order x y = true := by
  have h := sort_loop hT order ids.size (List.range' 0 (ids.size.log2 + 1)) ids
    (Array.replicate ids.size 0) 0 rfl (by simp) (fun i j x y hij hj _ _ hblk => by
      simp at hblk; omega) (by simp)
  rw [sortIds_eq]
  refine ⟨h.size, h.perm, fun i j x y hij hj hx hy => h.runs i j x y hij hj hx hy ?_⟩
  have hw := h.wide
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- `sortIds` returns a permutation of its input. -/
theorem sortIds_perm {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (ids : Array Nat) : (Computation.sortIds T order ids).toList ~ ids.toList :=
  (sortIds_inv hT order ids).2.1

/-- `sortIds` returns its input in non-increasing order. -/
theorem sortIds_sorted {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (ids : Array Nat) {i j : Nat} (hij : i < j) (hj : j < (Computation.sortIds T order ids).size) :
    T.compare order (Computation.sortIds T order ids)[j] (Computation.sortIds T order ids)[i] ≠
      .gt := by
  have h := sortIds_inv hT order ids
  have := h.2.2 i j _ _ hij (h.1 ▸ hj) (Array.getElem?_eq_getElem (by omega))
    (Array.getElem?_eq_getElem hj)
  simp only [descending, bne_iff_ne, ne_eq, compare_eq hT] at this ⊢
  rw [Std.OrientedCmp.eq_swap (cmp := order.cmp n)]
  intro hgt
  revert this hgt
  cases order.cmp n (vec T n (Computation.sortIds T order ids)[i])
    (vec T n (Computation.sortIds T order ids)[j]) <;> decide

/-- On identifiers with pairwise distinct exponent vectors, `sortIds` is strictly decreasing. -/
theorem sortIds_lt {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (ids : Array Nat) (hdist : (ids.toList.map (vec T n)).Nodup) {i j : Nat} (hij : i < j)
    (hj : j < (Computation.sortIds T order ids).size) :
    T.compare order (Computation.sortIds T order ids)[j] (Computation.sortIds T order ids)[i] =
      .lt := by
  have hgt := sortIds_sorted hT order ids hij hj
  have hnd : ((Computation.sortIds T order ids).toList.map (vec T n)).Nodup :=
    ((sortIds_perm hT order ids).map _).nodup_iff.mpr hdist
  have hne : T.compare order (Computation.sortIds T order ids)[j]
      (Computation.sortIds T order ids)[i] ≠ .eq := by
    rw [compare_eq hT, ne_eq, Std.LawfulEqCmp.compare_eq_iff_eq]
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := i) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using heq)
    omega
  revert hgt hne
  cases T.compare order (Computation.sortIds T order ids)[j] (Computation.sortIds T order ids)[i] <;>
    decide

theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

theorem run_get (s : Workspace) : (get : Computation Workspace).run.run s = (.ok s, s) := rfl

theorem run_set (s s' : Workspace) : (set s' : Computation PUnit).run.run s = (.ok (), s') := rfl

theorem run_pure {α : Type} (a : α) (s : Workspace) :
    (pure a : Computation α).run.run s = (.ok a, s) := rfl

theorem run_throw {α : Type} (e : ComputeError) (s : Workspace) :
    (throw e : Computation α).run.run s = (.error e, s) := rfl

theorem run_ite' {α : Type} (c : Prop) [Decidable c] (x y : Computation α) (s : Workspace) :
    (if c then x else y).run.run s = if c then x.run.run s else y.run.run s := by
  split <;> rfl

theorem spend_run (limits : Limits) (amount : Nat) (s : Workspace) :
    (Computation.spend limits amount).run.run s =
      if s.statistics.work + amount > limits.work then (.error (.exhausted .work), s)
      else (.ok (), { s with statistics.work := s.statistics.work + amount }) := by
  simp only [Computation.spend, run_bind, run_get, run_ite', run_throw, run_set]

theorem sort_run (context : Context) (limits : Limits) (ids : Array Nat) (s : Workspace) :
    (Computation.sort context limits ids).run.run s =
      if s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) > limits.work then
        (.error (.exhausted .work), s)
      else
        (.ok (Computation.sortIds s.table context.order ids),
          { s with statistics.work :=
              s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) }) := by
  simp only [Computation.sort, run_bind, run_get, spend_run]
  by_cases h : s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) >
      limits.work
  · simp only [h, ite_true]
  · simp only [h, ite_false]; rfl

theorem sortSupport_run (context : Context) (limits : Limits) (s : Workspace) :
    (Computation.sortSupport context limits).run.run s =
      if s.statistics.work + s.support.queue.size * (s.support.queue.size.log2 + 1) *
          (context.variables + 1) > limits.work then
        (.error (.exhausted .work), s)
      else
        (.ok (Computation.sortIds s.table context.order s.support.queue),
          { s with
            statistics.work := s.statistics.work + s.support.queue.size *
              (s.support.queue.size.log2 + 1) * (context.variables + 1)
            support := ⟨s.support.bits, Computation.sortIds s.table context.order s.support.queue⟩ }) := by
  simp only [Computation.sortSupport, run_bind, run_get, spend_run]
  by_cases h : s.statistics.work + s.support.queue.size * (s.support.queue.size.log2 + 1) *
      (context.variables + 1) > limits.work
  · simp only [h, ite_true]
  · simp only [h, ite_false]; rfl

theorem sort_ok {context : Context} {limits : Limits} {ids : Array Nat} {s s' : Workspace}
    {out : Array Nat} (h : (Computation.sort context limits ids).run.run s = (.ok out, s')) :
    out = Computation.sortIds s.table context.order ids ∧
      s' = { s with statistics.work :=
        s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) } := by
  rw [sort_run] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem sortSupport_ok {context : Context} {limits : Limits} {s s' : Workspace} {out : Array Nat}
    (h : (Computation.sortSupport context limits).run.run s = (.ok out, s')) :
    out = Computation.sortIds s.table context.order s.support.queue ∧
      s' = { s with
        statistics.work := s.statistics.work + s.support.queue.size *
          (s.support.queue.size.log2 + 1) * (context.variables + 1)
        support := ⟨s.support.bits, out⟩ } := by
  rw [sortSupport_run] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

end HexGroebnerTheory.Refines

public section

namespace HexGroebnerTheory.Refines
open Hex Hex.Groebner

/-- Arena identifiers without repetition have pairwise distinct exponent vectors, the
hypothesis of the strict sorting theorems. -/
theorem nodup_vec {T : MonomialTable} {n : Nat} (hT : Coherent T n) {ids : Array Nat}
    (hids : ∀ id ∈ ids.toList, id < T.count) (hnd : ids.toList.Nodup) :
    (ids.toList.map (vec T n)).Nodup :=
  hnd.map_on fun a ha b hb h => hT.injective a (hids a ha) b (hids b hb) h

/-- `Computation.sort` succeeds whenever its comparison reservation fits the work allowance. -/
theorem sort_succeeds (context : Context) (limits : Limits) (ids : Array Nat) (s : Workspace)
    (h : s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) ≤
      limits.work) :
    ∃ out s', (Computation.sort context limits ids).run.run s = (.ok out, s') := by
  rw [sort_run]
  simp only [show ¬ _ > limits.work from Nat.not_lt.mpr h, ite_false]
  exact ⟨_, _, rfl⟩

/-- `Computation.sortSupport` succeeds whenever its comparison reservation fits the work
allowance. -/
theorem sortSupport_succeeds (context : Context) (limits : Limits) (s : Workspace)
    (h : s.statistics.work + s.support.queue.size * (s.support.queue.size.log2 + 1) *
      (context.variables + 1) ≤ limits.work) :
    ∃ out s', (Computation.sortSupport context limits).run.run s = (.ok out, s') := by
  rw [sortSupport_run]
  simp only [show ¬ _ > limits.work from Nat.not_lt.mpr h, ite_false]
  exact ⟨_, _, rfl⟩

/-- A successful `Computation.sort` leaves the table, support scratch and every statistic
except work unchanged, and charges exactly its comparison reservation. -/
theorem sort_state {context : Context} {limits : Limits} {ids : Array Nat} {s s' : Workspace}
    {out : Array Nat} (h : (Computation.sort context limits ids).run.run s = (.ok out, s')) :
    s' = { s with statistics.work :=
      s.statistics.work + ids.size * (ids.size.log2 + 1) * (context.variables + 1) } :=
  (sort_ok h).2

/-- A successful `Computation.sort` returns a permutation of its input. -/
theorem sort_perm {context : Context} {limits : Limits} {ids : Array Nat} {s s' : Workspace}
    {out : Array Nat} {n : Nat} (hT : Coherent s.table n)
    (h : (Computation.sort context limits ids).run.run s = (.ok out, s')) :
    out.toList.Perm ids.toList := by
  rw [(sort_ok h).1]; exact sortIds_perm hT _ ids

/-- A successful `Computation.sort` returns its input in non-increasing context order. -/
theorem sort_sorted {context : Context} {limits : Limits} {ids : Array Nat} {s s' : Workspace}
    {out : Array Nat} {n : Nat} (hT : Coherent s.table n)
    (h : (Computation.sort context limits ids).run.run s = (.ok out, s')) {i j : Nat}
    (hij : i < j) (hj : j < out.size) : s.table.compare context.order out[j] out[i] ≠ .gt := by
  obtain ⟨rfl, -⟩ := sort_ok h; exact sortIds_sorted hT _ ids hij hj

/-- On identifiers with pairwise distinct exponent vectors, a successful
`Computation.sort` is strictly decreasing in the transported context order. -/
theorem sort_decreasing {context : Context} {limits : Limits} {ids : Array Nat}
    {s s' : Workspace} {out : Array Nat} (hT : Coherent s.table context.variables)
    (h : (Computation.sort context limits ids).run.run s = (.ok out, s'))
    (hdist : (ids.toList.map (vec s.table context.variables)).Nodup) {i j : Nat} (hij : i < j)
    (hj : j < out.size) :
    (order context).toSyn (mono s.table context.variables out[j]) <
      (order context).toSyn (mono s.table context.variables out[i]) := by
  obtain ⟨rfl, -⟩ := sort_ok h
  exact (compare_lt hT _ _).mp (sortIds_lt hT _ ids hdist hij hj)

/-- A successful `Computation.sortSupport` leaves the table, the support bitmap and every
statistic except work unchanged, charges exactly its comparison reservation, and stores its
result as the support queue. -/
theorem sortSupport_state {context : Context} {limits : Limits} {s s' : Workspace}
    {out : Array Nat} (h : (Computation.sortSupport context limits).run.run s = (.ok out, s')) :
    s'.table = s.table ∧
      s'.statistics = { s.statistics with work := s.statistics.work + s.support.queue.size *
        (s.support.queue.size.log2 + 1) * (context.variables + 1) } ∧
      s'.support.bits = s.support.bits ∧ s'.support.queue = out := by
  rw [(sortSupport_ok h).2]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A successful `Computation.sortSupport` returns a permutation of the support queue. -/
theorem sortSupport_perm {context : Context} {limits : Limits} {s s' : Workspace}
    {out : Array Nat} {n : Nat} (hT : Coherent s.table n)
    (h : (Computation.sortSupport context limits).run.run s = (.ok out, s')) :
    out.toList.Perm s.support.queue.toList := by
  rw [(sortSupport_ok h).1]; exact sortIds_perm hT _ _

/-- A successful `Computation.sortSupport` returns the support queue in non-increasing
context order. -/
theorem sortSupport_sorted {context : Context} {limits : Limits} {s s' : Workspace}
    {out : Array Nat} {n : Nat} (hT : Coherent s.table n)
    (h : (Computation.sortSupport context limits).run.run s = (.ok out, s')) {i j : Nat}
    (hij : i < j) (hj : j < out.size) : s.table.compare context.order out[j] out[i] ≠ .gt := by
  obtain ⟨rfl, -⟩ := sortSupport_ok h; exact sortIds_sorted hT _ _ hij hj

/-- On a support queue with pairwise distinct exponent vectors, a successful
`Computation.sortSupport` is strictly decreasing in the transported context order. -/
theorem sortSupport_decreasing {context : Context} {limits : Limits} {s s' : Workspace}
    {out : Array Nat} (hT : Coherent s.table context.variables)
    (h : (Computation.sortSupport context limits).run.run s = (.ok out, s'))
    (hdist : (s.support.queue.toList.map (vec s.table context.variables)).Nodup) {i j : Nat}
    (hij : i < j) (hj : j < out.size) :
    (order context).toSyn (mono s.table context.variables out[j]) <
      (order context).toSyn (mono s.table context.variables out[i]) := by
  obtain ⟨rfl, -⟩ := sortSupport_ok h
  exact (compare_lt hT _ _).mp (sortIds_lt hT _ _ hdist hij hj)

/-- info: 'HexGroebnerTheory.Refines.sort_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_state

/-- info: 'HexGroebnerTheory.Refines.sort_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_succeeds

/-- info: 'HexGroebnerTheory.Refines.nodup_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodup_vec

/-- info: 'HexGroebnerTheory.Refines.sort_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_perm

/-- info: 'HexGroebnerTheory.Refines.sort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_sorted

/-- info: 'HexGroebnerTheory.Refines.sort_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_decreasing

/-- info: 'HexGroebnerTheory.Refines.sortSupport_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortSupport_state

/-- info: 'HexGroebnerTheory.Refines.sortSupport_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortSupport_perm

/-- info: 'HexGroebnerTheory.Refines.sortSupport_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortSupport_sorted

/-- info: 'HexGroebnerTheory.Refines.sortSupport_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortSupport_decreasing

end HexGroebnerTheory.Refines
