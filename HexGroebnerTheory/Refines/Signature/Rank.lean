/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Refines.Signature.Order
public import HexGroebner.Signature.Basic
import all HexGroebner.Signature.Basic

@[expose] public section

/-! Ratio ranks of the labelled basis (`Hex.Groebner.Signature.State.rankNewest`).

Elements compare by ratio as their ranks: `RankOk cmp n rank classes` says
that `rank[a] < rank[b]` exactly when `cmp a b = .lt` for `a, b < n`, and that
`classes` lists `[0, n)` in non-decreasing order of `cmp`. For a comparator
that is a total preorder on `[0, n]` (`TotalPreorder`), ranking the newest
element `n` preserves the invariant (`rankNewest_spec`): the binary search
ends within its iteration cap at an equal class or at the partition point,
a new class between two ranks at distance at least two takes their midpoint,
and otherwise every class is renumbered with equal gaps. -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature Queue

/-- `cmp` is a total preorder on `[0, n)`: `.gt` is the reverse of `.lt`, and
`cmp a b ≠ .gt` is transitive. -/
structure TotalPreorder (cmp : Nat → Nat → Ordering) (n : Nat) : Prop where
  swap : ∀ a < n, ∀ b < n, cmp a b = .gt ↔ cmp b a = .lt
  trans : ∀ a < n, ∀ b < n, ∀ c < n, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt

namespace TotalPreorder

variable {cmp : Nat → Nat → Ordering} {n : Nat}

theorem mono (h : TotalPreorder cmp n) {m : Nat} (hm : m ≤ n) : TotalPreorder cmp m :=
  ⟨fun a ha b hb => h.swap a (by omega) b (by omega),
   fun a ha b hb c hc => h.trans a (by omega) b (by omega) c (by omega)⟩

theorem lt_iff_gt (h : TotalPreorder cmp n) {a b : Nat} (ha : a < n) (hb : b < n) :
    cmp a b = .lt ↔ cmp b a = .gt :=
  (h.swap b hb a ha).symm

theorem refl (h : TotalPreorder cmp n) {a : Nat} (ha : a < n) : cmp a a = .eq := by
  have := h.swap a ha a ha
  cases hc : cmp a a <;> simp_all

theorem eq_symm (h : TotalPreorder cmp n) {a b : Nat} (ha : a < n) (hb : b < n)
    (e : cmp a b = .eq) : cmp b a = .eq := by
  have h1 := h.swap a ha b hb
  have h2 := h.swap b hb a ha
  cases hc : cmp b a <;> simp_all

theorem le_total (h : TotalPreorder cmp n) {a b : Nat} (ha : a < n) (hb : b < n) :
    cmp a b ≠ .gt ∨ cmp b a ≠ .gt := by
  by_cases e : cmp a b = .gt
  · right; rw [(h.swap a ha b hb).1 e]; decide
  · exact .inl e

theorem lt_of_lt_of_le (h : TotalPreorder cmp n) {a b c : Nat} (ha : a < n) (hb : b < n)
    (hc : c < n) (hab : cmp a b = .lt) (hbc : cmp b c ≠ .gt) : cmp a c = .lt := by
  have hac := h.trans a ha b hb c hc (by rw [hab]; decide) hbc
  cases e : cmp a c
  · rfl
  · exfalso
    have hca := h.eq_symm ha hc e
    have hba := h.trans b hb c hc a ha hbc (by rw [hca]; decide)
    exact hba ((h.lt_iff_gt ha hb).1 hab)
  · exact absurd e hac

theorem lt_of_le_of_lt (h : TotalPreorder cmp n) {a b c : Nat} (ha : a < n) (hb : b < n)
    (hc : c < n) (hab : cmp a b ≠ .gt) (hbc : cmp b c = .lt) : cmp a c = .lt := by
  have hac := h.trans a ha b hb c hc hab (by rw [hbc]; decide)
  cases e : cmp a c
  · rfl
  · exfalso
    have hca := h.eq_symm ha hc e
    have hcb := h.trans c hc a ha b hb (by rw [hca]; decide) hab
    exact hcb ((h.lt_iff_gt hb hc).1 hbc)
  · exact absurd e hac

theorem eq_trans (h : TotalPreorder cmp n) {a b c : Nat} (ha : a < n) (hb : b < n)
    (hc : c < n) (hab : cmp a b = .eq) (hbc : cmp b c = .eq) : cmp a c = .eq := by
  have hac := h.trans a ha b hb c hc (by rw [hab]; decide) (by rw [hbc]; decide)
  have hca := h.trans c hc b hb a ha (by rw [h.eq_symm hb hc hbc]; decide)
    (by rw [h.eq_symm ha hb hab]; decide)
  cases e : cmp a c
  · exact absurd ((h.lt_iff_gt ha hc).1 e) hca
  · rfl
  · exact absurd e hac

/-- If `a` is strictly below `b`, then `b` is not at most `a`. -/
theorem not_le_of_lt (h : TotalPreorder cmp n) {a b : Nat} (ha : a < n) (hb : b < n)
    (hab : cmp a b = .lt) : ¬ cmp b a ≠ .gt :=
  fun hba => hba ((h.lt_iff_gt ha hb).1 hab)

end TotalPreorder

/-- Ranks and ratio classes of `n` elements: `rank[a] < rank[b]` exactly when
`a` has strictly smaller ratio than `b`, and `classes` lists every element in
non-decreasing ratio order. -/
structure RankOk (cmp : Nat → Nat → Ordering) (n : Nat) (rank classes : Array Nat) : Prop where
  size : rank.size = n
  perm : classes.toList.Perm (List.range n)
  sorted : classes.toList.Pairwise fun a b => cmp a b ≠ .gt
  lt : ∀ a < n, ∀ b < n, rank[a]! < rank[b]! ↔ cmp a b = .lt

namespace RankOk

variable {cmp : Nat → Nat → Ordering} {n : Nat} {rank classes : Array Nat}

theorem le_iff (hc : TotalPreorder cmp n) (hr : RankOk cmp n rank classes) {a b : Nat}
    (ha : a < n) (hb : b < n) : rank[a]! ≤ rank[b]! ↔ cmp a b ≠ .gt := by
  rw [← Nat.not_lt, hr.lt b hb a ha, ← hc.swap a ha b hb]

/-- Equal ranks are equal ratios. -/
theorem eq_iff (hc : TotalPreorder cmp n) (hr : RankOk cmp n rank classes) {a b : Nat}
    (ha : a < n) (hb : b < n) : rank[a]! = rank[b]! ↔ cmp a b = .eq := by
  have h1 := hr.le_iff hc ha hb
  have h2 := hr.le_iff hc hb ha
  have h3 := hc.swap a ha b hb
  constructor
  · intro e
    have x := h1.1 (by omega)
    have y := h2.1 (by omega)
    cases hab : cmp a b
    · exact absurd ((hc.lt_iff_gt ha hb).1 hab) y
    · rfl
    · exact absurd hab x
  · intro e
    have x := h1.2 (by rw [e]; decide)
    have y := h2.2 (by rw [hc.eq_symm ha hb e]; decide)
    omega

theorem mem_lt (hr : RankOk cmp n rank classes) {a : Nat} (h : a ∈ classes.toList) : a < n :=
  List.mem_range.1 (hr.perm.subset h)

theorem getElem_lt (hr : RankOk cmp n rank classes) {j : Nat} (hj : j < classes.toList.length) :
    classes.toList[j] < n :=
  hr.mem_lt (List.getElem_mem hj)

theorem length (hr : RankOk cmp n rank classes) : classes.toList.length = n := by
  simpa using hr.perm.length_eq

theorem exists_getElem (hr : RankOk cmp n rank classes) {a : Nat} (ha : a < n) :
    ∃ j, ∃ hj : j < classes.toList.length, classes.toList[j] = a :=
  List.getElem_of_mem (hr.perm.symm.subset (List.mem_range.2 ha))

theorem le_of_le (hc : TotalPreorder cmp n) (hr : RankOk cmp n rank classes) {i j : Nat}
    (hi : i < classes.toList.length)
    (hj : j < classes.toList.length) (hij : i ≤ j) :
    cmp classes.toList[i] classes.toList[j] ≠ .gt := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact List.pairwise_iff_getElem.1 hr.sorted i j hi hj h
  · rw [hc.refl (hr.getElem_lt hi)]; decide

end RankOk


namespace Rank

variable {cmp : Nat → Nat → Ordering} {N : Nat}

private theorem eq_of_le_of_not_lt {o : Ordering} (h : o ≠ .gt) (h' : o ≠ .lt) : o = .eq := by
  cases o <;> simp_all

/-- Along a sorted list, values that step up exactly at the strict steps compare as the
elements. -/
theorem steps (hc : TotalPreorder cmp N) {l : List Nat} (hl : ∀ x ∈ l, x < N)
    (hs : l.Pairwise fun a b => cmp a b ≠ .gt) {v : Nat → Nat}
    (hstep : ∀ i (h : i + 1 < l.length),
      v l[i] ≤ v l[i + 1] ∧ (v l[i] < v l[i + 1] ↔ cmp l[i] l[i + 1] = .lt)) :
    ∀ j (hj : j < l.length) i (hij : i ≤ j),
      v l[i] ≤ v l[j] ∧ (v l[i] < v l[j] ↔ cmp l[i] l[j] = .lt) := by
  have mem : ∀ i (h : i < l.length), l[i] < N := fun i h => hl _ (List.getElem_mem h)
  have le : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → cmp l[i] l[j] ≠ .gt := by
    intro i j hi hj hij
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    · exact List.pairwise_iff_getElem.1 hs i j hi hj h
    · rw [hc.refl (mem i hi)]; decide
  intro j
  induction j with
  | zero =>
    intro hj i hij
    obtain rfl : i = 0 := by omega
    exact ⟨Nat.le_refl _, by simp [hc.refl (mem 0 hj)]⟩
  | succ j ih =>
    intro hj i hij
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · obtain ⟨a1, a2⟩ := ih (by omega) i (by omega)
      obtain ⟨b1, b2⟩ := hstep j hj
      have hi := mem i (by omega)
      have hj' := mem j (by omega)
      have hj1 := mem (j + 1) hj
      refine ⟨a1.trans b1, ⟨fun hv => ?_, fun hcmp => ?_⟩⟩
      · by_cases h1 : v l[i] < v l[j]
        · exact hc.lt_of_lt_of_le hi hj' hj1 (a2.1 h1) (le j (j + 1) _ _ (by omega))
        · exact hc.lt_of_le_of_lt hi hj' hj1 (le i j _ _ (by omega)) (b2.1 (by omega))
      · by_cases h1 : cmp l[i] l[j] = .lt
        · have := a2.2 h1; omega
        · have he : cmp l[i] l[j] = .eq := eq_of_le_of_not_lt (le i j _ _ (by omega)) h1
          have hs' : cmp l[j] l[j + 1] = .lt := by
            by_contra hne
            have he' := eq_of_le_of_not_lt (le j (j + 1) _ _ (by omega)) hne
            rw [hc.eq_trans hi hj' hj1 he he'] at hcmp
            exact absurd hcmp (by decide)
          have := b2.2 hs'; omega
    · exact ⟨Nat.le_refl _, by simp [hc.refl (mem _ hj)]⟩

/-- Inserting `x` at a position separating the elements below it from those above it
keeps a list sorted. -/
theorem insert_sorted {R : Nat → Nat → Prop} {l : List Nat} {p x : Nat} (hp : p ≤ l.length)
    (hl : l.Pairwise R) (hb : ∀ j (h : j < l.length), j < p → R l[j] x)
    (ha : ∀ j (h : j < l.length), p ≤ j → R x l[j]) : (l.insertIdx p x).Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlen := List.length_insertIdx_of_le_length hp x
  rw [List.getElem_insertIdx, List.getElem_insertIdx]
  have sorted := List.pairwise_iff_getElem.1 hl
  split <;> split <;> (try split) <;> (try split) <;> first
    | omega
    | exact sorted _ _ _ _ (by omega)
    | exact hb _ _ (by omega)
    | exact ha _ _ (by omega)

private theorem push_lt {xs : Array Nat} {r a : Nat} (h : a < xs.size) :
    (xs.push r)[a]! = xs[a]! := by
  rw [getElem!_pos (xs.push r) a (by simp; omega), getElem!_pos xs a h, Array.getElem_push_lt]

private theorem push_eq {xs : Array Nat} {r a : Nat} (h : a = xs.size) : (xs.push r)[a]! = r := by
  subst h
  rw [getElem!_pos (xs.push r) xs.size (by simp), Array.getElem_push_eq]

private theorem toList_insert {xs : Array Nat} {p x : Nat} :
    (xs.insertIdxIfInBounds p x).toList = xs.toList.insertIdx p x := by
  rcases xs with ⟨l⟩
  simp only [List.insertIdxIfInBounds_toArray]

private theorem perm_insert {l : List Nat} {p n : Nat} (hp : p ≤ l.length)
    (hl : l.Perm (List.range n)) : (l.insertIdx p n).Perm (List.range (n + 1)) := by
  rw [List.range_succ]
  exact (List.perm_insertIdx n l hp).trans
    ((hl.cons n).trans (List.perm_append_comm (l₁ := [n])))

end Rank

namespace RankOk
open Rank

variable {cmp : Nat → Nat → Ordering} {n : Nat} {rank classes : Array Nat}

/-- Inserting the element `n` into the classes at a position separating the classes
below it from those above it, with a rank `r` that compares with every old rank as
`n` compares with that element. -/
theorem push
    (hc : TotalPreorder cmp (n + 1)) (hr : RankOk cmp n rank classes) {p r : Nat}
    (hp : p ≤ classes.size)
    (hb : ∀ j (h : j < classes.size), j < p → cmp classes[j] n ≠ .gt)
    (ha : ∀ j (h : j < classes.size), p ≤ j → cmp n classes[j] ≠ .gt)
    (hrb : ∀ a < n, rank[a]! < r ↔ cmp a n = .lt)
    (hra : ∀ a < n, r < rank[a]! ↔ cmp n a = .lt) :
    RankOk cmp (n + 1) (rank.push r) (classes.insertIdxIfInBounds p n) := by
  have hp' : p ≤ classes.toList.length := by simpa using hp
  refine ⟨by simp [hr.size], ?_, ?_, ?_⟩
  · rw [toList_insert]
    exact perm_insert hp' hr.perm
  · rw [toList_insert]
    exact insert_sorted hp' hr.sorted (fun j h hj => by simpa using hb j (by simpa using h) hj)
      (fun j h hj => by simpa using ha j (by simpa using h) hj)
  · intro a ha' b hb'
    have hs := hr.size
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha') with ha'' | ha'' <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb') with hb'' | hb''
    · rw [push_lt (by omega), push_lt (by omega)]
      exact hr.lt a ha'' b hb''
    · rw [push_lt (by omega), push_eq (by omega), hb'']
      exact hrb a ha''
    · rw [push_lt (a := b) (by omega), push_eq (a := a) (by omega), ha'']
      exact hra b hb''
    · rw [push_eq (by omega), push_eq (by omega), ha'', hb'', hc.refl (by omega)]
      simp

/-- Ranks that step up along sorted classes exactly at the strict steps. -/
theorem of_steps {N : Nat}
    (hc : TotalPreorder cmp N) (hsize : rank.size = N)
    (hperm : classes.toList.Perm (List.range N))
    (hs : classes.toList.Pairwise fun a b => cmp a b ≠ .gt)
    (hstep : ∀ i (h : i + 1 < classes.toList.length),
      rank[classes.toList[i]]! ≤ rank[classes.toList[i + 1]]! ∧
        (rank[classes.toList[i]]! < rank[classes.toList[i + 1]]! ↔
          cmp classes.toList[i] classes.toList[i + 1] = .lt)) :
    RankOk cmp N rank classes := by
  have hl : ∀ x ∈ classes.toList, x < N := fun x h => List.mem_range.1 (hperm.subset h)
  have st := steps hc hl hs (v := fun x => rank[x]!) hstep
  refine ⟨hsize, hperm, hs, fun a ha b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hperm.symm.subset (List.mem_range.2 ha))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm.symm.subset (List.mem_range.2 hb))
  rcases Nat.le_total i j with hij | hji
  · exact (st j hj i hij).2
  · have h1 := (st i hi j hji).1
    have h2 : cmp classes.toList[j] classes.toList[i] ≠ .gt := by
      rcases Nat.lt_or_eq_of_le hji with h | h
      · exact List.pairwise_iff_getElem.1 hs j i hj hi h
      · subst h; rw [hc.refl (hl _ (List.getElem_mem hi))]; decide
    constructor
    · intro h; omega
    · intro h; exact absurd ((hc.lt_iff_gt (hl _ (List.getElem_mem hi))
        (hl _ (List.getElem_mem hj))).1 h) h2

end RankOk

namespace Rank

/-- The binary search for `x` in the sorted classes `c` after `k` iterations, from state
`(lo, hi, equal)`: an equal class was found, or every class below `lo` is strictly below
`x`, every class from `hi` on is strictly above it, and the window has at most
`c.size / 2^k` entries unless it is empty. -/
def Search (cmp : Nat → Nat → Ordering) (c : Array Nat) (x k : Nat) : Nat × Nat × Option Nat → Prop
  | (_, hi, some m) => hi ≤ c.size ∧ ∃ h : m < c.size, cmp x c[m] = .eq
  | (lo, hi, none) => lo ≤ hi ∧ hi ≤ c.size ∧ (∀ j (h : j < c.size), j < lo → cmp c[j] x = .lt) ∧
      (∀ j (h : j < c.size), hi ≤ j → cmp x c[j] = .lt) ∧ (hi - lo ≤ c.size / 2 ^ k ∨ hi ≤ lo)

private theorem halve {lo hi N k : Nat} (h : hi - lo ≤ N / 2 ^ k) :
    (hi - lo) / 2 ≤ N / 2 ^ (k + 1) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right h

private theorem index_split {K : Nat} {pref suff : List Nat} {x : Nat}
    (h : List.range' 0 K = pref ++ x :: suff) : x = pref.length ∧ pref.length < K := by
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hx := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hx
  rw [List.getElem?_range' (by omega)] at hx
  simp only [Option.some.injEq] at hx
  omega

/-- The rank the renumbering loop gives the class at position `j`. -/
private def acc (cmp : Nat → Nat → Ordering) (c : Array Nat) : Nat → Nat
  | 0 => State.gap
  | j + 1 => if (cmp c[j + 1]! c[j]! != .eq) = true then acc cmp c j + State.gap else acc cmp c j

private theorem gap_pos : 0 < State.gap := by decide

end Rank

open Rank in
/-- Ranking the newest element `n` of a basis of `n + 1` elements preserves `RankOk`
for a ratio comparator that is a total preorder on `[0, n]`. Only `rank` and
`classes` change, and the workspace changes only in its work counter. -/
theorem rankNewest_spec {context : Context} {limits : Limits} {state state' : State}
    {s s' : Workspace} {n : Nat} (hn : state.basis.size = n + 1)
    (hc : TotalPreorder (state.ratio s.table context.order) (n + 1))
    (hr : RankOk (state.ratio s.table context.order) n state.rank state.classes)
    (h : (state.rankNewest context limits).run.run s = (.ok state', s')) :
    RankOk (state.ratio s.table context.order) (n + 1) state'.rank state'.classes ∧
      state' = { state with rank := state'.rank, classes := state'.classes } ∧ WorkOnly s s' := by
  unfold State.rankNewest at h
  simp only [hn, Nat.add_sub_cancel, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, b, t, hloop, h⟩ := h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hloop
  have hlen := hr.length
  simp only [Array.length_toList] at hlen
  have hmem : ∀ j (h : j < state.classes.size), state.classes[j] < n := fun j h => by
    exact hr.getElem_lt (j := j) (by simpa using h)
  have hle : ∀ i j (hi : i < state.classes.size) (hj : j < state.classes.size), i ≤ j →
      State.ratio s.table context.order state state.classes[i] state.classes[j] ≠ .gt :=
    fun i j hi hj hij => by
      exact hr.le_of_le (hc.mono (Nat.le_succ n)) (by simpa using hi) (by simpa using hj) hij
  have inv := forIn_inv (fun pref b t => WorkOnly s t ∧
      Search (State.ratio s.table context.order state) state.classes n pref.length b) ?_
    ⟨WorkOnly.refl s, show Search _ state.classes n 0 (0, state.classes.size, none) from
      ⟨Nat.zero_le _, Nat.le_refl _, fun j _ hj => absurd hj (Nat.not_lt_zero _),
        fun j h hj => absurd h (by omega), .inl (by simp)⟩⟩ hloop
  rotate_left
  · rintro pref x suff - ⟨lo, hi, eq⟩ t₀ r t₁ ⟨hw, hS⟩ hbody
    simp only at hbody
    split at hbody
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨hw, ?_⟩
      cases eq with
      | some m => exact hS
      | none =>
        obtain ⟨h1, h2, h3, h4, -⟩ := hS
        exact ⟨h1, h2, h3, h4, .inr (by omega)⟩
    · rename_i hlt
      simp only [bind_ok] at hbody
      obtain ⟨_, t₂, hsp, hbody⟩ := hbody
      have hw' := hw.trans (spend_workOnly hsp).1
      have hhi : hi ≤ state.classes.size := by
        cases eq with
        | some m => exact hS.1
        | none => exact hS.2.1
      have hmid : (lo + hi) / 2 < state.classes.size := by omega
      rw [getElem!_pos state.classes _ hmid] at hbody
      split at hbody <;> rename_i heq <;> simp only [pure_ok] at hbody <;>
        obtain ⟨rfl, rfl⟩ := hbody <;> refine ⟨hw', ?_⟩
      · cases eq with
        | some m => exact ⟨hS.1, hmid, heq⟩
        | none => exact ⟨hS.2.1, hmid, heq⟩
      · cases eq with
        | some m => exact ⟨hS.1, hS.2⟩
        | none =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hS
          have hlt' := (hc.swap n (by omega) _ (by have := hmem _ hmid; omega)).1 heq
          refine ⟨by omega, h2, fun j hj hjl => ?_, h4, .inl ?_⟩
          · exact hc.lt_of_le_of_lt (by have := hmem j hj; omega)
              (by have := hmem _ hmid; omega) (by omega) (hle j _ hj hmid (by omega)) hlt'
          · simp only [List.length_append, List.length_singleton]
            rcases h5 with h5 | h5
            · have := halve h5; omega
            · omega
      · cases eq with
        | some m => exact ⟨by omega, hS.2⟩
        | none =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hS
          refine ⟨by omega, by omega, h3, fun j hj hjl => ?_, .inl ?_⟩
          · exact hc.lt_of_lt_of_le (by omega) (by have := hmem _ hmid; omega)
              (by have := hmem j hj; omega) heq (hle _ j hmid hj hjl)
          · simp only [List.length_append, List.length_singleton]
            rcases h5 with h5 | h5
            · have := halve h5; omega
            · omega
  obtain ⟨hw, hS⟩ := inv
  obtain ⟨_, t₃, hsp, h⟩ := h
  have hw₃ := hw.trans (spend_workOnly hsp).1
  have hc' := hc.mono (Nat.le_succ n)
  have pos : ∀ a < n, ∃ j, ∃ hj : j < state.classes.size, state.classes[j] = a := fun a ha => by
    obtain ⟨j, hj, e⟩ := hr.exists_getElem ha
    exact ⟨j, by simpa using hj, e⟩
  obtain ⟨lo, hi, eq⟩ := b
  simp only [List.length_range'] at hS
  cases eq with
  | some m =>
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hm, hme⟩ := hS
    refine ⟨?_, rfl, hw₃⟩
    rw [getElem!_pos state.classes m hm]
    have hcm := hmem m hm
    have hme' := hc.eq_symm (by omega) (by omega) hme
    refine RankOk.push hc hr (by omega) (fun j hj hjm => ?_) (fun j hj hjm => ?_)
      (fun a ha => ?_) (fun a ha => ?_)
    · exact hc.trans _ (by have := hmem j hj; omega) _ (by omega) _ (by omega)
        (hle j m hj hm (by omega)) (by rw [hme']; decide)
    · exact hc.trans _ (by omega) _ (by omega) _ (by have := hmem j hj; omega)
        (by rw [hme]; decide) (hle m j hm hj hjm)
    · rw [hr.lt a ha _ hcm]
      exact ⟨fun h => hc.lt_of_lt_of_le (by omega) (by omega) (by omega) h (by rw [hme']; decide),
        fun h => hc.lt_of_lt_of_le (by omega) (by omega) (by omega) h (by rw [hme]; decide)⟩
    · rw [hr.lt _ hcm a ha]
      exact ⟨fun h => hc.lt_of_le_of_lt (by omega) (by omega) (by omega) (by rw [hme]; decide) h,
        fun h => hc.lt_of_le_of_lt (by omega) (by omega) (by omega) (by rw [hme']; decide) h⟩
  | none =>
    obtain ⟨h1, h2, hL, hG, h5⟩ := hS
    have h0 : state.classes.size / 2 ^ (state.classes.size.log2 + 2) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hlohi : hi = lo := by omega
    subst hlohi
    simp only at h
    have side : ∀ a < n, (∃ j, ∃ hj : j < state.classes.size, j < hi ∧ state.classes[j] = a) ∨
        (∃ j, ∃ hj : j < state.classes.size, hi ≤ j ∧ state.classes[j] = a) := fun a ha => by
      obtain ⟨j, hj, rfl⟩ := pos a ha
      by_cases hjl : j < hi
      · exact .inl ⟨j, hj, hjl, rfl⟩
      · exact .inr ⟨j, hj, by omega, rfl⟩
    have below : ∀ a < n, State.ratio s.table context.order state a n = .lt →
        ∃ hpos : 0 < hi, state.rank[a]! ≤ state.rank[state.classes[hi - 1]'(by omega)]! := by
      intro a ha hlt
      rcases side a ha with ⟨j, hj, hjl, rfl⟩ | ⟨j, hj, hjl, rfl⟩
      · exact ⟨by omega, (hr.le_iff hc' (hmem j hj) (hmem _ _)).2 (hle j _ hj _ (by omega))⟩
      · exact absurd ((hc.lt_iff_gt (by omega) (by have := hmem j hj; omega)).1 (hG j hj hjl))
          (by rw [hlt]; decide)
    have above : ∀ a < n, State.ratio s.table context.order state n a = .lt →
        ∃ hlt : hi < state.classes.size, state.rank[state.classes[hi]'hlt]! ≤ state.rank[a]! := by
      intro a ha hlt
      rcases side a ha with ⟨j, hj, hjl, rfl⟩ | ⟨j, hj, hjl, rfl⟩
      · exact absurd ((hc.lt_iff_gt (by have := hmem j hj; omega) (by omega)).1 (hL j hj hjl))
          (by rw [hlt]; decide)
      · exact ⟨by omega, (hr.le_iff hc' (hmem _ _) (hmem j hj)).2 (hle _ j _ hj hjl)⟩
    have split : ∀ a < n, State.ratio s.table context.order state a n = .lt ∨
        State.ratio s.table context.order state n a = .lt := fun a ha => by
      rcases side a ha with ⟨j, hj, hjl, rfl⟩ | ⟨j, hj, hjl, rfl⟩
      · exact .inl (hL j hj hjl)
      · exact .inr (hG j hj hjl)
    have hb : ∀ j (h : j < state.classes.size), j < hi →
        State.ratio s.table context.order state state.classes[j] n ≠ .gt :=
      fun j h hj => by rw [hL j h hj]; decide
    have ha : ∀ j (h : j < state.classes.size), hi ≤ j →
        State.ratio s.table context.order state n state.classes[j] ≠ .gt :=
      fun j h hj => by rw [hG j h hj]; decide
    generalize hB : (if hi > 0 then state.rank[state.classes[hi - 1]!]! else 0) = B at h
    generalize hA : (if hi < state.classes.size then state.rank[state.classes[hi]!]!
      else B + 2 * State.gap) = A at h
    have hBa : ∀ a < n, State.ratio s.table context.order state a n = .lt → state.rank[a]! ≤ B := by
      intro a ha' hlt
      obtain ⟨hpos, hle'⟩ := below a ha' hlt
      rw [← hB]
      simpa only [gt_iff_lt, hpos, ↓reduceIte, getElem!_pos state.classes (hi - 1) (by omega)]
        using hle'
    have hAa : ∀ a < n, State.ratio s.table context.order state n a = .lt → A ≤ state.rank[a]! := by
      intro a ha' hlt
      obtain ⟨hlt', hle'⟩ := above a ha' hlt
      rw [← hA]
      simpa only [hlt', ↓reduceIte, getElem!_pos state.classes hi hlt'] using hle'
    split at h
    · rename_i hgap
      simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl, hw₃⟩
      refine RankOk.push hc hr (by omega) hb ha (fun a ha' => ?_) (fun a ha' => ?_)
      · constructor
        · intro hlt
          rcases split a ha' with e | e
          · exact e
          · have := hAa a ha' e; omega
        · intro e; have := hBa a ha' e; omega
      · constructor
        · intro hlt
          rcases split a ha' with e | e
          · have := hBa a ha' e; omega
          · exact e
        · intro e; have := hAa a ha' e; omega
    · simp only [bind_ok] at h
      obtain ⟨_, t₄, hsp₄, b, t₅, hloop₂, h⟩ := h
      simp only [pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw₄ := hw₃.trans (spend_workOnly hsp₄).1
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hloop₂
      generalize hC : state.classes.insertIdxIfInBounds hi n = C at hloop₂ ⊢
      have hCl : C.toList = state.classes.toList.insertIdx hi n := by rw [← hC, toList_insert]
      have hpl : hi ≤ state.classes.toList.length := by simpa using h2
      have hCperm : C.toList.Perm (List.range (n + 1)) := hCl ▸ perm_insert hpl hr.perm
      have hCsorted : C.toList.Pairwise fun a b =>
          State.ratio s.table context.order state a b ≠ .gt :=
        hCl ▸ insert_sorted hpl hr.sorted (fun j h hj => by simpa using hb j (by simpa using h) hj)
          (fun j h hj => by simpa using ha j (by simpa using h) hj)
      have hCsize : C.size = n + 1 := by simpa using hCperm.length_eq
      have hCnodup : C.toList.Nodup := hCperm.nodup_iff.2 List.nodup_range
      have hCmem : ∀ j (h : j < C.size), C[j] < n + 1 := fun j h =>
        List.mem_range.1 (hCperm.subset (List.getElem_mem (l := C.toList) (by simpa using h)))
      have hCinj : ∀ i j (hi : i < C.size) (hj : j < C.size), C[i] = C[j] → i = j :=
        fun i j hi hj e => (hCnodup.getElem_inj_iff (hi := by simpa using hi)
          (hj := by simpa using hj)).1 e
      have inv := forIn_inv (fun pref (b : Array Nat × Nat) t => t = t₄ ∧ b.1.size = n + 1 ∧
          (∀ j (hj : j < pref.length),
            b.1[C[j]!]! = acc (State.ratio s.table context.order state) C j) ∧
          b.2 = (if pref.length = 0 then 0 else acc (State.ratio s.table context.order state) C
            (pref.length - 1))) ?_
        ⟨rfl, by simp [hr.size], fun j hj => absurd hj (Nat.not_lt_zero _), by simp⟩ hloop₂
      rotate_left
      · rintro pref x suff hxs ⟨rk, cur⟩ t₀ r t₁ ⟨rfl, hsz, hent, hcur⟩ hbody
        obtain ⟨rfl, hx⟩ := index_split hxs
        simp only at hsz hent hcur
        have hxC : pref.length < C.size := by omega
        have hset : ∀ v, ∀ j (hj : j < pref.length + 1),
            (rk.set! C[pref.length]! v)[C[j]!]! =
              if j = pref.length then v else rk[C[j]!]! := by
          intro v j hj
          split
          · rename_i e
            rw [e, getElem!_pos C _ hxC]
            exact Array.getElem!_set!_self _ _ _ (by have := hCmem _ hxC; omega)
          · rename_i hne
            rw [getElem!_pos C _ hxC, getElem!_pos C j (by omega)]
            exact Array.getElem!_set!_ne _ _ _ _ (fun e => hne (hCinj _ _ _ _ e).symm)
        have hnext : (if (pref.length == 0 || State.ratio s.table context.order state
              C[pref.length]! C[pref.length - 1]! != .eq) = true then cur + State.gap else cur) =
            acc (State.ratio s.table context.order state) C pref.length := by
          cases hk : pref.length with
          | zero => simp [hk] at hcur; simp [hcur, acc]
          | succ k =>
            simp only [hk, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at hcur
            simp only [Nat.add_sub_cancel, acc, hcur]
            simp
        have hfinal : ∀ v, v = acc (State.ratio s.table context.order state) C pref.length →
            (rk.set! C[pref.length]! v).size = n + 1 ∧
            (∀ j (hj : j < (pref ++ [pref.length]).length),
              (rk.set! C[pref.length]! v)[C[j]!]! =
                acc (State.ratio s.table context.order state) C j) := by
          intro v hv
          refine ⟨by simp [hsz], fun j hj => ?_⟩
          simp only [List.length_append, List.length_singleton] at hj
          rw [hset v j hj]
          split
          · rename_i e; rw [hv, e]
          · exact hent j (by omega)
        split at hbody <;> rename_i hcond <;> simp only [pure_ok] at hbody <;>
          obtain ⟨rfl, rfl⟩ := hbody
        · have hv : cur + State.gap =
              acc (State.ratio s.table context.order state) C pref.length := by
            rw [← hnext]; simp only [hcond, ite_true]
          obtain ⟨h1, h2⟩ := hfinal _ hv
          exact ⟨rfl, h1, h2, by simp [hv]⟩
        · have hv : cur = acc (State.ratio s.table context.order state) C pref.length := by
            rw [← hnext]; simp only [hcond, Bool.false_eq_true, ite_false]
          obtain ⟨h1, h2⟩ := hfinal _ hv
          exact ⟨rfl, h1, h2, by simp [hv]⟩
      obtain ⟨rfl, hsz, hent, -⟩ := inv
      simp only [List.length_range'] at hent
      refine ⟨?_, rfl, hw₄⟩
      refine RankOk.of_steps hc hsz hCperm hCsorted fun i hi => ?_
      have hi' : i + 1 < C.size := by simpa using hi
      have e1 := hent i (by omega)
      have e2 := hent (i + 1) (by omega)
      rw [getElem!_pos C _ (by omega)] at e1
      rw [getElem!_pos C _ hi'] at e2
      change b.1[C[i]]! ≤ b.1[C[i + 1]]! ∧ (b.1[C[i]]! < b.1[C[i + 1]]! ↔
        State.ratio s.table context.order state C[i] C[i + 1] = .lt)
      rw [e1, e2]
      have hle' : State.ratio s.table context.order state C[i] C[i + 1] ≠ .gt :=
        List.pairwise_iff_getElem.1 hCsorted i (i + 1) (by simpa using (by omega : i < C.size))
          (by simpa using hi') (by omega)
      have hsucc : acc (State.ratio s.table context.order state) C (i + 1) =
          if (State.ratio s.table context.order state C[i + 1] C[i] != .eq) = true then
            acc (State.ratio s.table context.order state) C i + State.gap
          else acc (State.ratio s.table context.order state) C i := by
        simp only [acc, getElem!_pos C (i + 1) hi', getElem!_pos C i (by omega)]
      rw [hsucc]
      have := gap_pos
      have hm1 := hCmem i (by omega)
      have hm2 := hCmem (i + 1) hi'
      by_cases e : State.ratio s.table context.order state C[i] C[i + 1] = .lt
      · have e' := (hc.lt_iff_gt hm1 hm2).1 e
        simp only [e', e]
        simp
        omega
      · have e' : State.ratio s.table context.order state C[i] C[i + 1] = .eq :=
          Rank.eq_of_le_of_not_lt hle' e
        have e'' := hc.eq_symm hm1 hm2 e'
        simp only [e'', e]
        simp

section Ratio
open HexGroebnerTheory.Signature

variable {context : Context} {T : MonomialTable} {K : Type*} [Field K] {r : ℕ}
  {f : Fin r → MvPolynomial (Fin context.variables) K}

/-- Ratio comparison of shifted terms is transitive in its non-strict form, by cancelling
the common shift. -/
theorem shift_trans {sa sb sc : Term (order context) f} {da db dc : Fin context.variables →₀ ℕ}
    (h₁ : Term.shift db sa ≤ Term.shift da sb) (h₂ : Term.shift dc sb ≤ Term.shift db sc) :
    Term.shift dc sa ≤ Term.shift da sc := by
  have h₁' := (Term.shift_le_shift (a := dc)).2 h₁
  have h₂' := (Term.shift_le_shift (a := da)).2 h₂
  rw [← Term.shift_add, ← Term.shift_add] at h₁' h₂'
  rw [add_comm dc da] at h₁'
  have h := h₁'.trans h₂'
  rw [add_comm dc db, add_comm da db, Term.shift_add, Term.shift_add] at h
  exact Term.shift_le_shift.1 h

/-- The stored ratio comparison of the first `N` elements is a total preorder when each
element's stored signature and leading monomial denote a label. -/
theorem ratio_preorder (hT : Coherent T context.variables) {state : State} {N : Nat}
    (x : Fin N → Label (order context) f)
    (hx : ∀ k : Fin N, Represents T (state.labels.sig k) (x k).sig ∧
      mono T context.variables (state.leadingAt k) = (order context).degree (x k).poly) :
    TotalPreorder (state.ratio T context.order) N := by
  have key : ∀ a (ha : a < N) b (hb : b < N), state.ratio T context.order a b =
      compare (Term.shift ((order context).degree (x ⟨b, hb⟩).poly) (x ⟨a, ha⟩).sig)
        (Term.shift ((order context).degree (x ⟨a, ha⟩).poly) (x ⟨b, hb⟩).sig) :=
    fun a ha b hb => by
      rw [State.ratio_def]
      exact compareRatio_eq hT (hx ⟨a, ha⟩).1 (hx ⟨b, hb⟩).1 (hx ⟨a, ha⟩).2 (hx ⟨b, hb⟩).2
  refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc h₁ h₂ => ?_⟩
  · rw [key a ha b hb, key b hb a ha, compare_gt_iff_gt, compare_lt_iff_lt]
  · rw [key a ha b hb, ne_eq, compare_gt_iff_gt, not_lt] at h₁
    rw [key b hb c hc, ne_eq, compare_gt_iff_gt, not_lt] at h₂
    rw [key a ha c hc, ne_eq, compare_gt_iff_gt, not_lt]
    exact shift_trans h₁ h₂

end Ratio

/--
info: 'HexGroebnerTheory.Refines.Signature.ratio_preorder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ratio_preorder

/--
info: 'HexGroebnerTheory.Refines.Signature.rankNewest_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms rankNewest_spec

/--
info: 'HexGroebnerTheory.Refines.Signature.RankOk.eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms RankOk.eq_iff

end HexGroebnerTheory.Refines.Signature
