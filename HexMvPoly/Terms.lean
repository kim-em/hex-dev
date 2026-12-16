/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Mono

@[expose] public section
set_option backward.proofsInPublic true

/-!
Sorted term lists, the list form of the `Hex.MvPoly` carrier.

A canonical term list is strictly increasing in the comparator and stores no
zero coefficient. This file gives coefficient lookup, ordered insertion, the
linear merge used by addition, and the stable sort-and-combine pass that
compiles `MvPoly.ofTerms`, each with its coefficient law.
-/

namespace Hex.MvPoly.Terms

universe u v

variable {n : Nat} {R : Type u} (cmp : Mono n → Mono n → Ordering)

/-- Strictly increasing monomials. -/
abbrev Sorted (l : List (Mono n × R)) : Prop :=
  l.Pairwise fun a b => cmp a.1 b.1 = .lt

/-- Weakly increasing monomials. -/
abbrev WeaklySorted (l : List (Mono n × R)) : Prop :=
  l.Pairwise fun a b => (cmp a.1 b.1).isLE

/-- Coefficient lookup, `none` outside the support. -/
def get? (m : Mono n) : List (Mono n × R) → Option R
  | [] => none
  | t :: ts => if cmp m t.1 = .eq then some t.2 else get? m ts

/-- Add `c` at `m` in a sorted list: an absent coefficient reads as `0`, and
a zero result deletes the term. -/
def insert [Zero R] [Add R] [DecidableEq R] (m : Mono n) (c : R) :
    List (Mono n × R) → List (Mono n × R)
  | [] => if 0 + c = 0 then [] else [(m, 0 + c)]
  | t :: ts =>
      match cmp m t.1 with
      | .lt => if 0 + c = 0 then t :: ts else (m, 0 + c) :: t :: ts
      | .eq => if t.2 + c = 0 then ts else (t.1, t.2 + c) :: ts
      | .gt => t :: insert m c ts

/-- Insert every term of a list in order. -/
def ofList [Zero R] [Add R] [DecidableEq R] (ts : List (Mono n × R)) :
    List (Mono n × R) :=
  ts.foldl (fun acc t => insert cmp t.1 t.2 acc) []

/-- Linear merge of two sorted lists, combining a shared monomial with `f`
and dropping a zero result. -/
def merge [Zero R] [DecidableEq R] (f : R → R → R) :
    List (Mono n × R) → List (Mono n × R) → List (Mono n × R)
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
      match cmp x.1 y.1 with
      | .lt => x :: merge f xs (y :: ys)
      | .gt => y :: merge f (x :: xs) ys
      | .eq =>
          if f x.2 y.2 = 0 then merge f xs ys
          else (x.1, f x.2 y.2) :: merge f xs ys
termination_by xs ys => xs.length + ys.length

/-- Combining worker: `e` is the monomial of the current run and `acc` its
accumulated coefficient. -/
def combineRun [Zero R] [Add R] [DecidableEq R] (e : Mono n) (acc : R) :
    List (Mono n × R) → List (Mono n × R)
  | [] => if acc = 0 then [] else [(e, acc)]
  | t :: ts =>
      if cmp t.1 e = .eq then combineRun e (acc + t.2) ts
      else if acc = 0 then combineRun t.1 (0 + t.2) ts
      else (e, acc) :: combineRun t.1 (0 + t.2) ts

/-- Combine the equal-monomial runs of a weakly sorted list, summing each run
from `0` and dropping zero sums. -/
def combine [Zero R] [Add R] [DecidableEq R] :
    List (Mono n × R) → List (Mono n × R)
  | [] => []
  | t :: ts => combineRun cmp t.1 (0 + t.2) ts

/-- Tail-recursive `merge`, pushing onto an output array, so that compiled
addition uses constant stack. -/
def mergeTR [Zero R] [DecidableEq R] (f : R → R → R) :
    List (Mono n × R) → List (Mono n × R) → Array (Mono n × R) →
      Array (Mono n × R)
  | [], ys, out => out ++ ys
  | x :: xs, [], out => out ++ (x :: xs)
  | x :: xs, y :: ys, out =>
      match cmp x.1 y.1 with
      | .lt => mergeTR f xs (y :: ys) (out.push x)
      | .gt => mergeTR f (x :: xs) ys (out.push y)
      | .eq =>
          if f x.2 y.2 = 0 then mergeTR f xs ys out
          else mergeTR f xs ys (out.push (x.1, f x.2 y.2))
termination_by xs ys => xs.length + ys.length

theorem toList_mergeTR [Zero R] [DecidableEq R] (f : R → R → R)
    (xs ys : List (Mono n × R)) (out : Array (Mono n × R)) :
    (mergeTR cmp f xs ys out).toList = out.toList ++ merge cmp f xs ys := by
  fun_induction mergeTR cmp f xs ys out <;> simp_all [merge]

/-- Compiled `merge`. -/
def mergeImpl [Zero R] [DecidableEq R] (f : R → R → R)
    (xs ys : List (Mono n × R)) : List (Mono n × R) :=
  (mergeTR cmp f xs ys #[]).toList

/-- Compile `merge` with constant stack. -/
@[csimp] theorem merge_eq_impl : @merge = @mergeImpl := by
  funext n R cmp _ _ f xs ys
  simp [mergeImpl, toList_mergeTR]

/-- Tail-recursive `combineRun`, pushing onto an output array. -/
def combineRunTR [Zero R] [Add R] [DecidableEq R] (e : Mono n) (acc : R) :
    List (Mono n × R) → Array (Mono n × R) → Array (Mono n × R)
  | [], out => if acc = 0 then out else out.push (e, acc)
  | t :: ts, out =>
      if cmp t.1 e = .eq then combineRunTR e (acc + t.2) ts out
      else if acc = 0 then combineRunTR t.1 (0 + t.2) ts out
      else combineRunTR t.1 (0 + t.2) ts (out.push (e, acc))

theorem toList_combineRunTR [Zero R] [Add R] [DecidableEq R] (e : Mono n) (acc : R)
    (ts : List (Mono n × R)) (out : Array (Mono n × R)) :
    (combineRunTR cmp e acc ts out).toList = out.toList ++ combineRun cmp e acc ts := by
  fun_induction combineRunTR cmp e acc ts out <;> simp_all [combineRun]

/-- Compiled `combineRun`. -/
def combineRunImpl [Zero R] [Add R] [DecidableEq R] (e : Mono n) (acc : R)
    (ts : List (Mono n × R)) : List (Mono n × R) :=
  (combineRunTR cmp e acc ts #[]).toList

/-- Compile `combineRun` with constant stack. -/
@[csimp] theorem combineRun_eq_impl : @combineRun = @combineRunImpl := by
  funext n R cmp _ _ _ e acc ts
  simp [combineRunImpl, toList_combineRunTR]

/-- `combine`, building the output array directly. -/
def combineArr [Zero R] [Add R] [DecidableEq R] :
    List (Mono n × R) → Array (Mono n × R)
  | [] => #[]
  | t :: ts => combineRunTR cmp t.1 (0 + t.2) ts #[]

theorem toList_combineArr [Zero R] [Add R] [DecidableEq R] (l : List (Mono n × R)) :
    (combineArr cmp l).toList = combine cmp l := by
  cases l <;> simp [combineArr, combine, toList_combineRunTR]

/-- The weak order used by the stable sort. -/
def le (a b : Mono n × R) : Bool :=
  (cmp a.1 b.1).isLE

/-- Stable sort by monomial, then one combining pass. -/
def sortCombine [Zero R] [Add R] [DecidableEq R] (ts : List (Mono n × R)) :
    List (Mono n × R) :=
  combine cmp (ts.mergeSort (le cmp))

/-- A coefficient as a lookup result: `none` when it is zero. -/
def opt [Zero R] [DecidableEq R] (c : R) : Option R :=
  if c = 0 then none else some c

/-- The sum of the coefficients a list stores at `m`, in list order. -/
def sumAt [Zero R] [Add R] (m : Mono n) (ts : List (Mono n × R)) : R :=
  (ts.filter (fun t => t.1 = m)).foldl (fun a t => a + t.2) 0

variable {cmp}
variable [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-! # Lookup -/

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem sorted_cons {t : Mono n × R} {ts : List (Mono n × R)} :
    Sorted cmp (t :: ts) ↔ (∀ u ∈ ts, cmp t.1 u.1 = .lt) ∧ Sorted cmp ts :=
  List.pairwise_cons

omit [Std.TransCmp cmp] in
theorem get?_cons (m : Mono n) (t : Mono n × R) (ts : List (Mono n × R)) :
    get? cmp m (t :: ts) = if m = t.1 then some t.2 else get? cmp m ts := by
  simp only [get?, Std.LawfulEqCmp.compare_eq_iff_eq]

omit [Std.TransCmp cmp] in
theorem get?_eq_none_of_lt {m : Mono n} {l : List (Mono n × R)}
    (h : ∀ u ∈ l, cmp m u.1 = .lt) : get? cmp m l = none := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
      rw [get?_cons, ite_eq_right, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      intro hm
      have := h t List.mem_cons_self
      rw [hm, Std.ReflCmp.compare_self (cmp := cmp)] at this
      cases this

omit [Std.TransCmp cmp] in
/-- On a sorted list, lookup returns exactly the stored terms. -/
theorem get?_eq_some_iff {l : List (Mono n × R)} (hs : Sorted cmp l)
    {m : Mono n} {c : R} :
    get? cmp m l = some c ↔ (m, c) ∈ l := by
  induction l with
  | nil => simp [get?]
  | cons t ts ih =>
      rw [sorted_cons] at hs
      rw [get?_cons, List.mem_cons]
      by_cases hm : m = t.1
      · subst hm
        rw [ite_eq_left rfl]
        constructor
        · intro h
          cases h
          exact Or.inl rfl
        · rintro (h | h)
          · rw [← h]
          · have := hs.1 _ h
            rw [Std.ReflCmp.compare_self (cmp := cmp)] at this
            cases this
      · rw [ite_eq_right hm, ih hs.2]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (congrArg Prod.fst h) hm
          · exact h

omit [Std.TransCmp cmp] in
theorem get?_eq_none_iff {l : List (Mono n × R)} (hs : Sorted cmp l)
    {m : Mono n} :
    get? cmp m l = none ↔ ∀ c, (m, c) ∉ l := by
  constructor
  · intro h c hc
    rw [(get?_eq_some_iff hs).mpr hc] at h
    cases h
  · intro h
    cases hget : get? cmp m l with
    | none => rfl
    | some c => exact absurd ((get?_eq_some_iff hs).mp hget) (h c)

omit [Std.TransCmp cmp] in
theorem nodup_of_sorted {l : List (Mono n × R)} (hs : Sorted cmp l) :
    l.Nodup :=
  hs.imp fun h hab => by
    rw [hab, Std.ReflCmp.compare_self (cmp := cmp)] at h
    cases h

omit [Std.TransCmp cmp] in
theorem nodup_map_fst {l : List (Mono n × R)} (hs : Sorted cmp l) :
    (l.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact hs.imp fun h hab => by
    rw [hab, Std.ReflCmp.compare_self (cmp := cmp)] at h
    cases h

/-- Sorted lists with the same lookups are equal. -/
theorem ext {l₁ l₂ : List (Mono n × R)} (h₁ : Sorted cmp l₁) (h₂ : Sorted cmp l₂)
    (h : ∀ m, get? cmp m l₁ = get? cmp m l₂) : l₁ = l₂ := by
  have hmem : ∀ t, t ∈ l₁ ↔ t ∈ l₂ := by
    rintro ⟨m, c⟩
    rw [← get?_eq_some_iff h₁, ← get?_eq_some_iff h₂, h m]
  have hperm : l₁.Perm l₂ :=
    (List.perm_ext_iff_of_nodup (nodup_of_sorted h₁) (nodup_of_sorted h₂)).mpr hmem
  apply List.Perm.eq_of_pairwise _ h₁ h₂ hperm
  intro a b _ _ hab hba
  have := Std.OrientedCmp.gt_of_lt hab
  rw [this] at hba
  cases hba

omit [Std.TransCmp cmp] in
/-- Lookup in a filtered list. -/
theorem get?_filter {l : List (Mono n × R)} (hs : Sorted cmp l)
    (keep : Mono n → Bool) (m : Mono n) :
    get? cmp m (l.filter fun t => keep t.1) =
      if keep m then get? cmp m l else none := by
  induction l with
  | nil => simp [get?]
  | cons t ts ih =>
      rw [sorted_cons] at hs
      rw [List.filter_cons]
      by_cases hk : keep t.1 = true
      · rw [ite_eq_left hk, get?_cons, get?_cons, ih hs.2]
        by_cases hm : m = t.1
        · subst hm
          simp [hk]
        · simp [hm]
      · rw [ite_eq_right hk, ih hs.2, get?_cons]
        by_cases hm : m = t.1
        · subst hm
          simp [hk]
        · simp [hm]

/-- Map the coefficients, keeping the monomials and dropping zero results. -/
def mapNZ {S : Type v} [Zero S] [DecidableEq S] (g : Mono n → R → S)
    (l : List (Mono n × R)) : List (Mono n × S) :=
  l.filterMap fun t => if g t.1 t.2 = 0 then none else some (t.1, g t.1 t.2)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem sorted_mapNZ {S : Type v} [Zero S] [DecidableEq S] {l : List (Mono n × R)}
    (hs : Sorted cmp l) (g : Mono n → R → S) : Sorted cmp (mapNZ g l) := by
  unfold mapNZ
  apply hs.filterMap
  intro a b hab a' ha b' hb
  split at ha
  · cases ha
  · split at hb
    · cases hb
    · cases ha
      cases hb
      exact hab

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem nonzero_mapNZ {S : Type v} [Zero S] [DecidableEq S] (l : List (Mono n × R))
    (g : Mono n → R → S) : ∀ t ∈ mapNZ g l, t.2 ≠ 0 := by
  intro t ht
  unfold mapNZ at ht
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp ht
  split at ha
  · cases ha
  · cases ha
    assumption

omit [Std.TransCmp cmp] in
theorem get?_mapNZ {S : Type v} [Zero S] [DecidableEq S] {l : List (Mono n × R)}
    (hs : Sorted cmp l) (g : Mono n → R → S) (m : Mono n) :
    get? cmp m (mapNZ g l) =
      (get? cmp m l).bind fun c => if g m c = 0 then none else some (g m c) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
      rw [sorted_cons] at hs
      unfold mapNZ at ih ⊢
      by_cases hz : g t.1 t.2 = 0
      · rw [List.filterMap_cons_none (by simp [hz]), ih hs.2, get?_cons]
        by_cases hm : m = t.1
        · subst hm
          rw [get?_eq_none_of_lt hs.1]
          simp [hz]
        · simp [hm]
      · rw [List.filterMap_cons_some (b := (t.1, g t.1 t.2)) (by simp [hz]), get?_cons,
          get?_cons, ih hs.2]
        by_cases hm : m = t.1
        · subst hm
          simp [hz]
        · simp [hm]

/-! # Insertion -/

section Insert

variable [Zero R] [Add R] [DecidableEq R]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem fst_mem_insert {l : List (Mono n × R)} {m : Mono n} {c : R}
    {t : Mono n × R} (ht : t ∈ insert cmp m c l) :
    t.1 = m ∨ ∃ u ∈ l, t.1 = u.1 := by
  induction l with
  | nil =>
      simp only [insert] at ht
      split at ht
      · cases ht
      · rw [List.mem_singleton] at ht
        exact Or.inl (by rw [ht])
  | cons a as ih =>
      simp only [insert] at ht
      split at ht
      · split at ht
        · exact Or.inr ⟨t, ht, rfl⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr ⟨t, ht, rfl⟩
      · split at ht
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inr ⟨t, List.mem_cons_self, rfl⟩
        · rcases ih ht with h | ⟨u, hu, hut⟩
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hut⟩

theorem sorted_insert {l : List (Mono n × R)} (hs : Sorted cmp l)
    (m : Mono n) (c : R) : Sorted cmp (insert cmp m c l) := by
  induction l with
  | nil =>
      simp only [insert]
      split <;> simp
  | cons a as ih =>
      rw [sorted_cons] at hs
      simp only [insert]
      split
      · rename_i hlt
        split
        · exact List.pairwise_cons.mpr hs
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hs⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hlt
          · exact Std.TransCmp.lt_trans hlt (hs.1 u hu)
      · rename_i heq
        have hm : m = a.1 := Std.LawfulEqCmp.eq_of_compare heq
        split
        · exact hs.2
        · exact List.pairwise_cons.mpr ⟨hs.1, hs.2⟩
      · rename_i hgt
        refine List.pairwise_cons.mpr ⟨?_, ih hs.2⟩
        intro u hu
        rcases fst_mem_insert hu with h | ⟨v, hv, hvu⟩
        · rw [h]
          exact Std.OrientedCmp.lt_of_gt hgt
        · rw [hvu]
          exact hs.1 v hv

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem nonzero_insert {l : List (Mono n × R)} (hz : ∀ t ∈ l, t.2 ≠ 0)
    (m : Mono n) (c : R) : ∀ t ∈ insert cmp m c l, t.2 ≠ 0 := by
  induction l with
  | nil =>
      simp only [insert]
      split
      · simp
      · rename_i h
        simpa using h
  | cons a as ih =>
      simp only [insert]
      split
      · split
        · exact hz
        · rename_i h
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact h
          · exact hz t ht
      · split
        · exact fun t ht => hz t (List.mem_cons_of_mem _ ht)
        · rename_i h
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact h
          · exact hz t (List.mem_cons_of_mem _ ht)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hz _ List.mem_cons_self
        · exact ih (fun u hu => hz u (List.mem_cons_of_mem _ hu)) t ht

/-- The coefficient after an insertion. -/
theorem get?_insert {l : List (Mono n × R)} (hs : Sorted cmp l)
    (m k : Mono n) (c : R) :
    get? cmp k (insert cmp m c l) =
      if k = m then
        (if (get? cmp m l).getD 0 + c = 0 then none
          else some ((get? cmp m l).getD 0 + c))
      else get? cmp k l := by
  induction l with
  | nil =>
      simp only [insert, get?, Option.getD_none]
      by_cases hk : k = m
      · subst hk
        split <;> simp [get?, *]
      · split <;> simp [get?, hk]
  | cons a as ih =>
      rw [sorted_cons] at hs
      simp only [insert]
      split
      · rename_i hlt
        have hnone : get? cmp m (a :: as) = none := by
          apply get?_eq_none_of_lt
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hlt
          · exact Std.TransCmp.lt_trans hlt (hs.1 u hu)
        rw [hnone, Option.getD_none]
        by_cases hk : k = m
        · subst hk
          split
          · simp [hnone]
          · simp [get?_cons]
        · split
          · simp
          · simp [get?_cons, hk]
      · rename_i heq
        have hm : m = a.1 := Std.LawfulEqCmp.eq_of_compare heq
        subst hm
        have hrest : get? cmp a.1 as = none := get?_eq_none_of_lt hs.1
        have hhead : get? cmp a.1 (a :: as) = some a.2 := by
          simp [get?_cons]
        rw [hhead, Option.getD_some]
        by_cases hk : k = a.1
        · subst hk
          split
          · simp [hrest]
          · simp [get?_cons]
        · rw [ite_eq_right hk, get?_cons, ite_eq_right hk]
          split
          · rfl
          · simp [get?_cons, hk]
      · rename_i hgt
        have hne : m ≠ a.1 := by
          intro h
          rw [h, Std.ReflCmp.compare_self (cmp := cmp)] at hgt
          cases hgt
        have hm : get? cmp m (a :: as) = get? cmp m as := by
          rw [get?_cons, ite_eq_right hne]
        rw [hm, get?_cons, ih hs.2, get?_cons]
        by_cases hk : k = a.1
        · subst hk
          rw [ite_eq_left rfl, ite_eq_right (fun h => hne h.symm), ite_eq_left rfl]
        · rw [ite_eq_right hk, ite_eq_right hk]

theorem getD_get?_insert {l : List (Mono n × R)} (hs : Sorted cmp l)
    (m k : Mono n) (c : R) :
    (get? cmp k (insert cmp m c l)).getD 0 =
      if k = m then (get? cmp m l).getD 0 + c else (get? cmp k l).getD 0 := by
  rw [get?_insert hs]
  by_cases hk : k = m
  · rw [ite_eq_left hk, ite_eq_left hk]
    split
    · rename_i h
      rw [Option.getD_none, h]
    · rfl
  · rw [ite_eq_right hk, ite_eq_right hk]

omit [Std.LawfulEqCmp cmp] in
/-- Insertion described at its splice position `p`, which splits the list
into monomials below `m` and monomials at least `m`. -/
theorem insert_splice {l : List (Mono n × R)} {m : Mono n} {p : Nat}
    (hbelow : ∀ i, (h : i < l.length) → i < p → cmp l[i].1 m = .lt)
    (habove : ∀ i, (h : i < l.length) → p ≤ i → (cmp m l[i].1).isLE) (c : R) :
    insert cmp m c l =
      match l[p]? with
      | some t =>
          if cmp m t.1 = .eq then
            (if t.2 + c = 0 then l.eraseIdx p else l.set p (t.1, t.2 + c))
          else (if 0 + c = 0 then l else l.insertIdx p (m, 0 + c))
      | none => if 0 + c = 0 then l else l ++ [(m, 0 + c)] := by
  induction l generalizing p with
  | nil =>
      simp only [insert, List.getElem?_nil]
      split <;> simp
  | cons a as ih =>
      cases p with
      | zero =>
          have hae := habove 0 (by simp) (Nat.zero_le _)
          simp only [List.getElem?_cons_zero, List.getElem_cons_zero] at hae ⊢
          simp only [insert]
          cases hc : cmp m a.1 with
          | lt =>
              simp only [reduceCtorEq, ite_false]
              split <;> simp
          | eq => simp
          | gt => rw [hc] at hae; cases hae
      | succ q =>
          have ha : cmp a.1 m = .lt := hbelow 0 (by simp) (Nat.succ_pos _)
          have hgt : cmp m a.1 = .gt := Std.OrientedCmp.gt_of_lt ha
          simp only [insert, hgt, List.getElem?_cons_succ]
          rw [ih (p := q) ?_ ?_]
          · cases has : as[q]? with
            | some t =>
                simp only
                split
                · split
                  · rw [List.eraseIdx_cons_succ]
                  · rw [List.set_cons_succ]
                · split
                  · rfl
                  · rw [List.insertIdx_succ_cons]
            | none =>
                simp only
                split
                · rfl
                · rw [List.cons_append]
          · intro i h hip
            have := hbelow (i + 1) (by simpa using by omega) (by omega)
            simpa using this
          · intro i h hpi
            have := habove (i + 1) (by simpa using by omega) (by omega)
            simpa using this

/-- Coefficient form of a run of insertions into a canonical list. -/
theorem get?_foldl_insert (ts : List (Mono n × R)) {l : List (Mono n × R)}
    (hs : Sorted cmp l) (hz : ∀ t ∈ l, t.2 ≠ 0) (k : Mono n) :
    get? cmp k (ts.foldl (fun acc t => insert cmp t.1 t.2 acc) l) =
      let s := (ts.filter (fun t => t.1 = k)).foldl (fun a t => a + t.2)
        ((get? cmp k l).getD 0)
      if s = 0 then none else some s := by
  induction ts generalizing l with
  | nil =>
      simp only [List.filter_nil, List.foldl_nil]
      cases hget : get? cmp k l with
      | none => simp
      | some c =>
          have hc := hz _ ((get?_eq_some_iff hs).mp hget)
          simp [hc]
  | cons t ts ih =>
      rw [List.foldl_cons, ih (sorted_insert hs _ _) (nonzero_insert hz _ _),
        getD_get?_insert hs]
      by_cases hk : k = t.1
      · subst hk
        rw [ite_eq_left rfl, List.filter_cons_of_pos (by simp), List.foldl_cons]
      · rw [ite_eq_right hk, List.filter_cons_of_neg (by simpa using fun h => hk h.symm)]

theorem sorted_ofList (ts : List (Mono n × R)) : Sorted cmp (ofList cmp ts) := by
  unfold ofList
  suffices ∀ l : List (Mono n × R), Sorted cmp l →
      Sorted cmp (ts.foldl (fun acc t => insert cmp t.1 t.2 acc) l) from
    this [] List.Pairwise.nil
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih => exact fun l hl => ih _ (sorted_insert hl _ _)

theorem nonzero_ofList (ts : List (Mono n × R)) :
    ∀ t ∈ ofList cmp ts, t.2 ≠ 0 := by
  unfold ofList
  suffices ∀ l : List (Mono n × R), Sorted cmp l → (∀ t ∈ l, t.2 ≠ 0) →
      ∀ t ∈ ts.foldl (fun acc t => insert cmp t.1 t.2 acc) l, t.2 ≠ 0 from
    this [] List.Pairwise.nil (by simp)
  induction ts with
  | nil => exact fun _ _ h => h
  | cons t ts ih =>
      exact fun l hs hz => ih _ (sorted_insert hs _ _) (nonzero_insert hz _ _)

/-- Coefficient form of `ofList`: each monomial reads its terms summed from
`0` in list order. -/
theorem get?_ofList (ts : List (Mono n × R)) (k : Mono n) :
    get? cmp k (ofList cmp ts) =
      if sumAt k ts = 0 then none else some (sumAt k ts) := by
  unfold ofList
  rw [get?_foldl_insert ts List.Pairwise.nil (by simp)]
  rfl

end Insert

/-! # Binary search -/

variable (cmp) in
/-- The least index in `[lo, hi)` whose monomial is not below `m`, or `hi`
when there is none, on a strictly increasing array. -/
def lowerBound (ts : Array (Mono n × R)) (m : Mono n) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    match ts[(lo + hi) / 2]? with
    | some t =>
        if cmp t.1 m = .lt then lowerBound ts m ((lo + hi) / 2 + 1) hi
        else lowerBound ts m lo ((lo + hi) / 2)
    | none => lo
  else lo
termination_by hi - lo
decreasing_by all_goals omega

omit [Std.LawfulEqCmp cmp] in
/-- On a sorted range, `lowerBound` splits the indices into monomials below
`m` and monomials at least `m`. -/
theorem lowerBound_spec (ts : Array (Mono n × R)) (m : Mono n)
    (hs : Sorted cmp ts.toList) (lo hi : Nat)
    (hlohi : lo ≤ hi) (hhi : hi ≤ ts.size)
    (hbelow : ∀ i, (h : i < ts.size) → i < lo → cmp ts[i].1 m = .lt)
    (habove : ∀ i, (h : i < ts.size) → hi ≤ i → (cmp m ts[i].1).isLE) :
    lo ≤ lowerBound cmp ts m lo hi ∧ lowerBound cmp ts m lo hi ≤ hi ∧
      (∀ i, (h : i < ts.size) → i < lowerBound cmp ts m lo hi → cmp ts[i].1 m = .lt) ∧
      (∀ i, (h : i < ts.size) → lowerBound cmp ts m lo hi ≤ i →
        (cmp m ts[i].1).isLE) := by
  have hidx : ∀ i j, (hij : i < j) → (hj : j < ts.size) →
      cmp (ts[i]'(by omega)).1 ts[j].1 = .lt := by
    intro i j hij hj
    have := List.pairwise_iff_getElem.mp hs i j
      (by simpa using by omega) (by simpa using hj) hij
    simpa using this
  unfold lowerBound
  split
  · rename_i hlt
    have hmid : (lo + hi) / 2 < ts.size := by omega
    split
    · rename_i t heq
      obtain ⟨_, hval⟩ := Array.getElem?_eq_some_iff.mp heq
      subst hval
      by_cases h1 : cmp (ts[(lo + hi) / 2]).1 m = .lt
      · rw [ite_eq_left h1]
        have := lowerBound_spec ts m hs ((lo + hi) / 2 + 1) hi
          (by omega) hhi ?_ habove
        · exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩
        · intro i hi' hilt
          rcases Nat.lt_trichotomy i ((lo + hi) / 2) with h' | h' | h'
          · exact Std.TransCmp.lt_trans (hidx i ((lo + hi) / 2) h' hmid) h1
          · subst h'
            exact h1
          · omega
      · rw [ite_eq_right h1]
        have hmle : (cmp m (ts[(lo + hi) / 2]).1).isLE := by
          cases hc : cmp m (ts[(lo + hi) / 2]).1 with
          | lt => rfl
          | eq => rfl
          | gt => exact absurd (Std.OrientedCmp.lt_of_gt hc) h1
        have := lowerBound_spec ts m hs lo ((lo + hi) / 2)
          (by omega) (by omega) hbelow ?_
        · exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩
        · intro i hi' hile
          rcases Nat.lt_trichotomy ((lo + hi) / 2) i with h' | h' | h'
          · have := hidx ((lo + hi) / 2) i h' hi'
            exact Std.TransCmp.isLE_trans hmle (by rw [this]; rfl)
          · subst h'
            exact hmle
          · omega
    · rename_i heq
      have := Array.getElem?_eq_none_iff.mp heq
      omega
  · rename_i hnlt
    have hlohi' : lo = hi := by omega
    subst hlohi'
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun i h hi => hbelow i h hi,
      fun i h hi => habove i h hi⟩
termination_by hi - lo
decreasing_by all_goals omega

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- `lowerBound` never exceeds `hi`. -/
theorem lowerBound_le (ts : Array (Mono n × R)) (m : Mono n) (lo hi : Nat)
    (h : lo ≤ hi) : lowerBound cmp ts m lo hi ≤ hi := by
  unfold lowerBound
  split
  · split
    · split
      · exact lowerBound_le ts m _ hi (by omega)
      · exact Nat.le_trans (lowerBound_le ts m lo _ (by omega)) (by omega)
    · omega
  · omega
termination_by hi - lo
decreasing_by all_goals omega

omit [Std.LawfulEqCmp cmp] in
/-- The splice position of `m` in a sorted array. -/
theorem lowerBound_split {ts : Array (Mono n × R)} (hs : Sorted cmp ts.toList)
    (m : Mono n) :
    (∀ i, (h : i < ts.toList.length) → i < lowerBound cmp ts m 0 ts.size →
        cmp ts.toList[i].1 m = .lt) ∧
      ∀ i, (h : i < ts.toList.length) → lowerBound cmp ts m 0 ts.size ≤ i →
        (cmp m ts.toList[i].1).isLE := by
  obtain ⟨-, -, hbelow, habove⟩ := lowerBound_spec ts m hs 0 ts.size
    (Nat.zero_le _) (Nat.le_refl _) (by omega) (by intro i h hi; omega)
  exact ⟨fun i h hi => by simpa using hbelow i (by simpa using h) hi,
    fun i h hi => by simpa using habove i (by simpa using h) hi⟩

variable (cmp) in
/-- The splice position of `m`: the end when `m` exceeds the last monomial,
so that ascending insertions cost one comparison, and otherwise the binary
search. -/
def searchPos (ts : Array (Mono n × R)) (m : Mono n) : Nat :=
  match ts.back? with
  | some t => if cmp t.1 m = .lt then ts.size else lowerBound cmp ts m 0 ts.size
  | none => 0

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem searchPos_le (ts : Array (Mono n × R)) (m : Mono n) :
    searchPos cmp ts m ≤ ts.size := by
  unfold searchPos
  split
  · split
    · exact Nat.le_refl _
    · exact lowerBound_le ts m 0 ts.size (Nat.zero_le _)
  · exact Nat.zero_le _

omit [Std.LawfulEqCmp cmp] in
theorem searchPos_split {ts : Array (Mono n × R)} (hs : Sorted cmp ts.toList)
    (m : Mono n) :
    (∀ i, (h : i < ts.toList.length) → i < searchPos cmp ts m →
        cmp ts.toList[i].1 m = .lt) ∧
      ∀ i, (h : i < ts.toList.length) → searchPos cmp ts m ≤ i →
        (cmp m ts.toList[i].1).isLE := by
  unfold searchPos
  split
  · rename_i t ht
    split
    · rename_i hlt
      have hlast : ts.toList.getLast? = some t := by
        rw [← ht, Array.back?_eq_getElem?, ← Array.getElem?_toList,
          List.getLast?_eq_getElem?, Array.length_toList]
      have hall : ∀ u ∈ ts.toList, cmp u.1 m = .lt := by
        obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp hlast
        rw [hfront] at hs ⊢
        intro u hu
        rcases List.mem_append.mp hu with hf | hl
        · exact Std.TransCmp.lt_trans
            ((List.pairwise_append.mp hs).2.2 _ hf t List.mem_cons_self) hlt
        · rw [List.mem_singleton.mp hl]
          exact hlt
      exact ⟨fun i h _ => hall _ (List.getElem_mem h), fun i h hi => by simp at h; omega⟩
    · exact lowerBound_split hs m
  · rename_i ht
    have : ts = #[] := Array.back?_eq_none_iff.mp ht
    subst this
    exact ⟨fun i h => by simp at h, fun i h => by simp at h⟩

variable (cmp) in
/-- Binary-search lookup in a sorted term array. -/
def find? (ts : Array (Mono n × R)) (m : Mono n) : Option R :=
  let i := lowerBound cmp ts m 0 ts.size
  if h : i < ts.size then
    if cmp m ts[i].1 = .eq then some ts[i].2 else none
  else none

/-- Binary-search lookup agrees with the linear lookup. -/
theorem find?_eq {ts : Array (Mono n × R)} (hs : Sorted cmp ts.toList) (m : Mono n) :
    find? cmp ts m = get? cmp m ts.toList := by
  obtain ⟨hbelow, habove⟩ := lowerBound_split hs m
  have hself : cmp m m ≠ .lt := by rw [Std.ReflCmp.compare_self (cmp := cmp)]; decide
  unfold find?
  generalize lowerBound cmp ts m 0 ts.size = i at hbelow habove ⊢
  dsimp only
  split
  · rename_i hlt
    split
    · rename_i heq
      have hm : ts[i].1 = m := (Std.LawfulEqCmp.eq_of_compare heq).symm
      symm
      apply (get?_eq_some_iff hs).mpr
      rw [← hm]
      exact Array.getElem_mem_toList hlt
    · rename_i hne
      symm
      apply (get?_eq_none_iff hs).mpr
      intro c hc
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc
      rcases Nat.lt_trichotomy j i with h | h | h
      · have := hbelow j hj h
        rw [hjeq] at this
        exact hself this
      · subst h
        apply hne
        have : ts[j] = (m, c) := by simpa using hjeq
        rw [this]
        exact Std.ReflCmp.compare_self (cmp := cmp)
      · have h1 := habove i (by simpa using hlt) (Nat.le_refl _)
        have h2 := List.pairwise_iff_getElem.mp hs i j (by simpa using hlt) hj h
        rw [hjeq] at h2
        rw [Std.OrientedCmp.eq_swap (cmp := cmp), h2] at h1
        exact absurd h1 (by decide)
  · rename_i hge
    symm
    apply (get?_eq_none_iff hs).mpr
    intro c hc
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc
    have := hbelow j hj (by simp at hj; omega)
    rw [hjeq] at this
    exact hself this

variable (cmp) in
/-- In-place insertion: binary search for the splice position, then one
erase, set, insert or push. -/
def insertArray [Zero R] [Add R] [DecidableEq R] (ts : Array (Mono n × R))
    (m : Mono n) (c : R) : Array (Mono n × R) :=
  match hp : ts[searchPos cmp ts m]? with
  | some t =>
      if cmp m t.1 = .eq then
        if t.2 + c = 0 then
          ts.eraseIdx (searchPos cmp ts m)
            (by obtain ⟨h, -⟩ := Array.getElem?_eq_some_iff.mp hp; exact h)
        else
          ts.set (searchPos cmp ts m) (t.1, t.2 + c)
            (by obtain ⟨h, -⟩ := Array.getElem?_eq_some_iff.mp hp; exact h)
      else if 0 + c = 0 then ts
      else
        ts.insertIdx (searchPos cmp ts m) (m, 0 + c) (searchPos_le ts m)
  | none =>
      if 0 + c = 0 then ts else ts.push (m, 0 + c)

omit [Std.LawfulEqCmp cmp] in
/-- On a sorted array the in-place insertion is the list insertion. -/
theorem insertArray_eq [Zero R] [Add R] [DecidableEq R] {ts : Array (Mono n × R)}
    (hs : Sorted cmp ts.toList) (m : Mono n) (c : R) :
    insertArray cmp ts m c = (insert cmp m c ts.toList).toArray := by
  obtain ⟨hbelow, habove⟩ := searchPos_split hs m
  rw [← Array.toList_inj, List.toList_toArray, insert_splice hbelow habove c]
  unfold insertArray
  split
  · rename_i t hp
    have hp' : ts.toList[searchPos cmp ts m]? = some t := by
      rw [Array.getElem?_toList, hp]
    simp only [hp']
    split
    · split
      · rw [Array.toList_eraseIdx]
      · rw [Array.toList_set]
    · split
      · rfl
      · rw [Array.toList_insertIdx]
  · rename_i hp
    have hp' : ts.toList[searchPos cmp ts m]? = none := by
      rw [Array.getElem?_toList, hp]
    simp only [hp']
    split
    · rfl
    · rw [Array.toList_push]

/-! # Merge -/

section Merge

variable [Zero R] [DecidableEq R] (f : R → R → R)

/-- The coefficient a merge stores, from the coefficients of its inputs. -/
def mergeOpt : Option R → Option R → Option R
  | none, b => b
  | some a, none => some a
  | some a, some b => if f a b = 0 then none else some (f a b)

variable {f}

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem fst_mem_merge {l₁ l₂ : List (Mono n × R)} {t : Mono n × R}
    (ht : t ∈ merge cmp f l₁ l₂) :
    (∃ u ∈ l₁, t.1 = u.1) ∨ ∃ u ∈ l₂, t.1 = u.1 := by
  induction l₁, l₂ using merge.induct cmp f with
  | case1 ys =>
      rw [merge] at ht
      exact Or.inr ⟨t, ht, rfl⟩
  | case2 x xs =>
      rw [merge] at ht
      exact Or.inl ⟨t, ht, rfl⟩
  | case3 x xs y ys h ih =>
      simp only [merge, h] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      · rcases ih ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, e⟩
        · exact Or.inr ⟨u, hu, e⟩
  | case4 x xs y ys h ih =>
      simp only [merge, h] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
      · rcases ih ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · exact Or.inl ⟨u, hu, e⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, e⟩
  | case5 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_true] at ht
      rcases ih ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, e⟩
      · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, e⟩
  | case6 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_false] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
      · rcases ih ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, e⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, e⟩

omit [Std.LawfulEqCmp cmp] in
theorem sorted_merge {l₁ l₂ : List (Mono n × R)} (h₁ : Sorted cmp l₁)
    (h₂ : Sorted cmp l₂) : Sorted cmp (merge cmp f l₁ l₂) := by
  induction l₁, l₂ using merge.induct cmp f with
  | case1 ys => rw [merge]; exact h₂
  | case2 x xs => rw [merge]; exact h₁
  | case3 x xs y ys h ih =>
      simp only [merge, h]
      rw [sorted_cons] at h₁
      refine sorted_cons.mpr ⟨?_, ih h₁.2 h₂⟩
      intro t ht
      rcases fst_mem_merge ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · rw [e]; exact h₁.1 u hu
      · rw [e]
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h
        · exact Std.TransCmp.lt_trans h ((sorted_cons.mp h₂).1 u hu)
  | case4 x xs y ys h ih =>
      simp only [merge, h]
      rw [sorted_cons] at h₂
      refine sorted_cons.mpr ⟨?_, ih h₁ h₂.2⟩
      have hyx := Std.OrientedCmp.lt_of_gt h
      intro t ht
      rcases fst_mem_merge ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · rw [e]
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hyx
        · exact Std.TransCmp.lt_trans hyx ((sorted_cons.mp h₁).1 u hu)
      · rw [e]; exact h₂.1 u hu
  | case5 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_true]
      exact ih (sorted_cons.mp h₁).2 (sorted_cons.mp h₂).2
  | case6 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_false]
      rw [sorted_cons] at h₁ h₂
      refine sorted_cons.mpr ⟨?_, ih h₁.2 h₂.2⟩
      intro t ht
      rcases fst_mem_merge ht with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · rw [e]; exact h₁.1 u hu
      · rw [e]; exact Std.TransCmp.lt_of_eq_of_lt h (h₂.1 u hu)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem nonzero_merge {l₁ l₂ : List (Mono n × R)} (z₁ : ∀ t ∈ l₁, t.2 ≠ 0)
    (z₂ : ∀ t ∈ l₂, t.2 ≠ 0) : ∀ t ∈ merge cmp f l₁ l₂, t.2 ≠ 0 := by
  induction l₁, l₂ using merge.induct cmp f with
  | case1 ys => rw [merge]; exact z₂
  | case2 x xs => rw [merge]; exact z₁
  | case3 x xs y ys h ih =>
      simp only [merge, h]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact z₁ _ List.mem_cons_self
      · exact ih (fun u hu => z₁ u (List.mem_cons_of_mem _ hu)) z₂ t ht
  | case4 x xs y ys h ih =>
      simp only [merge, h]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact z₂ _ List.mem_cons_self
      · exact ih z₁ (fun u hu => z₂ u (List.mem_cons_of_mem _ hu)) t ht
  | case5 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_true]
      exact ih (fun u hu => z₁ u (List.mem_cons_of_mem _ hu))
        (fun u hu => z₂ u (List.mem_cons_of_mem _ hu))
  | case6 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_false]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hz
      · exact ih (fun u hu => z₁ u (List.mem_cons_of_mem _ hu))
          (fun u hu => z₂ u (List.mem_cons_of_mem _ hu)) t ht

/-- The coefficient a merge stores. -/
theorem get?_merge {l₁ l₂ : List (Mono n × R)} (h₁ : Sorted cmp l₁)
    (h₂ : Sorted cmp l₂) (k : Mono n) :
    get? cmp k (merge cmp f l₁ l₂) = mergeOpt f (get? cmp k l₁) (get? cmp k l₂) := by
  induction l₁, l₂ using merge.induct cmp f with
  | case1 ys => rw [merge]; rfl
  | case2 x xs =>
      rw [merge]
      cases get? cmp k (x :: xs) <;> rfl
  | case3 x xs y ys h ih =>
      simp only [merge, h]
      rw [sorted_cons] at h₁
      rw [get?_cons, get?_cons, ih h₁.2 h₂]
      by_cases hk : k = x.1
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl,
          get?_eq_none_of_lt (l := y :: ys) (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact h
            · exact Std.TransCmp.lt_trans h ((sorted_cons.mp h₂).1 u hu))]
        rfl
      · rw [ite_eq_right hk, ite_eq_right hk]
  | case4 x xs y ys h ih =>
      simp only [merge, h]
      rw [sorted_cons] at h₂
      have hyx := Std.OrientedCmp.lt_of_gt h
      rw [get?_cons, get?_cons (t := y), ih h₁ h₂.2]
      by_cases hk : k = y.1
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl,
          get?_eq_none_of_lt (l := x :: xs) (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hyx
            · exact Std.TransCmp.lt_trans hyx ((sorted_cons.mp h₁).1 u hu))]
        rfl
      · rw [ite_eq_right hk, ite_eq_right hk]
  | case5 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_true]
      rw [sorted_cons] at h₁ h₂
      have hxy : x.1 = y.1 := Std.LawfulEqCmp.eq_of_compare h
      rw [ih h₁.2 h₂.2, get?_cons, get?_cons]
      by_cases hk : k = x.1
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left hxy, get?_eq_none_of_lt h₁.1,
          get?_eq_none_of_lt (fun u hu => hxy ▸ h₂.1 u hu)]
        simp [mergeOpt, hz]
      · rw [ite_eq_right hk, ite_eq_right (hxy ▸ hk)]
  | case6 x xs y ys h hz ih =>
      simp only [merge, h, hz, ite_false]
      rw [sorted_cons] at h₁ h₂
      have hxy : x.1 = y.1 := Std.LawfulEqCmp.eq_of_compare h
      rw [get?_cons, ih h₁.2 h₂.2, get?_cons, get?_cons]
      by_cases hk : k = x.1
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hxy]
        simp [mergeOpt, hz]
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (hxy ▸ hk)]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem merge_nil_right (l : List (Mono n × R)) : merge cmp f l [] = l := by
  cases l <;> simp [merge]

variable (cmp) in
/-- Linear merge of two term arrays from positions `i` and `j`, pushing onto
`out`: the compiled form of `merge`. -/
def mergeArr (f : R → R → R) (a b : Array (Mono n × R)) (i j : Nat)
    (out : Array (Mono n × R)) : Array (Mono n × R) :=
  if hi : i < a.size then
    if hj : j < b.size then
      match cmp a[i].1 b[j].1 with
      | .lt => mergeArr f a b (i + 1) j (out.push a[i])
      | .gt => mergeArr f a b i (j + 1) (out.push b[j])
      | .eq =>
          if f a[i].2 b[j].2 = 0 then mergeArr f a b (i + 1) (j + 1) out
          else mergeArr f a b (i + 1) (j + 1) (out.push (a[i].1, f a[i].2 b[j].2))
    else out ++ a.extract i a.size
  else out ++ b.extract j b.size
termination_by (a.size - i) + (b.size - j)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem drop_toList_cons {α : Type _} (a : Array α) {i : Nat} (h : i < a.size) :
    a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (h := by simpa using h)]
  simp

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem toList_mergeArr (f : R → R → R) (a b : Array (Mono n × R)) (i j : Nat)
    (out : Array (Mono n × R)) :
    (mergeArr cmp f a b i j out).toList =
      out.toList ++ merge cmp f (a.toList.drop i) (b.toList.drop j) := by
  fun_induction mergeArr cmp f a b i j out with
  | case1 i j out hi hj h ih =>
      rw [drop_toList_cons b hj] at ih
      rw [ih, drop_toList_cons a hi, drop_toList_cons b hj]
      simp [merge, h]
  | case2 i j out hi hj h ih =>
      rw [drop_toList_cons a hi] at ih
      rw [ih, drop_toList_cons a hi, drop_toList_cons b hj]
      simp [merge, h]
  | case3 i j out hi hj h hz ih =>
      rw [ih, drop_toList_cons a hi, drop_toList_cons b hj]
      simp [merge, h, hz]
  | case4 i j out hi hj h hz ih =>
      rw [ih, drop_toList_cons a hi, drop_toList_cons b hj]
      simp [merge, h, hz]
  | case5 i j out hi hj =>
      rw [List.drop_eq_nil_of_le (as := b.toList) (by simpa using Nat.le_of_not_lt hj),
        merge_nil_right]
      simp [List.take_of_length_le]
  | case6 i j out hi =>
      rw [List.drop_eq_nil_of_le (as := a.toList) (by simpa using Nat.le_of_not_lt hi)]
      simp [merge, List.take_of_length_le]

end Merge

/-! # Sort and combine -/

section Combine

variable [Zero R] [Add R] [DecidableEq R]

theorem combineRun_spec {l : List (Mono n × R)} {e : Mono n} {acc : R}
    (hs : WeaklySorted cmp l) (hge : ∀ t ∈ l, (cmp e t.1).isLE) :
    Sorted cmp (combineRun cmp e acc l) ∧
      (∀ t ∈ combineRun cmp e acc l, t.2 ≠ 0) ∧
      ∀ t ∈ combineRun cmp e acc l, (cmp e t.1).isLE := by
  induction l generalizing e acc with
  | nil =>
      simp only [combineRun]
      split
      · simp
      · rename_i h
        refine ⟨by simp, ?_, ?_⟩
        · simpa using h
        · simp [Std.ReflCmp.isLE_rfl]
  | cons t ts ih =>
      replace hs := List.pairwise_cons.mp hs
      have het := hge t List.mem_cons_self
      simp only [combineRun]
      by_cases hte : cmp t.1 e = .eq
      · rw [ite_eq_left hte]
        have h : t.1 = e := Std.LawfulEqCmp.eq_of_compare hte
        exact ih hs.2 (fun u hu => h ▸ hs.1 u hu)
      · rw [ite_eq_right hte]
        have hlt : cmp e t.1 = .lt := by
          cases hc : cmp e t.1 with
          | lt => rfl
          | eq => exact absurd (Std.OrientedCmp.eq_symm hc) hte
          | gt => rw [hc] at het; cases het
        obtain ⟨hpw, hnz, hge'⟩ := ih (e := t.1) (acc := 0 + t.2) hs.2 hs.1
        by_cases hacc : acc = 0
        · rw [ite_eq_left hacc]
          exact ⟨hpw, hnz, fun u hu => Std.TransCmp.isLE_trans het (hge' u hu)⟩
        · rw [ite_eq_right hacc]
          refine ⟨sorted_cons.mpr
            ⟨fun u hu => Std.TransCmp.lt_of_lt_of_isLE hlt (hge' u hu), hpw⟩, ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hacc
            · exact hnz u hu
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact Std.ReflCmp.isLE_rfl
            · exact Std.TransCmp.isLE_trans het (hge' u hu)

theorem get?_combineRun {l : List (Mono n × R)} {e : Mono n} {acc : R}
    (hs : WeaklySorted cmp l) (hge : ∀ t ∈ l, (cmp e t.1).isLE) (k : Mono n) :
    get? cmp k (combineRun cmp e acc l) =
      if k = e then
        opt ((l.filter (fun t => t.1 = e)).foldl (fun a t => a + t.2) acc)
      else opt (sumAt k l) := by
  induction l generalizing e acc with
  | nil =>
      simp only [combineRun, List.filter_nil, List.foldl_nil, sumAt]
      by_cases hk : k = e
      · subst hk
        rw [ite_eq_left rfl]
        unfold opt
        split <;> simp [get?]
      · rw [ite_eq_right hk]
        unfold opt
        split <;> simp [get?, hk]
  | cons t ts ih =>
      replace hs := List.pairwise_cons.mp hs
      have het := hge t List.mem_cons_self
      simp only [combineRun]
      by_cases hte : cmp t.1 e = .eq
      · rw [ite_eq_left hte]
        have h : t.1 = e := Std.LawfulEqCmp.eq_of_compare hte
        rw [ih hs.2 (fun u hu => h ▸ hs.1 u hu)]
        by_cases hk : k = e
        · rw [ite_eq_left hk, ite_eq_left hk, List.filter_cons_of_pos (by simpa using h),
            List.foldl_cons]
        · rw [ite_eq_right hk, ite_eq_right hk, sumAt, sumAt,
            List.filter_cons_of_neg (by simpa [h] using fun h' => hk h'.symm)]
      · rw [ite_eq_right hte]
        have hne : t.1 ≠ e := fun h => hte (h ▸ Std.ReflCmp.compare_self)
        have hlt : cmp e t.1 = .lt := by
          cases hc : cmp e t.1 with
          | lt => rfl
          | eq => exact absurd (Std.OrientedCmp.eq_symm hc) hte
          | gt => rw [hc] at het; cases het
        have hnil : ts.filter (fun u => u.1 = e) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu he
          have := Std.TransCmp.lt_of_lt_of_isLE hlt (hs.1 u hu)
          rw [of_decide_eq_true he, Std.ReflCmp.compare_self (cmp := cmp)] at this
          cases this
        have ih' := ih (e := t.1) (acc := 0 + t.2) hs.2 hs.1
        have hfe : (t :: ts).filter (fun u => u.1 = e) = [] := by
          rw [List.filter_cons_of_neg (by simpa using hne), hnil]
        have hsum : ∀ k, k ≠ e → opt (sumAt k (t :: ts)) =
            if k = t.1 then
              opt ((ts.filter (fun u => u.1 = t.1)).foldl (fun a u => a + u.2) (0 + t.2))
            else opt (sumAt k ts) := by
          intro k _
          by_cases hk : k = t.1
          · subst hk
            rw [ite_eq_left rfl, sumAt, List.filter_cons_of_pos (by simp), List.foldl_cons]
          · rw [ite_eq_right hk, sumAt, sumAt,
              List.filter_cons_of_neg (by simpa using fun h => hk h.symm)]
        by_cases hacc : acc = 0
        · rw [ite_eq_left hacc, ih']
          by_cases hk : k = e
          · subst hk
            rw [ite_eq_left rfl, ite_eq_right (fun h => hne h.symm), hfe, List.foldl_nil,
              hacc, sumAt, hnil]
            rfl
          · rw [ite_eq_right hk, hsum k hk]
        · rw [ite_eq_right hacc, get?_cons]
          by_cases hk : k = e
          · subst hk
            rw [ite_eq_left rfl, ite_eq_left rfl, hfe, List.foldl_nil]
            simp [opt, hacc]
          · rw [ite_eq_right hk, ite_eq_right hk, ih', hsum k hk]

theorem sorted_combine {l : List (Mono n × R)} (hs : WeaklySorted cmp l) :
    Sorted cmp (combine cmp l) := by
  cases l with
  | nil => exact List.Pairwise.nil
  | cons t ts =>
      replace hs := List.pairwise_cons.mp hs
      exact (combineRun_spec hs.2 hs.1).1

theorem nonzero_combine {l : List (Mono n × R)} (hs : WeaklySorted cmp l) :
    ∀ t ∈ combine cmp l, t.2 ≠ 0 := by
  cases l with
  | nil => simp [combine]
  | cons t ts =>
      replace hs := List.pairwise_cons.mp hs
      exact (combineRun_spec hs.2 hs.1).2.1

theorem get?_combine {l : List (Mono n × R)} (hs : WeaklySorted cmp l) (k : Mono n) :
    get? cmp k (combine cmp l) = opt (sumAt k l) := by
  cases l with
  | nil => simp [combine, get?, opt, sumAt]
  | cons t ts =>
      replace hs := List.pairwise_cons.mp hs
      simp only [combine]
      rw [get?_combineRun hs.2 hs.1]
      by_cases hk : k = t.1
      · subst hk
        rw [ite_eq_left rfl, sumAt, List.filter_cons_of_pos (by simp), List.foldl_cons]
      · rw [ite_eq_right hk, sumAt, sumAt,
          List.filter_cons_of_neg (by simpa using fun h => hk h.symm)]

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [DecidableEq R] in
theorem le_trans' (a b c : Mono n × R) :
    le cmp a b → le cmp b c → le cmp a c := by
  simp only [le]
  exact Std.TransCmp.isLE_trans

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [DecidableEq R] in
theorem le_total' (a b : Mono n × R) : (le cmp a b || le cmp b a) = true := by
  simp only [le, Bool.or_eq_true]
  cases h : cmp a.1 b.1 with
  | lt => exact Or.inl rfl
  | eq => exact Or.inl rfl
  | gt => exact Or.inr (by rw [Std.OrientedCmp.lt_of_gt h]; rfl)

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [DecidableEq R] in
theorem weaklySorted_mergeSort (l : List (Mono n × R)) :
    WeaklySorted cmp (l.mergeSort (le cmp)) :=
  List.pairwise_mergeSort le_trans' le_total' l

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [DecidableEq R] in
/-- The sort is stable: it keeps the order of the terms at each monomial. -/
theorem filter_mergeSort (l : List (Mono n × R)) (k : Mono n) :
    (l.mergeSort (le cmp)).filter (fun t => t.1 = k) = l.filter (fun t => t.1 = k) := by
  have hpw : (l.filter (fun t => t.1 = k)).Pairwise (fun a b => le cmp a b = true) := by
    have hmem : ∀ t ∈ l.filter (fun t => t.1 = k), t.1 = k := by
      intro t ht
      simpa using (List.mem_filter.mp ht).2
    refine List.pairwise_of_forall_mem_list ?_
    intro a ha b hb
    simp only [le, hmem a ha, hmem b hb]
    exact Std.ReflCmp.isLE_rfl
  have hsub := List.sublist_mergeSort le_trans' le_total' hpw (List.filter_sublist (l := l))
  have hsub2 : (l.filter (fun t => t.1 = k)).Sublist
      ((l.mergeSort (le cmp)).filter (fun t => t.1 = k)) := by
    have := hsub.filter (fun t => t.1 = k)
    rwa [List.filter_eq_self.mpr (fun a ha => (List.mem_filter.mp ha).2)] at this
  have hperm := (List.mergeSort_perm l (le cmp)).filter (fun t => decide (t.1 = k))
  exact (hsub2.eq_of_length hperm.length_eq.symm).symm

omit [Std.TransCmp cmp] [Zero R] [Add R] [DecidableEq R] in
/-- A weakly increasing list with distinct monomials strictly increases. -/
theorem sorted_of_weaklySorted {l : List (Mono n × R)} (hw : WeaklySorted cmp l)
    (hd : (l.map Prod.fst).Nodup) : Sorted cmp l := by
  rw [List.Nodup, List.pairwise_map] at hd
  refine (hw.and hd).imp ?_
  rintro a b ⟨hle, hne⟩
  cases h : cmp a.1 b.1 with
  | lt => rfl
  | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare h) hne
  | gt => rw [h] at hle; cases hle

omit [Zero R] [Add R] [DecidableEq R] in
/-- Sorting a list with distinct monomials gives a strictly increasing list. -/
theorem sorted_mergeSort {l : List (Mono n × R)} (hd : (l.map Prod.fst).Nodup) :
    Sorted cmp (l.mergeSort (le cmp)) :=
  sorted_of_weaklySorted (weaklySorted_mergeSort l)
    ((List.mergeSort_perm l (le cmp)).map Prod.fst |>.nodup_iff.mpr hd)

/-- Sort-and-combine builds the same list as insertion. -/
theorem sortCombine_eq_ofList (ts : List (Mono n × R)) :
    sortCombine cmp ts = ofList cmp ts := by
  apply ext (sorted_combine (weaklySorted_mergeSort ts)) (sorted_ofList ts)
  intro k
  rw [get?_combine (weaklySorted_mergeSort ts), get?_ofList, sumAt, sumAt,
    filter_mergeSort]
  rfl

variable (cmp) in
/-- Linear check that adjacent terms increase weakly. -/
def chainLE : List (Mono n × R) → Bool
  | a :: b :: l => le cmp a b && chainLE (b :: l)
  | _ => true

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [DecidableEq R] in
theorem weaklySorted_of_chainLE :
    ∀ {l : List (Mono n × R)}, chainLE cmp l = true → WeaklySorted cmp l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
      simp only [chainLE, Bool.and_eq_true] at h
      have ih := weaklySorted_of_chainLE h.2
      refine List.Pairwise.cons ?_ ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact le_trans' a b x h.1 (List.rel_of_pairwise_cons ih hx)

omit [Std.LawfulEqCmp cmp] in
/-- Combining a weakly increasing list needs no sort. -/
theorem sortCombine_of_chainLE {ts : List (Mono n × R)} (h : chainLE cmp ts = true) :
    sortCombine cmp ts = combine cmp ts := by
  unfold sortCombine
  rw [List.mergeSort_of_pairwise (le := le cmp) (weaklySorted_of_chainLE h)]

end Combine

end Hex.MvPoly.Terms
