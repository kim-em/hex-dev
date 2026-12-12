/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Install.Scan

@[expose] public section

/-! The group pass of the installation plan.

The distinct LCMs are visited in strictly increasing term order
(`sortGroups_sorted`). A group is flagged dominated exactly when another
distinct LCM divides its LCM (`dominated_iff`, Gebauer–Möller criterion M),
although the plan only tests the earlier non-dominated LCMs; `testedIn_eq`
describes the tested-divisor count. `groupFold` gives the group words. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

/-! Group pass semantics. -/

section Groups
variable {arity : Nat} (less : Array Nat → Array Nat → Bool) (V : Array (Array Nat))

/-- Another distinct LCM divides the LCM of group `g`. -/
def dom (g : Nat) : Bool := (List.range V.size).any fun h => h != g && divides V[h]! V[g]!

/-- The group indices in the plan's sorted order. -/
def sortGroups : List Nat := (List.range V.size).mergeSort fun g h => !less V[h]! V[g]!

/-- The tested-divisor count of `g` against a list of earlier minimal groups. -/
def testedIn (mins : List Nat) (g : Nat) : Nat :=
  (mins.findIdx? fun h => divides V[h]! V[g]!).getD mins.length

/-- The three words of the `j`th sorted group. -/
def entry (reps : Array Nat) (repProduct : Array Bool) (S : List Nat) (j : Nat) : List Nat :=
  [reps[S[j]!]!, testedIn V ((S.take j).filter fun h => !dom V h) S[j]!,
    (if repProduct[S[j]!]! = true then 1 else 0) + if dom V S[j]! = true then 2 else 0]

/-- Distinct LCM vectors of length `arity`. -/
structure Distinct (arity : Nat) (V : Array (Array Nat)) : Prop where
  size : ∀ g < V.size, V[g]!.size = arity
  nodup : V.toList.Nodup

variable {less V}
variable {cmp : Hex.Mono arity → Hex.Mono arity → Ordering} [Hex.IsMonomialOrder cmp]

theorem Distinct.ne (hV : Distinct arity V) {g h : Nat} (hg : g < V.size) (hh : h < V.size)
    (hne : g ≠ h) : V[g]! ≠ V[h]! := by
  intro he
  rw [getElem!_pos V g hg, getElem!_pos V h hh] at he
  have := (List.Nodup.getElem_inj_iff hV.nodup (i := g) (j := h) (hi := by simpa using hg)
    (hj := by simpa using hh)).1 (by simpa using he)
  exact hne this

private theorem swap_ne_lt (o : Ordering) : o.swap ≠ .lt ↔ o.isLE = true := by
  cases o <;> decide

theorem less_asymm (hless : Agrees less arity cmp) (hV : Distinct arity V) {g h : Nat}
    (hg : g < V.size) (hh : h < V.size) (h1 : less V[g]! V[h]! = true) : less V[h]! V[g]! = false := by
  rw [hless _ _ (hV.size g hg) (hV.size h hh)] at h1
  rw [hless _ _ (hV.size h hh) (hV.size g hg), Std.OrientedCmp.eq_swap (cmp := cmp)]
  simp only [beq_iff_eq] at h1
  simp [h1]

theorem less_irrefl (hless : Agrees less arity cmp) (hV : Distinct arity V) {g : Nat}
    (hg : g < V.size) : less V[g]! V[g]! = false := by
  rw [hless _ _ (hV.size g hg) (hV.size g hg), Std.ReflCmp.compare_self (cmp := cmp)]
  rfl

theorem less_total (hless : Agrees less arity cmp) (hV : Distinct arity V) {g h : Nat}
    (hg : g < V.size) (hh : h < V.size) (hne : g ≠ h) :
    less V[g]! V[h]! = true ∨ less V[h]! V[g]! = true := by
  rw [hless _ _ (hV.size g hg) (hV.size h hh), hless _ _ (hV.size h hh) (hV.size g hg),
    Std.OrientedCmp.eq_swap (cmp := cmp) (a := monoOf arity V[h]!)]
  cases hc : cmp (monoOf arity V[g]!) (monoOf arity V[h]!)
  · simp
  · exact absurd (monoOf_inj (hV.size g hg) (hV.size h hh) (Std.LawfulEqCmp.eq_of_compare hc))
      (hV.ne hg hh hne)
  · simp

theorem le_trans (hless : Agrees less arity cmp) (hV : Distinct arity V) {g h k : Nat}
    (hg : g < V.size) (hh : h < V.size) (hk : k < V.size)
    (h1 : (!less V[h]! V[g]!) = true) (h2 : (!less V[k]! V[h]!) = true) :
    (!less V[k]! V[g]!) = true := by
  rw [hless _ _ (hV.size h hh) (hV.size g hg)] at h1
  rw [hless _ _ (hV.size k hk) (hV.size h hh)] at h2
  rw [hless _ _ (hV.size k hk) (hV.size g hg)]
  rw [Std.OrientedCmp.eq_swap (cmp := cmp)] at h1 h2 ⊢
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1 h2 ⊢
  rw [← ne_eq, swap_ne_lt] at h1 h2 ⊢
  exact Std.TransCmp.isLE_trans h1 h2

theorem sortGroups_perm : (sortGroups less V).Perm (List.range V.size) :=
  List.mergeSort_perm _ _

/-- The sorted groups are strictly increasing in the term order. -/
theorem sortGroups_sorted (hless : Agrees less arity cmp) (hV : Distinct arity V) :
    (sortGroups less V).Pairwise fun g h => less V[g]! V[h]! = true := by
  let r : {g // g ∈ List.range V.size} → {g // g ∈ List.range V.size} → Bool :=
    fun a b => !less V[b.1]! V[a.1]!
  have hmap := List.map_mergeSort (l := (List.range V.size).attach) (f := Subtype.val) (r := r)
    (s := fun g h => !less V[h]! V[g]!) (fun _ _ _ _ => rfl)
  rw [List.attach_map_subtype_val] at hmap
  have hs : sortGroups less V = ((List.range V.size).attach.mergeSort r).map Subtype.val := by
    rw [hmap]; rfl
  have hpw : ((List.range V.size).attach.mergeSort r).Pairwise fun a b => r a b = true := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      exact le_trans hless hV (List.mem_range.1 a.2) (List.mem_range.1 b.2) (List.mem_range.1 c.2) h1 h2
    · intro a b
      by_cases hab : a.1 = b.1
      · simp [r, hab, less_irrefl hless hV (List.mem_range.1 b.2)]
      · rcases less_total hless hV (List.mem_range.1 a.2) (List.mem_range.1 b.2) hab with h | h
        · simp [r, less_asymm hless hV (List.mem_range.1 a.2) (List.mem_range.1 b.2) h]
        · simp [r, less_asymm hless hV (List.mem_range.1 b.2) (List.mem_range.1 a.2) h]
  have hnd : (sortGroups less V).Nodup := sortGroups_perm.nodup_iff.2 List.nodup_range
  rw [hs] at hnd ⊢
  rw [List.pairwise_map]
  have hnd' := (List.nodup_iff_pairwise_ne.1 hnd)
  rw [List.pairwise_map] at hnd'
  refine (hpw.and hnd').imp_of_mem ?_
  intro a b ha hb ⟨h1, h2⟩
  rcases less_total hless hV (List.mem_range.1 a.2) (List.mem_range.1 b.2) h2 with h | h
  · exact h
  · simp [r, h] at h1

theorem dom_eq_true {g : Nat} :
    dom V g = true ↔ ∃ h < V.size, h ≠ g ∧ divides V[h]! V[g]! = true := by
  simp [dom]

theorem divides_trans {x y z : Array Nat} (hxy : x.size = y.size)
    (h1 : divides x y = true) (h2 : divides y z = true) : divides x z = true := by
  rw [divides_eq_true] at *
  intro i hi
  exact Nat.le_trans (h1 i hi) (h2 i (hxy ▸ hi))

theorem divides_antisymm {x y : Array Nat} (hxy : x.size = y.size)
    (h1 : divides x y = true) (h2 : divides y x = true) : x = y := by
  rw [divides_eq_true] at h1 h2
  apply Array.ext hxy
  intro i hx hy
  have := h1 i hx
  have := h2 i hy
  rw [getElem!_pos x i hx, getElem!_pos y i hy] at *
  omega

/-- Every proper divisor among the groups lies above a non-dominated one. -/
theorem exists_minimal (cmp : Hex.Mono arity → Hex.Mono arity → Ordering) [Hex.IsMonomialOrder cmp]
    (hV : Distinct arity V) {g : Nat} (hg : g < V.size) :
    ∀ h < V.size, h ≠ g → divides V[h]! V[g]! = true →
      ∃ h' < V.size, dom V h' = false ∧ h' ≠ g ∧ divides V[h']! V[g]! = true := by
  suffices ∀ X : Hex.Mono arity, ∀ h < V.size, monoOf arity V[h]! = X → h ≠ g →
      divides V[h]! V[g]! = true →
      ∃ h' < V.size, dom V h' = false ∧ h' ≠ g ∧ divides V[h']! V[g]! = true from
    fun h hh => this _ h hh rfl
  intro X
  induction X using (Hex.IsMonomialOrder.wf (cmp := cmp)).induction with
  | _ X ih =>
    intro h hh hX hne hdiv
    cases hd : dom V h
    · exact ⟨h, hh, hd, hne, hdiv⟩
    · obtain ⟨k, hk, hkh, hkdiv⟩ := dom_eq_true.1 hd
      have hsz : V[k]!.size = V[h]!.size := (hV.size k hk).trans (hV.size h hh).symm
      have hkg : k ≠ g := by
        rintro rfl
        exact hV.ne hh hk hne (divides_antisymm hsz.symm hdiv hkdiv)
      have hlt := cmp_lt_of_divides cmp (hV.size k hk) (hV.size h hh) hkdiv (hV.ne hk hh hkh)
      exact ih _ (hX ▸ hlt) k hk rfl hkg (divides_trans hsz hkdiv hdiv)

/-- A sorted group is dominated exactly when an earlier minimal group divides it. -/
theorem dominated_iff (hless : Agrees less arity cmp) (hV : Distinct arity V) {j : Nat}
    (hj : j < (sortGroups less V).length) :
    (∃ h ∈ ((sortGroups less V).take j).filter (fun h => !dom V h),
        divides V[h]! V[(sortGroups less V)[j]]! = true) ↔
      dom V (sortGroups less V)[j] = true := by
  have hperm := sortGroups_perm (less := less) (V := V)
  have hnd : (sortGroups less V).Nodup := hperm.nodup_iff.2 List.nodup_range
  have hmem : ∀ x ∈ sortGroups less V, x < V.size := fun x hx => List.mem_range.1 (hperm.subset hx)
  have hgj : (sortGroups less V)[j] < V.size := hmem _ (List.getElem_mem hj)
  constructor
  · rintro ⟨h, hh, hdiv⟩
    obtain ⟨hh, -⟩ := List.mem_filter.1 hh
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hh
    refine dom_eq_true.2 ⟨_, hmem _ (List.getElem_mem _), ?_, hdiv⟩
    intro he
    have := (List.Nodup.getElem_inj_iff hnd).1 he
    omega
  · intro hd
    obtain ⟨h, hh, hne, hdiv⟩ := dom_eq_true.1 hd
    obtain ⟨h', hh', hd', hne', hdiv'⟩ := exists_minimal cmp hV hgj h hh hne hdiv
    refine ⟨h', List.mem_filter.2 ⟨?_, by simp [hd']⟩, hdiv'⟩
    have hlt := cmp_lt_of_divides cmp (hV.size h' hh') (hV.size _ hgj) hdiv' (hV.ne hh' hgj hne')
    have hless' : less V[h']! V[(sortGroups less V)[j]]! = true := by
      rw [hless _ _ (hV.size h' hh') (hV.size _ hgj), hlt]; rfl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hperm.symm.subset (List.mem_range.2 hh'))
    apply List.mem_take_iff_getElem.2 ⟨i, ?_, rfl⟩
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · omega
    · exact absurd rfl hne'
    · have := List.pairwise_iff_getElem.1 (sortGroups_sorted hless hV) j i hj hi hij
      rw [less_asymm hless hV hgj hh' this] at hless'
      exact absurd hless' (by simp)

theorem testedIn_lt {mins : List Nat} {g : Nat} :
    testedIn V mins g < mins.length ↔ ∃ h ∈ mins, divides V[h]! V[g]! = true := by
  unfold testedIn
  cases hf : mins.findIdx? (fun h => divides V[h]! V[g]!) with
  | none =>
    rw [List.findIdx?_eq_none_iff] at hf
    simp only [Option.getD_none, Nat.lt_irrefl, false_iff, not_exists, not_and]
    intro h hh hd
    simp [hf h hh] at hd
  | some i =>
    obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
    simp only [Option.getD_some, hi, true_iff]
    exact ⟨_, List.getElem_mem hi, hp⟩

/-- The tested-divisor count is the number of earlier minimal groups, in
increasing order, before the first whose LCM divides that of `g`. -/
theorem testedIn_eq (mins : List Nat) (g : Nat) :
    testedIn V mins g = (mins.takeWhile fun h => !divides V[h]! V[g]!).length := by
  unfold testedIn
  induction mins with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx?_cons, List.takeWhile_cons]
    cases h : divides V[a]! V[g]!
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons, ← ih]
      cases List.findIdx? (fun h => divides V[h]! V[g]!) l <;> rfl
    · simp

theorem encode_append_list (l l' : List Nat) : encode (l ++ l') = l'.foldl push32 (encode l) := by
  simp [encode, List.foldl_append]

/-- The group pass after `j` sorted groups. -/
theorem groupFold (hless : Agrees less arity cmp) (hV : Distinct arity V) (reps : Array Nat)
    (repProduct : Array Bool) {j : Nat} (hj : j ≤ (sortGroups less V).length) :
    ((sortGroups less V).take j).foldl (fun t g => groupStep V reps repProduct g t)
        (#[], ByteArray.empty) =
      ((((sortGroups less V).take j).filter fun h => !dom V h).toArray,
        encode ((List.range j).flatMap (entry V reps repProduct (sortGroups less V)))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < (sortGroups less V).length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, List.foldl_append,
      ih (by omega), List.foldl_cons, List.foldl_nil]
    have hdom := dominated_iff hless hV hj'
    have ht := testedIn_lt (V := V)
      (mins := ((sortGroups less V).take j).filter fun h => !dom V h) (g := (sortGroups less V)[j])
    rw [hdom] at ht
    unfold groupStep
    simp only [List.findIdx?_toArray, List.size_toArray]
    change (_, _) = _
    have htt : ((List.findIdx? (fun h => divides V[h]! V[(sortGroups less V)[j]]!)
        (((sortGroups less V).take j).filter fun h => !dom V h)).getD
        (((sortGroups less V).take j).filter fun h => !dom V h).length) =
        testedIn V (((sortGroups less V).take j).filter fun h => !dom V h) (sortGroups less V)[j] := rfl
    rw [htt]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, encode_append_list, List.filter_append, List.filter_cons, List.filter_nil,
      entry, getElem!_pos (sortGroups less V) j hj', List.foldl_cons, List.foldl_nil]
    by_cases hd : dom V (sortGroups less V)[j] = true
    · have : testedIn V (((sortGroups less V).take j).filter fun h => !dom V h)
          (sortGroups less V)[j] < (((sortGroups less V).take j).filter fun h => !dom V h).length :=
        ht.2 hd
      simp [hd, this]
    · have : ¬ testedIn V (((sortGroups less V).take j).filter fun h => !dom V h)
          (sortGroups less V)[j] < (((sortGroups less V).take j).filter fun h => !dom V h).length :=
        fun h => hd (ht.1 h)
      simp [hd, this]

end Groups

end HexGroebnerTheory.Refines.Install
