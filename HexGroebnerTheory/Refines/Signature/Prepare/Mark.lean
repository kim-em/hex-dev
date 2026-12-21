/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebner.Signature.Symbolic
public import Mathlib.Order.Basic

@[expose] public section

/-! Sorting the rows of a signature round and marking repeated signatures.

`prepare` sorts the row indices by `mergeSort` (natively, `sortPositions_toList`)
under a comparison that is the
order of a key (the decoded label), then marks a row `duplicate` when its key
equals that of the row before it (`mark_spec`). `mergeSort` is stable
(`sort_spec`): indices of equal key keep their increasing order. With the
selected rows first and of pairwise distinct keys, a selected row is never a
duplicate (`sorted_spec`). -/

namespace HexGroebnerTheory.Refines.Signature.Mark
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Refines.Queue
open scoped List

variable {α : Type*}

/-- Every ordered pair of positions of a list is a sublist. -/
theorem pairwise_sublist : ∀ (L : List α), L.Pairwise (fun x y => [x, y] <+ L)
  | [] => List.Pairwise.nil
  | x :: L => List.pairwise_cons.2 ⟨fun _ hy => List.cons_sublist_cons.2 (List.singleton_sublist.2 hy),
      (pairwise_sublist L).imp fun h => List.sublist_cons_of_sublist x h⟩

/-- In a list without repetition, two elements occur in at most one order. -/
theorem eq_of_pairs {a b : α} : ∀ {L : List α}, L.Nodup → [a, b] <+ L → [b, a] <+ L → a = b
  | [], _, h, _ => by simp at h
  | x :: L, hnd, h1, h2 => by
    rw [List.nodup_cons] at hnd
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r, hr, h1⟩ <;> rcases h2 with h2 | ⟨r', hr', h2⟩
    · exact eq_of_pairs hnd.2 h1 h2
    · simp only [List.cons.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact absurd (h1.subset (by simp)) hnd.1
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact absurd (h2.subset (by simp)) hnd.1
    · simp only [List.cons.injEq] at hr hr'
      rw [hr.1, hr'.1]

/-- Two elements of a strictly increasing list occur in increasing order. -/
theorem pair_sublist {a b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a < b →
    [a, b] <+ l
  | [], _, ha, _, _ => by simp at ha
  | x :: l, hl, ha, hb, hab => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · exact List.cons_sublist_cons.2 (List.singleton_sublist.2 hb')
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (hl.1 a ha') (by omega)
      · exact List.sublist_cons_of_sublist x (pair_sublist hl.2 ha' hb' hab)

/-- `mergeSort` by a key permutes a strictly increasing list into key order,
keeping entries of equal key in increasing order. -/
theorem sort_spec {β : Type*} [LinearOrder β] (key : ℕ → β) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) :
    (l.mergeSort fun a b => decide (key a ≤ key b)).Perm l ∧
      (l.mergeSort fun a b => decide (key a ≤ key b)).Pairwise (fun a b => key a ≤ key b) ∧
      (l.mergeSort fun a b => decide (key a ≤ key b)).Pairwise
        (fun a b => key a = key b → a < b) := by
  have trans : ∀ a b c : ℕ, decide (key a ≤ key b) = true → decide (key b ≤ key c) = true →
      decide (key a ≤ key c) = true := by
    intro a b c h h'; simp only [decide_eq_true_eq] at *; exact h.trans h'
  have total : ∀ a b : ℕ, (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have hperm := List.mergeSort_perm l (fun a b => decide (key a ≤ key b))
  have hnd : (l.mergeSort fun a b => decide (key a ≤ key b)).Nodup :=
    hperm.nodup_iff.2 (hl.imp ne_of_lt)
  refine ⟨hperm, (List.pairwise_mergeSort trans total l).imp (by simp), ?_⟩
  refine (pairwise_sublist _).imp_of_mem fun {a b} ha hb hab he => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · exact absurd hab (List.nodup_iff_sublist.1 hnd a)
  · have h1 := pair_sublist hl (hperm.mem_iff.1 hb) (hperm.mem_iff.1 ha) h
    have h2 := List.pair_sublist_mergeSort trans total (by simp [he]) h1
    exact absurd (eq_of_pairs hnd hab h2) (by omega)

theorem getElem!_push_lt [Inhabited α] {xs : Array α} {x : α} {i : ℕ} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  simp [getElem!_def, Array.getElem?_push_lt h, h]

theorem getElem!_push_eq [Inhabited α] {xs : Array α} {x : α} : (xs.push x)[xs.size]! = x := by
  rw [getElem!_def, Array.getElem?_push_size]

/-- `row` with its `duplicate` flag replaced. -/
abbrev flag (row : Row) (b : Bool) : Row := { row with duplicate := b }

theorem flag_self {row : Row} (h : row.duplicate = false) : row = flag row false := by
  cases row; simp_all [flag]

/-- Whether position `p` of `L` repeats the signature of position `p - 1`. -/
def Repeats (cmp : Sig → Sig → Ordering) (rows : Array Row) (L : List ℕ) (p : ℕ) : Prop :=
  0 < p ∧ cmp rows[L[p - 1]!]!.sig rows[L[p]!]!.sig = .eq

open Classical in
/-- The duplicate-marking loop of `prepare` over the row order `L`: it keeps
the table and support scratch, and its `p`th row is the `L[p]`th row, marked
`duplicate` when it repeats the signature of the row before it. -/
theorem mark_spec {cmp : Sig → Sig → Ordering} {test : Sig → Sig → Bool} {g : Workspace → Workspace}
    (hg : ∀ w, (g w).table = w.table ∧ (g w).support = w.support)
    {rows : Array Row} {L : List ℕ} (hd : ∀ i ∈ L, rows[i]!.duplicate = false)
    (htest : ∀ i ∈ L, ∀ j ∈ L, test rows[i]!.sig rows[j]!.sig = (cmp rows[i]!.sig rows[j]!.sig == .eq))
    {w w' : Workspace} {out : Array Row}
    (h : (forIn (m := Computation) L (#[] : Array Row) fun (i : ℕ) (acc : Array Row) =>
      match acc.back? with
      | some prev =>
        if test prev.sig rows[i]!.sig = true then do
          modify g
          pure (ForInStep.yield (acc.push
            { sig := rows[i]!.sig, polynomial := rows[i]!.polynomial,
              selected := rows[i]!.selected, source := rows[i]!.source,
              multiplier := rows[i]!.multiplier, duplicate := true }))
        else pure (ForInStep.yield (acc.push rows[i]!))
      | _ => pure (ForInStep.yield (acc.push rows[i]!))).run.run w = (.ok out, w')) :
    w'.table = w.table ∧ w'.support = w.support ∧ out.size = L.length ∧
      ∀ p < L.length, out[p]! = flag rows[L[p]!]! (decide (Repeats cmp rows L p)) := by
  have inv := forIn_inv (fun pref (acc : Array Row) t => t.table = w.table ∧
      t.support = w.support ∧ acc.size = pref.length ∧
      ∀ p < pref.length, acc[p]! = flag rows[pref[p]!]! (decide (Repeats cmp rows pref p)))
    ?_ ⟨rfl, rfl, rfl, fun p hp => absurd hp (by simp)⟩ h
  · obtain ⟨h1, h2, h3, h4⟩ := inv
    exact ⟨h1, h2, h3, h4⟩
  intro pref x suff hxs acc t r t' ⟨ht, hs, hsz, hacc⟩ hbody
  have hx : rows[x]!.duplicate = false := hd x (by rw [hxs]; simp)
  -- entries of the extended prefix
  have hget : ∀ p < pref.length, (pref ++ [x])[p]! = pref[p]! := fun p hp => by
    rw [getElem!_pos _ p (by simp; omega), getElem!_pos _ p hp, List.getElem_append_left]
  have hlast : (pref ++ [x])[pref.length]! = x := by
    rw [getElem!_pos _ _ (by simp)]; simp
  have hrep : ∀ p < pref.length, Repeats cmp rows (pref ++ [x]) p ↔ Repeats cmp rows pref p :=
    fun p hp => by unfold Repeats; rw [hget p hp, hget (p - 1) (by omega)]
  have hpush : ∀ (y : Row) (b : Bool), y = flag rows[x]! b →
      (b = true ↔ Repeats cmp rows (pref ++ [x]) pref.length) →
      ∀ p < (pref ++ [x]).length,
        (acc.push y)[p]! = flag rows[(pref ++ [x])[p]!]! (decide (Repeats cmp rows (pref ++ [x]) p)) := by
    intro y b hy hb p hp
    simp only [List.length_append, List.length_singleton] at hp
    rcases Nat.lt_or_ge p pref.length with hp' | hp'
    · rw [getElem!_push_lt (by omega), hacc p hp', hget p hp']
      congr 1
      exact decide_eq_decide.mpr (hrep p hp').symm
    · obtain rfl : p = pref.length := by omega
      rw [← hsz, getElem!_push_eq, hsz, hlast, hy]
      congr 1
      by_cases hr : Repeats cmp rows (pref ++ [x]) acc.size
      · rw [hsz] at hr; simp [hb.2 hr, hr]
      · rw [hsz] at hr
        have : b = false := by cases b <;> simp_all
        simp [this, hr]
  rw [Array.back?_eq_getElem?] at hbody
  rcases Nat.eq_zero_or_pos acc.size with h0 | h0
  · -- the first row
    have hn : acc[acc.size - 1]? = none := by simp [h0]
    rw [hn] at hbody
    simp only [pure_ok] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    refine ⟨ht, hs, by simp [hsz], hpush _ false (flag_self hx) ?_⟩
    simp [Repeats, ← hsz, h0]
  · have hn : acc[acc.size - 1]? = some acc[acc.size - 1]! := by
      rw [getElem!_pos acc _ (by omega)]; simp [show acc.size - 1 < acc.size by omega]
    rw [hn] at hbody
    have hprev : acc[acc.size - 1]!.sig = rows[(pref ++ [x])[pref.length - 1]!]!.sig := by
      rw [hacc _ (by omega), hget _ (by omega), hsz]
    have hy : (pref ++ [x])[pref.length - 1]! ∈ L := by
      rw [hget _ (by omega), getElem!_pos pref _ (by omega), hxs]
      exact List.mem_append_left _ (List.getElem_mem _)
    have hrx : Repeats cmp rows (pref ++ [x]) pref.length ↔
        test acc[acc.size - 1]!.sig rows[x]!.sig = true := by
      unfold Repeats; rw [hlast, hprev, htest _ hy _ (by rw [hxs]; simp)]
      simp only [← hsz, h0, true_and, beq_iff_eq]
    dsimp only at hbody
    split at hbody
    · rename_i heq
      simp only [bind_ok, modify_ok, pure_ok] at hbody
      obtain ⟨_, _, rfl, rfl, rfl⟩ := hbody
      refine ⟨(hg t).1.trans ht, (hg t).2.trans hs, by simp [hsz], hpush _ true rfl ?_⟩
      simp [hrx.2 heq]
    · rename_i heq
      simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨ht, hs, by simp [hsz], hpush _ false (flag_self hx) ?_⟩
      simp [hrx, heq]

/-- The row order of `prepare`, by `mergeSort` of the indices under `cmp`. -/
abbrev order (cmp : Sig → Sig → Ordering) (rows : Array Row) : List ℕ :=
  (Array.range rows.size).toList.mergeSort fun a b => cmp rows[a]!.sig rows[b]!.sig != .gt

/-- The native position sort of the row signatures is the row order. -/
theorem sortPositions_toList (T : MonomialTable) (o : TermOrder) (rows : Array Row) :
    (Native.Vectors.sortPositions T o (rows.map (·.sig))).toList = order (compareSig T o) rows := by
  have hget : ∀ a : ℕ, (rows.map (·.sig))[a]! = (rows[a]! : Row).sig := fun a => by
    by_cases h : a < rows.size
    · rw [getElem!_pos _ a (by simpa using h), getElem!_pos rows a h, Array.getElem_map]
    · rw [getElem!_neg _ a (by simpa using h), getElem!_neg rows a h]; rfl
  simp only [Native.Vectors.sortPositions, Native.Vectors.sortPositionsPortable, Array.size_map,
    hget, List.toList_toArray, order]

theorem getElem!_eq {L : List ℕ} {p : ℕ} (hp : p < L.length) : L[p]! = L[p] := getElem!_pos L p hp

/-- **Sorting and marking.** When `cmp` compares the row signatures as the keys
`key`, the selected rows come first (`i < nsel`) with pairwise distinct keys,
and no row is yet a duplicate, the sorted rows `out` are a permutation `σ` of
the rows by increasing key; a row not marked `duplicate` has strictly larger
key than every earlier row, and no selected row is marked `duplicate`. -/
theorem sorted_spec {β : Type*} [LinearOrder β] (key : ℕ → β) {cmp : Sig → Sig → Ordering}
    {test : Sig → Sig → Bool} {rows : Array Row} {nsel : ℕ}
    (hcmp : ∀ i < rows.size, ∀ j < rows.size,
      cmp rows[i]!.sig rows[j]!.sig = compare (key i) (key j))
    (htest : ∀ i < rows.size, ∀ j < rows.size,
      test rows[i]!.sig rows[j]!.sig = (cmp rows[i]!.sig rows[j]!.sig == .eq))
    (hdup : ∀ i < rows.size, rows[i]!.duplicate = false)
    (hsel : ∀ i < rows.size, rows[i]!.selected = true → i < nsel)
    (hdist : ∀ i < nsel, ∀ j < nsel, key i = key j → i = j)
    {g : Workspace → Workspace} (hg : ∀ w, (g w).table = w.table ∧ (g w).support = w.support)
    {w w' : Workspace} {out : Array Row}
    (h : (forIn (m := Computation) (order cmp rows) (#[] : Array Row)
      fun (i : ℕ) (acc : Array Row) =>
      match acc.back? with
      | some prev =>
        if test prev.sig rows[i]!.sig = true then do
          modify g
          pure (ForInStep.yield (acc.push
            { sig := rows[i]!.sig, polynomial := rows[i]!.polynomial,
              selected := rows[i]!.selected, source := rows[i]!.source,
              multiplier := rows[i]!.multiplier, duplicate := true }))
        else pure (ForInStep.yield (acc.push rows[i]!))
      | _ => pure (ForInStep.yield (acc.push rows[i]!))).run.run w = (.ok out, w')) :
    w'.table = w.table ∧ w'.support = w.support ∧ out.size = rows.size ∧ ∃ σ : ℕ → ℕ,
      (∀ p < rows.size, σ p < rows.size ∧ out[p]! = flag rows[σ p]! out[p]!.duplicate) ∧
      (∀ i < rows.size, ∃ p < rows.size, σ p = i) ∧
      (∀ j k, j < k → k < rows.size → key (σ j) ≤ key (σ k)) ∧
      (∀ k < rows.size, out[k]!.duplicate = false → ∀ j < k, key (σ j) < key (σ k)) ∧
      (∀ k < rows.size, out[k]!.selected = true → out[k]!.duplicate = false) := by
  set L := order cmp rows with hL
  have hmem : ∀ i, i ∈ L ↔ i < rows.size := fun i => by
    rw [hL, order, List.mem_mergeSort]; simp
  have hdL : ∀ i ∈ L, rows[i]!.duplicate = false := fun i hi => hdup i ((hmem i).1 hi)
  obtain ⟨ht, hs, hsz, hout⟩ :=
    mark_spec hg hdL (fun i hi j hj => htest i ((hmem i).1 hi) j ((hmem j).1 hj)) h
  have hLeq : L = (List.range rows.size).mergeSort fun a b => decide (key a ≤ key b) := by
    rw [hL, order, Array.toList_range]
    have := List.map_mergeSort (f := id) (l := List.range rows.size)
      (r := fun a b => cmp rows[a]!.sig rows[b]!.sig != .gt) (s := fun a b => decide (key a ≤ key b))
      (fun a ha b hb => by
        rw [hcmp a (List.mem_range.1 ha) b (List.mem_range.1 hb)]
        rcases lt_trichotomy (key a) (key b) with hab | hab | hab
        · simp [compare_lt_iff_lt.2 hab, hab.le]
        · simp [hab]
        · simp [compare_gt_iff_gt.2 hab, not_le.2 hab])
    simpa using this
  obtain ⟨hperm, hsorted, hstable⟩ := sort_spec key (List.pairwise_lt_range (n := rows.size))
  rw [← hLeq] at hperm hsorted hstable
  have hlen : L.length = rows.size := by rw [hperm.length_eq, List.length_range]
  have hnd : L.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hσ : ∀ p < rows.size, L[p]! < rows.size := fun p hp =>
    (hmem _).1 (by rw [getElem!_eq (by omega)]; exact List.getElem_mem _)
  have hle : ∀ j k, j < k → k < rows.size → key L[j]! ≤ key L[k]! := fun j k hjk hk => by
    rw [getElem!_eq (by omega), getElem!_eq (by omega)]
    exact List.pairwise_iff_getElem.1 hsorted j k (by omega) (by omega) hjk
  have hrep : ∀ p < rows.size, (Repeats cmp rows L p ↔ 0 < p ∧ key L[p - 1]! = key L[p]!) :=
    fun p hp => by
      unfold Repeats
      rw [hcmp _ (hσ _ (by omega)) _ (hσ _ hp), compare_eq_iff_eq]
  refine ⟨ht, hs, by rw [hsz, hlen], fun p => L[p]!, fun p hp => ⟨hσ p hp, ?_⟩,
    fun i hi => ?_, hle, fun k hk hd j hj => ?_, fun k hk hsk => ?_⟩
  · rw [hout p (by omega)]
  · obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.1 ((hmem i).2 hi)
    exact ⟨p, by omega, by dsimp only; rw [getElem!_eq hp]; exact he⟩
  · have hnr : ¬ Repeats cmp rows L k := by
      intro hr
      rw [hout k (by omega)] at hd
      simp [hr] at hd
    rw [hrep k hk] at hnr
    have hlt : key L[k - 1]! < key L[k]! :=
      lt_of_le_of_ne (hle (k - 1) k (by omega) hk) fun he => hnr ⟨by omega, he⟩
    rcases Nat.lt_or_ge j (k - 1) with hj' | hj'
    · exact lt_of_le_of_lt (hle j (k - 1) hj' (by omega)) hlt
    · obtain rfl : j = k - 1 := by omega
      exact hlt
  · rw [hout k (by omega)] at hsk ⊢
    simp only at hsk ⊢
    rw [decide_eq_false_iff_not, hrep k hk]
    rintro ⟨h0, he⟩
    have hk' : L[k]! < nsel := hsel _ (hσ k hk) hsk
    have hst := List.pairwise_iff_getElem.1 hstable (k - 1) k (by omega) (by omega) (by omega)
    rw [← getElem!_eq (by omega), ← getElem!_eq (by omega)] at hst
    have hlt := hst he
    have heq := hdist _ (by omega) _ hk' he
    omega

end HexGroebnerTheory.Refines.Signature.Mark
