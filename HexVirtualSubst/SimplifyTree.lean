/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.SimplifyCompiled

@[expose] public section

/-!
# The tree simplifier

`Formula.simplify` reduces in the kernel (`decide`) through `Simplify.Tree.goImpl`, which
computes `Simplify.go` (`goImpl_spec`); compiled code runs `Simplify.goC`
(`Formula.simplify_eq_simplifyC`).

`go` combines each chain from the simplified children, flattening a child that is a chain of
the same connective into its children, so a chain that simplification keeps exposing is
collected again at every level. `goImpl` instead returns such a chain as its collect state
(`St`): the literal table and the other children, each an ordered map keyed by value whose
entries carry the position of their first occurrence. A parent chain of the same connective
merges that state into its own, adding the smaller table to the larger with its positions
moved past the other's, and a parent of the other connective whose only child that is not its
unit is such a chain passes it up (`plan`). A chain none of whose children merges is kept as
the list of its children (`Res.lazy`) and combined when it is consumed; an atom that is not
constant is kept as its literal's polynomial and condition (`Res.lit`). The kernel does not
share evaluation, so `plan` and `Res.isConst` read a child by its constructor, without
building a collect state's chain.
-/

namespace Hex.VirtualSubst

namespace Simplify.Tree

/-- A table from keys to values, each with the position of its first occurrence. -/
abbrev Tab (κ β : Type) (cmp : κ → κ → Ordering) := Std.TreeMap κ (Int × β) cmp

namespace Tab

variable {κ β : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- An entry without its position. -/
def drop (e : κ × Int × β) : κ × β := (e.1, e.2.2)

/-- The entries of a table in order of position. -/
def ord (m : Tab κ β cmp) : List (κ × Int × β) :=
  Hex.List.sort m.toList fun x y => decide (x.2.1 ≤ y.2.1)

/-- `E` lists the entries of `m` in strictly increasing order of position. -/
structure Ord (m : Tab κ β cmp) (E : List (κ × Int × β)) : Prop where
  /-- The positions along `E` are strictly increasing. -/
  sorted : E.Pairwise fun a b => a.2.1 < b.2.1
  /-- The members of `E` are exactly the entries of `m`. -/
  mem : ∀ k x, m[k]? = some x ↔ (k, x) ∈ E

/-- Looking up `k'` after inserting `x` at `k` gives `x` if `k' = k`, and the previous value
otherwise. -/
theorem get_insert [DecidableEq κ] (m : Tab κ β cmp) (k k' : κ) (x : Int × β) :
    (m.insert k x)[k']? = if k' = k then some x else m[k']? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k' = k
  · subst h; simp [Std.ReflCmp.compare_self (cmp := cmp)]
  · have h' : ¬ cmp k k' = .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
    simp [h, h']

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Two entries of a list of the entries in order of position with the same position are equal. -/
theorem eq_of_mem {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) {a b : κ × Int × β}
    (ha : a ∈ E) (hb : b ∈ E) (e : a.2.1 = b.2.1) : a = b := by
  have key : ∀ {l : List (κ × Int × β)}, l.Pairwise (fun a b => a.2.1 < b.2.1) →
      ∀ {a b}, a ∈ l → b ∈ l → a.2.1 = b.2.1 → a = b := by
    intro l hl
    induction hl with
    | nil => intro a _ ha; nomatch ha
    | @cons x l hx _ ih =>
      intro a b ha hb e
      rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
      · rw [h1, h2]
      · subst h1; exact absurd e (Int.ne_of_lt (hx b h2))
      · subst h2; exact absurd e.symm (Int.ne_of_lt (hx a h1))
      · exact ih h1 h2 e
  exact key h.sorted ha hb e

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Two entries of a list of the entries in order of position with the same key are equal. -/
theorem key_eq {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) {a b : κ × Int × β}
    (ha : a ∈ E) (hb : b ∈ E) (e : a.1 = b.1) : a = b := by
  have h₁ := (h.mem a.1 a.2).mpr ha
  have h₂ := (h.mem b.1 b.2).mpr hb
  rw [e, h₂] at h₁
  obtain ⟨k, x⟩ := a; obtain ⟨k', y⟩ := b
  simp only at e h₁; subst e; rw [Option.some.injEq] at h₁; rw [h₁]

/-- The sorted entries are the strictly position-ordered list of the entries. -/
theorem ord_eq {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) : m.ord = E := by
  rw [ord, Hex.List.sort_eq]
  have hperm := List.mergeSort_perm m.toList (fun x y : κ × Int × β => decide (x.2.1 ≤ y.2.1))
  have hnd : m.toList.Nodup :=
    Std.TreeMap.distinct_keys_toList.imp fun {a b} hab e => by
      subst e; exact hab Std.ReflCmp.compare_self
  have hsorted := List.pairwise_mergeSort (le := fun x y : κ × Int × β => decide (x.2.1 ≤ y.2.1))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) m.toList
  have hmem : ∀ x, x ∈ m.toList ↔ x ∈ E := fun x => by
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, h.mem]
  apply ListPoly.eq_of_pairwise (r := fun a b : κ × Int × β => a.2.1 < b.2.1)
    (fun a b h h' => by omega) _ h.sorted
  · intro x; rw [hperm.mem_iff, hmem]
  · refine (hsorted.and (hperm.nodup_iff.mpr hnd)).imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨hab, hne⟩ := hab
    simp only [decide_eq_true_eq] at hab
    rcases Int.lt_or_eq_of_le hab with hlt | heq
    · exact hlt
    · exact absurd (eq_of_mem h ((hmem a).mp (hperm.mem_iff.mp ha))
        ((hmem b).mp (hperm.mem_iff.mp hb)) heq) hne

omit [Std.LawfulEqCmp cmp] in
/-- The empty list lists the entries of the empty table. -/
theorem ord_empty : Ord (∅ : Tab κ β cmp) [] :=
  ⟨.nil, fun k x => by simp⟩

/-- If some list lists the entries of `m` in order of position, so does `m.ord`. -/
theorem Ord.ord {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) : Ord m m.ord := by
  rw [ord_eq h]; exact h

variable [BEq κ] [LawfulBEq κ]

omit [BEq κ] [LawfulBEq κ] [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- The keys of a list of the entries in order of position, positions dropped, are distinct. -/
theorem Ord.distinct {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) :
    KeySeq.Distinct (E.map drop) := by
  have := h.sorted
  rw [KeySeq.Distinct, List.pairwise_map]
  refine this.imp_of_mem fun {a b} ha hb hab e => ?_
  rw [key_eq h ha hb e] at hab
  exact Int.lt_irrefl _ hab


omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Looking up `k` in the entries in order of position, positions dropped, gives the value of `m` at
`k` without its position. -/
theorem Ord.lookup {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) (k : κ) :
    (E.map drop).lookup k = m[k]?.map (·.2) := by
  cases hk : m[k]? with
  | none =>
    rw [Option.map_none, KeySeq.lookup_none_iff]
    intro e' he' hek
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    have := (h.mem e.1 e.2).mpr he
    rw [show e.1 = k from hek, hk] at this
    exact nomatch this
  | some x =>
    rw [Option.map_some, KeySeq.lookup_some_iff h.distinct]
    exact List.mem_map.mpr ⟨(k, x), (h.mem k x).mp hk, rfl⟩

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [BEq κ] [LawfulBEq κ] in
/-- `(k, b)` is an entry with its position dropped iff `m` maps `k` to `b` at some position. -/
theorem mem_drop {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) (k : κ) (b : β) :
    (k, b) ∈ E.map drop ↔ ∃ i, m[k]? = some (i, b) := by
  constructor
  · intro hm
    obtain ⟨⟨k', i, b'⟩, he, he'⟩ := List.mem_map.mp hm
    simp only [drop, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨i, (h.mem _ _).mpr he⟩
  · rintro ⟨i, hi⟩
    exact List.mem_map.mpr ⟨(k, i, b), (h.mem k _).mp hi, rfl⟩

omit [BEq κ] [LawfulBEq κ] in
/-- Adding a new key at a position after every entry. -/
theorem Ord.push [DecidableEq κ] {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E) {k : κ}
    (hk : m[k]? = none) {i : Int} (hi : ∀ e ∈ E, e.2.1 < i) (b : β) :
    Ord (m.insert k (i, b)) (E ++ [(k, i, b)]) := by
  refine ⟨?_, fun k' x => ?_⟩
  · rw [List.pairwise_append]
    exact ⟨h.sorted, List.pairwise_singleton _ _, fun a ha c hc => by
      rw [List.mem_singleton] at hc; subst hc; exact hi a ha⟩
  · rw [get_insert, List.mem_append, List.mem_singleton]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl]
      constructor
      · intro hx; exact .inr (by rw [Option.some.inj hx])
      · rintro (hx | hx)
        · have := (h.mem k' x).mpr hx; rw [hk] at this; exact nomatch this
        · rw [(Prod.mk.inj hx).2]
    · rw [ite_eq_right e, h.mem]
      constructor
      · exact .inl
      · rintro (hx | hx)
        · exact hx
        · exact absurd (Prod.mk.inj hx).1 e

/-- `e` with its value updated by `g` when its key is `k`. -/
def upd (g : β → β) (k : κ) (e : κ × Int × β) : κ × Int × β :=
  if e.1 == k then (e.1, e.2.1, g e.2.2) else e

/-- Updating the value of an existing key, keeping its position. -/
theorem Ord.update [DecidableEq κ] {m : Tab κ β cmp} {E : List (κ × Int × β)} (h : Ord m E)
    {k : κ} {i : Int} {u : β} (hk : m[k]? = some (i, u)) (g : β → β) :
    Ord (m.insert k (i, g u)) (E.map (upd g k)) := by
  refine ⟨?_, fun k' x => ?_⟩
  · rw [List.pairwise_map]
    refine h.sorted.imp fun {a b} hab => ?_
    unfold upd; split <;> split <;> exact hab
  · rw [get_insert, List.mem_map]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl]
      constructor
      · intro hx
        refine ⟨(k', i, u), (h.mem _ _).mp hk, ?_⟩
        rw [← Option.some.inj hx]; simp [upd]
      · rintro ⟨⟨k0, i0, u0⟩, hy, hxy⟩
        have hy' := (h.mem k0 (i0, u0)).mpr hy
        unfold upd at hxy
        split at hxy
        · rename_i hb
          obtain rfl := beq_iff_eq.mp hb
          rw [hk, Option.some.injEq, Prod.mk.injEq] at hy'
          obtain ⟨rfl, rfl⟩ := hy'
          rw [Prod.mk.injEq] at hxy
          rw [← hxy.2]
        · rename_i hb
          rw [Prod.mk.injEq] at hxy
          rw [hxy.1] at hb; simp at hb
    · rw [ite_eq_right e, h.mem]
      constructor
      · intro hx
        exact ⟨(k', x), hx, by simp [upd, e]⟩
      · rintro ⟨y, hy, hxy⟩
        unfold upd at hxy
        split at hxy
        · rename_i hb
          rw [Prod.mk.injEq] at hxy
          exact absurd (hxy.1.symm.trans (beq_iff_eq.mp hb)) e
        · rw [← hxy]; exact hy

omit [LawfulBEq κ] in
/-- Updating the value at `k` by `(f · b)` and then dropping positions is `KeySeq.bump f k b` of the
entries with positions dropped. -/
theorem map_upd (f : β → β → β) (k : κ) (b : β) (E : List (κ × Int × β)) :
    (E.map (upd (f · b) k)).map drop = (E.map drop).map (KeySeq.bump f k b) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, upd, KeySeq.bump, drop]
  by_cases hb : (e.1 == k) = true <;> simp [hb]

end Tab

namespace Tab

variable {κ β : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [BEq κ] [LawfulBEq κ]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [BEq κ] [LawfulBEq κ] in
/-- `m.ord` has one entry for each key of `m`. -/
theorem length_ord (m : Tab κ β cmp) : m.ord.length = m.size := by
  rw [ord, Hex.List.sort_eq, List.length_mergeSort, Std.TreeMap.length_toList]

omit [BEq κ] [LawfulBEq κ] in
/-- The keys of `m.toList` are pairwise distinct. -/
theorem distinct_toList (m : Tab κ β cmp) : m.toList.Pairwise fun a b => a.1 ≠ b.1 :=
  Std.TreeMap.distinct_keys_toList.imp fun {a b} hab e => by
    rw [e] at hab; exact hab Std.ReflCmp.compare_self

/-- Looking up `k` in `m.toList` gives `m[k]?`. -/
theorem lookup_toList (m : Tab κ β cmp) (k : κ) : m.toList.lookup k = m[k]? := by
  cases hk : m[k]? with
  | none =>
    rw [KeySeq.lookup_none_iff]
    intro e he hek
    have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (show (e.1, e.2) ∈ m.toList from he)
    rw [hek, hk] at this; exact nomatch this
  | some x =>
    rw [KeySeq.lookup_some_iff (distinct_toList m)]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk

/-- A fold adding entries of distinct keys one at a time, each looked up in the state. -/
theorem foldl_get [DecidableEq κ] {σ : Type} (get : σ → κ → Option (Int × β))
    (g : σ → κ → Int × β → σ)
    (F : Option (Int × β) → Int × β → Int × β)
    (hg : ∀ r k x k', get (g r k x) k' = if k' = k then some (F (get r k) x) else get r k') :
    ∀ (l : List (κ × Int × β)) (r : σ), (l.Pairwise fun a b => a.1 ≠ b.1) → ∀ k',
      get (l.foldl (fun r e => g r e.1 e.2) r) k' =
        match l.lookup k' with
        | some x => some (F (get r k') x)
        | none => get r k'
  | [], _, _, _ => rfl
  | (k, x) :: l, r, hl, k' => by
    rw [List.pairwise_cons] at hl
    rw [List.foldl_cons, foldl_get get g F hg l _ hl.2 k', hg]
    by_cases e : k' = k
    · subst e
      have : l.lookup k' = none := KeySeq.lookup_none_iff.mpr fun e he h => hl.1 e he h.symm
      rw [this, ite_eq_left rfl, KeySeq.lookup_cons_self']
    · rw [ite_eq_right e, KeySeq.lookup_cons_ne e]

omit [BEq κ] [LawfulBEq κ] in
/-- When the input keys are distinct, each step changes only its own key's lookup, and each step
ORs the flag with `Z` of that lookup and the incoming entry, the final flag is the initial flag OR
`Z` tested for each entry against the initial state. -/
theorem foldl_flag [DecidableEq κ] {σ : Type} (get : σ → κ → Option (Int × β))
    (g : σ → κ → Int × β → σ)
    (F : Option (Int × β) → Int × β → Int × β)
    (hg : ∀ r k x k', get (g r k x) k' = if k' = k then some (F (get r k) x) else get r k')
    (flag : σ → Bool) (Z : Option (Int × β) → Int × β → Bool)
    (hf : ∀ r k x, flag (g r k x) = (flag r || Z (get r k) x)) :
    ∀ (l : List (κ × Int × β)) (r : σ), (l.Pairwise fun a b => a.1 ≠ b.1) →
      flag (l.foldl (fun r e => g r e.1 e.2) r) = (flag r || l.any fun e => Z (get r e.1) e.2)
  | [], _, _ => by simp
  | (k, x) :: l, r, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.foldl_cons, foldl_flag get g F hg flag Z hf l _ hl.2, hf, List.any_cons,
      Bool.or_assoc]
    congr 2
    apply any_congr_mem
    intro e he
    rw [hg, ite_eq_right (fun h => hl.1 e he h.symm)]

/-- The entry a merge leaves at a key, from its entries in the two tables, positions
moved by `sa` and `sb`. -/
def mergeVal (f : β → β → β) (sa sb : Int → Int) : Option (Int × β) → Option (Int × β) →
    Option (Int × β)
  | some (i, u), some (_, v) => some (sa i, f u v)
  | some (i, u), none => some (sa i, u)
  | none, some (j, v) => some (sb j, v)
  | none, none => none

/-- An entry of the first table of a merge, combined with the second table's entry at its key. -/
def mergeA (f : β → β → β) (b : Tab κ β cmp) (sa : Int → Int) (e : κ × Int × β) : κ × Int × β :=
  (e.1, sa e.2.1, match b[e.1]? with | some (_, v) => f e.2.2 v | none => e.2.2)

/-- An entry with its position moved by `sb`. -/
def shift (sb : Int → Int) (e : κ × Int × β) : κ × Int × β := (e.1, sb e.2.1, e.2.2)

/-- If `EA` and `EB` list `a` and `b` in position order and strictly increasing maps place every
mapped position of `a` before every mapped position of `b`, then the table specified by `mergeVal`
is listed in position order by `M.ord`, and dropping positions gives `KeySeq.mergeL f` of `EA` and
`EB` with positions dropped. -/
theorem Ord.merge {a b M : Tab κ β cmp} {EA EB : List (κ × Int × β)} (ha : Ord a EA)
    (hb : Ord b EB) (f : β → β → β) (sa sb : Int → Int) (hsa : ∀ i j, i < j → sa i < sa j)
    (hsb : ∀ i j, i < j → sb i < sb j) (hab : ∀ e ∈ EA, ∀ e' ∈ EB, sa e.2.1 < sb e'.2.1)
    (hM : ∀ k : κ, M[k]? = mergeVal f sa sb a[k]? b[k]?) :
    Ord M M.ord ∧ M.ord.map drop = KeySeq.mergeL f (EA.map drop) (EB.map drop) := by
  have hE : Ord M (EA.map (mergeA f b sa) ++
      (EB.filter fun e => (a[e.1]?).isNone).map (shift sb)) := by
    refine ⟨?_, fun k x => ?_⟩
    · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
      refine ⟨ha.sorted.imp fun h => hsa _ _ h, (hb.sorted.sublist List.filter_sublist).imp
        fun h => hsb _ _ h, ?_⟩
      intro x hx y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
      exact hab e he e' (List.mem_filter.mp he').1
    · rw [hM, List.mem_append, List.mem_map, List.mem_map]
      constructor
      · intro hx
        cases hka : a[k]? with
        | some y =>
          refine .inl ⟨(k, y), (ha.mem k y).mp hka, ?_⟩
          obtain ⟨i, u⟩ := y
          rw [hka] at hx
          cases hkb : b[k]? with
          | some z =>
            obtain ⟨j, v⟩ := z; rw [hkb] at hx
            simp only [mergeA, hkb]; rw [← Option.some.inj hx]
          | none => rw [hkb] at hx; simp only [mergeA, hkb]; rw [← Option.some.inj hx]
        | none =>
          cases hkb : b[k]? with
          | some z =>
            obtain ⟨j, v⟩ := z
            rw [hka, hkb] at hx
            refine .inr ⟨(k, j, v), List.mem_filter.mpr ⟨(hb.mem k _).mp hkb, by simp [hka]⟩, ?_⟩
            simp only [shift]; rw [← Option.some.inj hx]
          | none => rw [hka, hkb] at hx; exact nomatch hx
      · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
        · obtain ⟨k0, i, u⟩ := e
          have hk : k0 = k := congrArg Prod.fst hx
          subst hk
          rw [(ha.mem k0 (i, u)).mpr he]
          simp only [mergeA, Prod.mk.injEq, true_and] at hx
          cases hkb : b[k0]? with
          | some z => obtain ⟨j, v⟩ := z; rw [hkb] at hx; rw [← hx]; rfl
          | none => rw [hkb] at hx; rw [← hx]; rfl
        · obtain ⟨he, hp⟩ := List.mem_filter.mp he
          obtain ⟨k0, j, v⟩ := e
          have hk : k0 = k := congrArg Prod.fst hx
          subst hk
          have hea : a[k0]? = none := by simpa using hp
          rw [hea, (hb.mem k0 (j, v)).mpr he]
          simp only [shift, Prod.mk.injEq, true_and] at hx
          rw [← hx]; rfl
  refine ⟨hE.ord, ?_⟩
  rw [ord_eq hE, KeySeq.mergeL, List.map_append, List.filter_map]
  congr 1
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, drop, mergeA, KeySeq.upd, hb.lookup]
    cases b[e.1]? with
    | none => rfl
    | some z => rfl
  · have hp : (fun e : κ × Int × β => (a[e.1]?).isNone) =
        ((fun x => ((EA.map drop).lookup x.1).isNone) ∘ drop) :=
      funext fun e => by simp [drop, ha.lookup]
    rw [List.map_map, ← hp]
    rfl

end Tab

/-- The literal table: each polynomial with the position of its first occurrence and its
combined condition. -/
abbrev LTab := Tab ListPoly SignSet ListPoly.cmp

/-- The table of the other children, each with the position of its first occurrence. -/
abbrev OTab := Tab Formula Unit Formula.cmp

/-- Whether `φ` is `unit conj`, by its constructor. -/
def isUnitF (conj : Bool) : Formula → Bool
  | .tt => conj
  | .ff => !conj
  | _ => false

/-- The collect state of a chain: the literal table and the other children, keyed by value,
each with the position of its first occurrence; positions lie in `[lo, hi)`. -/
structure St where
  /-- The literal table: each polynomial with its first position and its combined condition. -/
  lits : LTab
  /-- The other children, each with the position of its first occurrence. -/
  oth : OTab
  /-- A lower bound on the positions of the entries. -/
  lo : Int
  /-- A strict upper bound on the positions of the entries, the position of the next new child. -/
  hi : Int
  /-- The flag that, under `Inv`, holds exactly when some literal has condition `zsign conj`. -/
  dead : Bool

namespace St

/-- No children. -/
def empty : St := ⟨∅, ∅, 0, 0, false⟩

/-- The number of children. -/
def size (s : St) : Nat := s.lits.size + s.oth.size

/-- `Col.step` on the collect state. -/
def step (conj : Bool) (s : St) (φ : Formula) : St :=
  match φ with
  | .atom p c =>
    let t := SignSet.ofCmp c
    match s.lits.get? p with
    | some (i, u) =>
      let v := comb conj u t
      ⟨s.lits.insert p (i, v), s.oth, s.lo, s.hi, s.dead || v == zsign conj⟩
    | none => ⟨s.lits.insert p (s.hi, t), s.oth, s.lo, s.hi + 1, s.dead || t == zsign conj⟩
  | φ =>
    if isUnitF conj φ then s
    else if s.oth.contains φ then s
    else ⟨s.lits, s.oth.insert φ (s.hi, ()), s.lo, s.hi + 1, s.dead⟩

/-- Add a literal of the later state to the literal table of the earlier one. -/
def litsR (conj : Bool) (d : Int) (m : LTab × Bool) (p : ListPoly) (iv : Int × SignSet) :
    LTab × Bool :=
  match m.1.get? p with
  | some (j, u) => let v := comb conj u iv.2; (m.1.insert p (j, v), m.2 || v == zsign conj)
  | none => (m.1.insert p (iv.1 + d, iv.2), m.2)

/-- Add a literal of the earlier state to the literal table of the later one. -/
def litsL (conj : Bool) (d : Int) (m : LTab × Bool) (p : ListPoly) (iv : Int × SignSet) :
    LTab × Bool :=
  match m.1.get? p with
  | some (_, u) => let v := comb conj iv.2 u; (m.1.insert p (iv.1 + d, v), m.2 || v == zsign conj)
  | none => (m.1.insert p (iv.1 + d, iv.2), m.2)

/-- Add a child of the later state to the other children of the earlier one. -/
def othR (d : Int) (m : OTab) (φ : Formula) (iv : Int × Unit) : OTab :=
  if m.contains φ then m else m.insert φ (iv.1 + d, ())

/-- Add a child of the earlier state to the other children of the later one. -/
def othL (d : Int) (m : OTab) (φ : Formula) (iv : Int × Unit) : OTab :=
  m.insert φ (iv.1 + d, ())

/-- The children of `a` followed by those of `b`, the smaller added to the larger. -/
def merge (conj : Bool) (a b : St) : St :=
  if b.size ≤ a.size then
    let d := a.hi - b.lo
    let r := b.lits.foldl (litsR conj d) (a.lits, a.dead || b.dead)
    ⟨r.1, b.oth.foldl (othR d) a.oth, a.lo, b.hi + d, r.2⟩
  else
    let d := b.lo - a.hi
    let r := a.lits.foldl (litsL conj d) (b.lits, a.dead || b.dead)
    ⟨r.1, a.oth.foldl (othL d) b.oth, a.lo + d, b.hi, r.2⟩

/-- The children of the combined chain: the literals in order of position, then the other
children in order of position. -/
def items (s : St) : List Formula :=
  s.lits.ord.map (fun e => e.2.2.atom e.1) ++ s.oth.ord.map (·.1)

/-- The combined chain. -/
def out (conj : Bool) (s : St) : Formula := join conj s.items

/-- Whether the combined chain is `zero conj`. -/
def absorbed (conj : Bool) (s : St) : Bool := s.dead || s.oth.contains (zero conj)

/-- The collect state as lists. -/
def col (s : St) : Col := ⟨s.lits.ord.map Tab.drop, s.oth.ord.map Tab.drop⟩

/-- The invariant of a collect state of the connective `conj`. -/
structure Inv (conj : Bool) (s : St) : Prop where
  /-- The literal table is listed by its entries in order of position. -/
  lits : Tab.Ord s.lits s.lits.ord
  /-- The table of the other children is listed by its entries in order of position. -/
  oth : Tab.Ord s.oth s.oth.ord
  /-- The bounds on the positions satisfy `lo ≤ hi`. -/
  le : s.lo ≤ s.hi
  /-- Every position in the literal table lies in `[lo, hi)`. -/
  lpos : ∀ (p : ListPoly) (x : Int × SignSet), s.lits[p]? = some x → s.lo ≤ x.1 ∧ x.1 < s.hi
  /-- Every position in the table of the other children lies in `[lo, hi)`. -/
  opos : ∀ (φ : Formula) (x : Int × Unit), s.oth[φ]? = some x → s.lo ≤ x.1 ∧ x.1 < s.hi
  /-- `dead` holds iff the condition of some literal is `zsign conj`. -/
  dead : s.dead = true ↔ ∃ (p : ListPoly) (i : Int), s.lits[p]? = some (i, zsign conj)
  /-- No literal has the condition `usign conj`. -/
  sign : ∀ (p : ListPoly) (x : Int × SignSet), s.lits[p]? = some x → x.2 ≠ usign conj
  /-- Every other child is not `unit conj`, not an atom and not a node of the connective. -/
  item : ∀ (φ : Formula) (x : Int × Unit), s.oth[φ]? = some x →
    φ ≠ unit conj ∧ isAtom φ = false ∧ isNode conj φ = false

/-- The tree-based and list-based collect states supply the same ordered list of formulas to
`join`. -/
theorem items_eq (s : St) : s.items = s.col.items := by
  simp only [items, col, Col.items, List.map_map]; rfl

/-- `s.out` from the tables and `s.col.out` from the list collect state both join, with constant
folding, the literals of `s` in order of position followed by its other children in order of
position. -/
theorem out_eq (conj : Bool) (s : St) : s.out conj = s.col.out conj := by
  rw [out, items_eq]; rfl

/-- `isUnitF conj φ` decides whether `φ = unit conj`. -/
theorem isUnitF_eq (conj : Bool) (φ : Formula) : isUnitF conj φ = decide (φ = unit conj) := by
  cases φ <;> cases conj <;> simp [isUnitF, unit]

/-- Adding a child that is not an atom leaves the state unchanged when the child is `unit conj` or
already present, and otherwise inserts it at position `hi` and increments `hi`. -/
theorem step_other (conj : Bool) (s : St) {φ : Formula} (h : isAtom φ = false) :
    s.step conj φ = if isUnitF conj φ then s else if s.oth.contains φ then s
      else ⟨s.lits, s.oth.insert φ (s.hi, ()), s.lo, s.hi + 1, s.dead⟩ := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

/-- The empty state satisfies the invariant. -/
theorem inv_empty (conj : Bool) : St.empty.Inv conj where
  lits := Tab.ord_empty.ord
  oth := Tab.ord_empty.ord
  le := Int.le_refl 0
  lpos := by simp [St.empty]
  opos := by simp [St.empty]
  dead := by simp [St.empty]
  sign := by simp [St.empty]
  item := by simp [St.empty]

/-- The empty state has the empty list collect state. -/
theorem col_empty : St.empty.col = ⟨[], []⟩ := by
  simp only [col, St.empty, Tab.ord_eq Tab.ord_empty, List.map_nil]

/-- Pushing a key already present in `l`, keeping the old value, leaves `l` unchanged. -/
theorem pushL_keep {κ : Type} [BEq κ] {l : List (κ × Unit)} {k : κ}
    (h : (l.lookup k).isSome) : KeySeq.pushL (fun a _ => a) l k () = l := by
  unfold KeySeq.pushL
  cases hk : l.lookup k with
  | none => rw [hk] at h; exact nomatch h
  | some _ =>
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro e _
    unfold KeySeq.bump
    split <;> rfl

/-- Starting from a state satisfying `Inv`, adding a child that is not a node of the selected
connective preserves `Inv` and agrees with `Col.step` on `s.col`. -/
theorem step_spec (conj : Bool) {s : St} (hs : s.Inv conj) {ψ : Formula}
    (hn : isNode conj ψ = false) :
    (s.step conj ψ).Inv conj ∧ (s.step conj ψ).col = s.col.step conj ψ := by
  cases ha : isAtom ψ
  · rw [step_other conj s ha, Col.step_other conj s.col ha, isUnitF_eq]
    by_cases hu : ψ = unit conj
    · rw [ite_eq_left (decide_eq_true hu), ite_eq_left hu]; exact ⟨hs, rfl⟩
    rw [ite_eq_right (by simpa using hu), ite_eq_right hu, Std.TreeMap.contains_eq_isSome_getElem?]
    cases hc : s.oth[ψ]? with
    | some x =>
      refine ⟨hs, ?_⟩
      show s.col = ⟨s.col.lits, _⟩
      rw [pushL_keep (by rw [col, hs.oth.lookup, hc]; rfl)]
    | none =>
      have hpush := hs.oth.push hc (i := s.hi)
        (fun e he => (hs.opos e.1 e.2 ((hs.oth.mem _ _).mpr he)).2) ()
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine ⟨⟨hs.lits, hpush.ord, Int.le_add_one hs.le,
        fun p x h => ?_, fun φ x h => ?_, hs.dead, hs.sign, fun φ x h => ?_⟩, ?_⟩
      · have := hs.lpos p x h; dsimp only; omega
      · rw [Tab.get_insert] at h
        split at h
        · cases h; exact ⟨hs.le, Int.lt_add_one_iff.mpr (Int.le_refl _)⟩
        · have := hs.opos φ x h; dsimp only; omega
      · rw [Tab.get_insert] at h
        split at h
        · rename_i e; subst e; exact ⟨hu, ha, hn⟩
        · exact hs.item φ x h
      · show (⟨s.lits.ord.map Tab.drop,
          (Tab.ord (s.oth.insert ψ (s.hi, ()))).map Tab.drop⟩ : Col) = _
        rw [Tab.ord_eq hpush, List.map_append, List.map_singleton]
        simp only [col, KeySeq.pushL, hs.oth.lookup, hc, Option.map_none]
        rfl
  · obtain ⟨p, c, rfl⟩ : ∃ p c, ψ = .atom p c := by
      cases ψ <;> first | exact ⟨_, _, rfl⟩ | (simp [isAtom] at ha)
    rw [Col.step_atom]
    cases hp : s.lits[p]? with
    | some x =>
      obtain ⟨i, u⟩ := x
      have hstep : s.step conj (.atom p c) = ⟨s.lits.insert p (i, comb conj u (SignSet.ofCmp c)),
          s.oth, s.lo, s.hi, s.dead || comb conj u (SignSet.ofCmp c) == zsign conj⟩ := by
        simp only [step, Std.TreeMap.get?_eq_getElem?, hp]
      rw [hstep]
      have hup := hs.lits.update hp (comb conj · (SignSet.ofCmp c))
      have hpi := hs.lpos p _ hp
      refine ⟨⟨hup.ord, hs.oth, hs.le, fun q x h => ?_, hs.opos, ?_, fun q x h => ?_, hs.item⟩, ?_⟩
      · rw [Tab.get_insert] at h
        split at h
        · cases h; exact hpi
        · exact hs.lpos q x h
      · simp only [Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (h | h)
          · obtain ⟨q, j, hq⟩ := hs.dead.mp h
            by_cases e : q = p
            · subst e
              rw [hp, Option.some.injEq, Prod.mk.injEq] at hq
              obtain ⟨rfl, rfl⟩ := hq
              exact ⟨q, i, by rw [Tab.get_insert, ite_eq_left rfl, comb_zsign]⟩
            · exact ⟨q, j, by rw [Tab.get_insert, ite_eq_right e, hq]⟩
          · exact ⟨p, i, by rw [Tab.get_insert, ite_eq_left rfl, h]⟩
        · rintro ⟨q, j, hq⟩
          rw [Tab.get_insert] at hq
          split at hq
          · exact .inr (Prod.mk.inj (Option.some.inj hq)).2
          · exact .inl (hs.dead.mpr ⟨q, j, hq⟩)
      · rw [Tab.get_insert] at h
        split at h
        · cases h; exact comb_ne_usign conj _ (hs.sign p _ hp)
        · exact hs.sign q x h
      · show (⟨(Tab.ord (s.lits.insert p (i, comb conj u (SignSet.ofCmp c)))).map Tab.drop,
          s.oth.ord.map Tab.drop⟩ : Col) = _
        rw [Tab.ord_eq hup, Tab.map_upd]
        simp only [col, KeySeq.pushL, hs.lits.lookup, hp, Option.map_some]
    | none =>
      have hstep : s.step conj (.atom p c) = ⟨s.lits.insert p (s.hi, SignSet.ofCmp c),
          s.oth, s.lo, s.hi + 1, s.dead || SignSet.ofCmp c == zsign conj⟩ := by
        simp only [step, Std.TreeMap.get?_eq_getElem?, hp]
      rw [hstep]
      have hpush := hs.lits.push hp (i := s.hi)
        (fun e he => (hs.lpos e.1 e.2 ((hs.lits.mem _ _).mpr he)).2) (SignSet.ofCmp c)
      refine ⟨⟨hpush.ord, hs.oth, Int.le_add_one hs.le, fun q x h => ?_, fun φ x h => ?_, ?_,
        fun q x h => ?_, hs.item⟩, ?_⟩
      · rw [Tab.get_insert] at h
        split at h
        · cases h; exact ⟨hs.le, Int.lt_add_one_iff.mpr (Int.le_refl _)⟩
        · have := hs.lpos q x h; dsimp only; omega
      · have := hs.opos φ x h; dsimp only; omega
      · simp only [Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (h | h)
          · obtain ⟨q, j, hq⟩ := hs.dead.mp h
            have e : q ≠ p := fun e => by rw [e, hp] at hq; exact nomatch hq
            exact ⟨q, j, by rw [Tab.get_insert, ite_eq_right e, hq]⟩
          · exact ⟨p, s.hi, by rw [Tab.get_insert, ite_eq_left rfl, h]⟩
        · rintro ⟨q, j, hq⟩
          rw [Tab.get_insert] at hq
          split at hq
          · exact .inr (Prod.mk.inj (Option.some.inj hq)).2
          · exact .inl (hs.dead.mpr ⟨q, j, hq⟩)
      · rw [Tab.get_insert] at h
        split at h
        · cases h; exact ofCmp_ne_usign conj c
        · exact hs.sign q x h
      · show (⟨(Tab.ord (s.lits.insert p (s.hi, SignSet.ofCmp c))).map Tab.drop,
          s.oth.ord.map Tab.drop⟩ : Col) = _
        rw [Tab.ord_eq hpush, List.map_append, List.map_singleton]
        simp only [col, KeySeq.pushL, hs.lits.lookup, hp, Option.map_none]
        rfl

/-- If `mergeVal` gives the entry `x`, the key is in both tables, only in the first, or only in the
second, and `x` is the combined entry, the first one or the second one, with its position moved. -/
theorem mergeVal_some {β : Type} {f : β → β → β} {sa sb : Int → Int}
    {oa ob : Option (Int × β)} {x : Int × β} (h : Tab.mergeVal f sa sb oa ob = some x) :
    (∃ i u j v, oa = some (i, u) ∧ ob = some (j, v) ∧ x = (sa i, f u v)) ∨
      (∃ i u, oa = some (i, u) ∧ ob = none ∧ x = (sa i, u)) ∨
      (∃ j v, oa = none ∧ ob = some (j, v) ∧ x = (sb j, v)) := by
  match oa, ob, h with
  | some (i, u), some (j, v), h => exact .inl ⟨i, u, j, v, rfl, rfl, (Option.some.inj h).symm⟩
  | some (i, u), none, h => exact .inr (.inl ⟨i, u, rfl, rfl, (Option.some.inj h).symm⟩)
  | none, some (j, v), h => exact .inr (.inr ⟨j, v, rfl, rfl, (Option.some.inj h).symm⟩)

/-- Take two invariant states, `lo ≤ hi`, and position maps `sa` and `sb`. The maps are strictly
increasing, send the two source intervals into `[lo, hi)`, and satisfy `sa i < sb j` whenever
`i < a.hi` and `b.lo ≤ j`. If the literal and other-child tables follow `mergeVal` and the dead
flag records an input dead flag or a shared literal combining to `zsign conj`, the merged state
satisfies `Inv`. Its list form merges the literal lists with `comb conj` and keeps the first entry
for each repeated other child. -/
theorem inv_merge (conj : Bool) {a b : St} (ha : a.Inv conj) (hb : b.Inv conj) {L : LTab}
    {O : OTab} {lo hi : Int} {dead : Bool} (sa sb : Int → Int)
    (hsa : ∀ i j, i < j → sa i < sa j) (hsb : ∀ i j, i < j → sb i < sb j)
    (hra : ∀ i, a.lo ≤ i → i < a.hi → lo ≤ sa i ∧ sa i < hi)
    (hrb : ∀ j, b.lo ≤ j → j < b.hi → lo ≤ sb j ∧ sb j < hi)
    (hab : ∀ i j, i < a.hi → b.lo ≤ j → sa i < sb j) (hle : lo ≤ hi)
    (hL : ∀ k : ListPoly, L[k]? = Tab.mergeVal (comb conj) sa sb a.lits[k]? b.lits[k]?)
    (hO : ∀ k : Formula, O[k]? = Tab.mergeVal (fun x _ => x) sa sb a.oth[k]? b.oth[k]?)
    (hd : dead = true ↔ (a.dead = true ∨ b.dead = true ∨ ∃ (k : ListPoly) (i : Int) (u : SignSet)
      (j : Int) (v : SignSet), a.lits[k]? = some (i, u) ∧ b.lits[k]? = some (j, v) ∧
        comb conj u v = zsign conj)) :
    (St.mk L O lo hi dead).Inv conj ∧ (St.mk L O lo hi dead).col =
      ⟨KeySeq.mergeL (comb conj) a.col.lits b.col.lits,
        KeySeq.mergeL (fun x _ => x) a.col.oth b.col.oth⟩ := by
  have hLo := Tab.Ord.merge ha.lits hb.lits (comb conj) sa sb hsa hsb (fun e he e' he' =>
    hab _ _ (ha.lpos _ _ ((ha.lits.mem _ _).mpr he)).2
      (hb.lpos _ _ ((hb.lits.mem _ _).mpr he')).1) hL
  have hOo := Tab.Ord.merge ha.oth hb.oth (fun x _ => x) sa sb hsa hsb (fun e he e' he' =>
    hab _ _ (ha.opos _ _ ((ha.oth.mem _ _).mpr he)).2 (hb.opos _ _ ((hb.oth.mem _ _).mpr he')).1) hO
  refine ⟨⟨hLo.1, hOo.1, hle, fun p x h => ?_, fun φ x h => ?_, ?_, fun p x h => ?_,
    fun φ x h => ?_⟩, ?_⟩
  · rw [hL] at h
    rcases mergeVal_some h with ⟨i, u, j, v, h1, -, rfl⟩ | ⟨i, u, h1, -, rfl⟩ | ⟨j, v, -, h2, rfl⟩
    · exact hra i (ha.lpos _ _ h1).1 (ha.lpos _ _ h1).2
    · exact hra i (ha.lpos _ _ h1).1 (ha.lpos _ _ h1).2
    · exact hrb j (hb.lpos _ _ h2).1 (hb.lpos _ _ h2).2
  · rw [hO] at h
    rcases mergeVal_some h with ⟨i, u, j, v, h1, -, rfl⟩ | ⟨i, u, h1, -, rfl⟩ | ⟨j, v, -, h2, rfl⟩
    · exact hra i (ha.opos _ _ h1).1 (ha.opos _ _ h1).2
    · exact hra i (ha.opos _ _ h1).1 (ha.opos _ _ h1).2
    · exact hrb j (hb.opos _ _ h2).1 (hb.opos _ _ h2).2
  · show dead = true ↔ ∃ (p : ListPoly) (i : Int), L[p]? = some (i, zsign conj)
    rw [hd, ha.dead, hb.dead]
    constructor
    · rintro (⟨p, i, h⟩ | ⟨p, j, h⟩ | ⟨p, i, u, j, v, h1, h2, h3⟩)
      · cases h2 : b.lits[p]? with
        | none => exact ⟨p, sa i, by rw [hL, h, h2]; rfl⟩
        | some y => exact ⟨p, sa i, by rw [hL, h, h2]; simp [Tab.mergeVal, comb_zsign]⟩
      · cases h1 : a.lits[p]? with
        | none => exact ⟨p, sb j, by rw [hL, h, h1]; rfl⟩
        | some y => exact ⟨p, sa y.1, by rw [hL, h, h1]; simp [Tab.mergeVal, comb_zsign']⟩
      · exact ⟨p, sa i, by rw [hL, h1, h2, ← h3]; rfl⟩
    · rintro ⟨p, i, h⟩
      rw [hL] at h
      rcases mergeVal_some h with ⟨i', u, j, v, h1, h2, h3⟩ | ⟨i', u, h1, -, h3⟩ |
        ⟨j, v, -, h2, h3⟩
      · exact .inr (.inr ⟨p, i', u, j, v, h1, h2, (Prod.mk.inj h3).2.symm⟩)
      · exact .inl ⟨p, i', by rw [h1, (Prod.mk.inj h3).2]⟩
      · exact .inr (.inl ⟨p, j, by rw [h2, (Prod.mk.inj h3).2]⟩)
  · rw [hL] at h
    rcases mergeVal_some h with ⟨i, u, j, v, h1, -, rfl⟩ | ⟨i, u, h1, -, rfl⟩ | ⟨j, v, -, h2, rfl⟩
    · exact comb_ne_usign conj v (ha.sign p (i, u) h1)
    · exact ha.sign p (i, u) h1
    · exact hb.sign p (j, v) h2
  · rw [hO] at h
    rcases mergeVal_some h with ⟨i, u, j, v, h1, -, -⟩ | ⟨i, u, h1, -, -⟩ | ⟨j, v, -, h2, -⟩
    · exact ha.item _ _ h1
    · exact ha.item _ _ h1
    · exact hb.item _ _ h2
  · show (⟨L.ord.map Tab.drop, O.ord.map Tab.drop⟩ : Col) = _
    rw [hLo.2, hOo.2]; rfl

/-- The entry `litsR` leaves at its key. -/
def litsRF (conj : Bool) (d : Int) : Option (Int × SignSet) → Int × SignSet → Int × SignSet
  | some (j, u), x => (j, comb conj u x.2)
  | none, x => (x.1 + d, x.2)

/-- Whether `litsR` makes its key's condition `zsign conj`. -/
def litsRZ (conj : Bool) : Option (Int × SignSet) → Int × SignSet → Bool
  | some (_, u), x => comb conj u x.2 == zsign conj
  | none, _ => false

/-- The entry `litsL` leaves at its key. -/
def litsLF (conj : Bool) (d : Int) : Option (Int × SignSet) → Int × SignSet → Int × SignSet
  | some (_, u), x => (x.1 + d, comb conj x.2 u)
  | none, x => (x.1 + d, x.2)

/-- Whether `litsL` makes its key's condition `zsign conj`. -/
def litsLZ (conj : Bool) : Option (Int × SignSet) → Int × SignSet → Bool
  | some (_, u), x => comb conj x.2 u == zsign conj
  | none, _ => false

/-- The entry `othR` leaves at its key. -/
def othRF (d : Int) : Option (Int × Unit) → Int × Unit → Int × Unit
  | some y, _ => y
  | none, x => (x.1 + d, ())

/-- At `k`, `litsR` keeps the old position and combines the old condition with the incoming one, or
inserts the incoming entry at its position plus `d` if absent. It preserves all other lookups. -/
theorem litsR_get (conj : Bool) (d : Int) (r : LTab × Bool) (k : ListPoly) (x : Int × SignSet)
    (k' : ListPoly) : (litsR conj d r k x).1[k']? =
      if k' = k then some (litsRF conj d r.1[k]? x) else r.1[k']? := by
  unfold litsR
  rw [Std.TreeMap.get?_eq_getElem?]
  cases h : r.1[k]? with
  | none => exact Tab.get_insert _ _ _ _
  | some y => obtain ⟨j, u⟩ := y; exact Tab.get_insert _ _ _ _

/-- The flag after `litsR` is the previous flag or `litsRZ` of the previous entry and the added one.
-/
theorem litsR_flag (conj : Bool) (d : Int) (r : LTab × Bool) (k : ListPoly) (x : Int × SignSet) :
    (litsR conj d r k x).2 = (r.2 || litsRZ conj r.1[k]? x) := by
  unfold litsR
  rw [Std.TreeMap.get?_eq_getElem?]
  cases h : r.1[k]? with
  | none => simp [litsRZ]
  | some y => obtain ⟨j, u⟩ := y; rfl

/-- At `k`, `litsL` places the entry at the incoming position plus `d`, combining the incoming
condition before the old one if an entry is present and taking the incoming condition if absent. It
preserves all other lookups. -/
theorem litsL_get (conj : Bool) (d : Int) (r : LTab × Bool) (k : ListPoly) (x : Int × SignSet)
    (k' : ListPoly) : (litsL conj d r k x).1[k']? =
      if k' = k then some (litsLF conj d r.1[k]? x) else r.1[k']? := by
  unfold litsL
  rw [Std.TreeMap.get?_eq_getElem?]
  cases h : r.1[k]? with
  | none => exact Tab.get_insert _ _ _ _
  | some y => obtain ⟨j, u⟩ := y; exact Tab.get_insert _ _ _ _

/-- The flag after `litsL` is the previous flag or `litsLZ` of the previous entry and the added one.
-/
theorem litsL_flag (conj : Bool) (d : Int) (r : LTab × Bool) (k : ListPoly) (x : Int × SignSet) :
    (litsL conj d r k x).2 = (r.2 || litsLZ conj r.1[k]? x) := by
  unfold litsL
  rw [Std.TreeMap.get?_eq_getElem?]
  cases h : r.1[k]? with
  | none => simp [litsLZ]
  | some y => obtain ⟨j, u⟩ := y; rfl

/-- At `k`, `othR` keeps an existing entry and otherwise inserts the incoming entry at its position
plus `d`. It preserves all other lookups. -/
theorem othR_get (d : Int) (m : OTab) (k : Formula) (x : Int × Unit) (k' : Formula) :
    (othR d m k x)[k']? = if k' = k then some (othRF d m[k]? x) else m[k']? := by
  unfold othR
  rw [Std.TreeMap.contains_eq_isSome_getElem?]
  cases h : m[k]? with
  | none => exact Tab.get_insert _ _ _ _
  | some y =>
    simp only [Option.isSome_some, ite_true]
    by_cases e : k' = k
    · subst e; rw [ite_eq_left rfl, h]; rfl
    · rw [ite_eq_right e]

/-- Looking up `k'` after `othL` at `k` gives the added entry with its position moved by `d` if `k'
= k`, and the previous value otherwise. -/
theorem othL_get (d : Int) (m : OTab) (k : Formula) (x : Int × Unit) (k' : Formula) :
    (othL d m k x)[k']? = if k' = k then some ((fun (_ : Option (Int × Unit)) (x : Int × Unit) =>
      ((x.1 + d, ()) : Int × Unit)) m[k]? x) else m[k']? :=
  Tab.get_insert _ _ _ _

/-- If `l` lists the entries of `B` and `Z o x` holds iff `o` is an entry whose condition combines
with that of `x` by `g` to `zsign conj`, then `Z` holds of some entry of `l` against `A` iff some
key has conditions in `A` and `B` combining by `g` to `zsign conj`. -/
theorem any_shared (conj : Bool) {A B : LTab} (l : List (ListPoly × Int × SignSet))
    (hl : ∀ e, e ∈ l ↔ B[e.1]? = some e.2) (g : SignSet → SignSet → SignSet)
    (Z : Option (Int × SignSet) → Int × SignSet → Bool)
    (hZ : ∀ o x, Z o x = true ↔ ∃ i u, o = some (i, u) ∧ g u x.2 = zsign conj) :
    (l.any fun e => Z A[e.1]? e.2) = true ↔
      ∃ (k : ListPoly) (i : Int) (u : SignSet) (j : Int) (v : SignSet),
          A[k]? = some (i, u) ∧ B[k]? = some (j, v) ∧ g u v = zsign conj := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨k, j, v⟩, he, hz⟩
    obtain ⟨i, u, h1, h2⟩ := (hZ _ _).mp hz
    exact ⟨k, i, u, j, v, h1, (hl _).mp he, h2⟩
  · rintro ⟨k, i, u, j, v, h1, h2, h3⟩
    exact ⟨(k, j, v), (hl _).mpr h2, (hZ _ _).mpr ⟨i, u, h1, h3⟩⟩

/-- `litsRZ conj o x` holds iff `o` is an entry of condition `u` with `comb conj u x.2 = zsign
conj`. -/
theorem litsRZ_iff (conj : Bool) (o : Option (Int × SignSet)) (x : Int × SignSet) :
    litsRZ conj o x = true ↔ ∃ i u, o = some (i, u) ∧ comb conj u x.2 = zsign conj := by
  match o with
  | none => simp [litsRZ]
  | some (i, u) =>
    simp only [litsRZ, beq_iff_eq]
    exact ⟨fun h => ⟨i, u, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1); exact h2⟩

/-- `litsLZ conj o x` holds iff `o` is an entry of condition `u` with `comb conj x.2 u = zsign
conj`. -/
theorem litsLZ_iff (conj : Bool) (o : Option (Int × SignSet)) (x : Int × SignSet) :
    litsLZ conj o x = true ↔ ∃ i u, o = some (i, u) ∧ comb conj x.2 u = zsign conj := by
  match o with
  | none => simp [litsLZ]
  | some (i, u) =>
    simp only [litsLZ, beq_iff_eq]
    exact ⟨fun h => ⟨i, u, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1); exact h2⟩

/-- The merge of two states satisfying the invariant satisfies it, and its list collect state is the
`KeySeq.mergeL` of theirs. -/
theorem merge_spec (conj : Bool) {a b : St} (ha : a.Inv conj) (hb : b.Inv conj) :
    (a.merge conj b).Inv conj ∧ (a.merge conj b).col =
      ⟨KeySeq.mergeL (comb conj) a.col.lits b.col.lits,
        KeySeq.mergeL (fun x _ => x) a.col.oth b.col.oth⟩ := by
  have hmemA : ∀ e, e ∈ a.lits.toList ↔ a.lits[e.1]? = some e.2 := fun e =>
    Std.TreeMap.mem_toList_iff_getElem?_eq_some
  have hmemB : ∀ e, e ∈ b.lits.toList ↔ b.lits[e.1]? = some e.2 := fun e =>
    Std.TreeMap.mem_toList_iff_getElem?_eq_some
  unfold merge
  split
  · simp only
    rw [Std.TreeMap.foldl_eq_foldl_toList, Std.TreeMap.foldl_eq_foldl_toList]
    have hL := Tab.foldl_get (fun r k => r.1[k]?) (litsR conj (a.hi - b.lo)) (litsRF conj _)
      (litsR_get conj (a.hi - b.lo)) b.lits.toList (a.lits, a.dead || b.dead)
      (Tab.distinct_toList _)
    have hF := Tab.foldl_flag (fun r k => r.1[k]?) (litsR conj (a.hi - b.lo)) (litsRF conj _)
      (litsR_get conj (a.hi - b.lo)) (·.2) (litsRZ conj) (litsR_flag conj (a.hi - b.lo))
      b.lits.toList
      (a.lits, a.dead || b.dead) (Tab.distinct_toList _)
    have hO := Tab.foldl_get (fun m k => m[k]?) (othR (a.hi - b.lo)) (othRF _)
      (othR_get (a.hi - b.lo)) b.oth.toList a.oth (Tab.distinct_toList _)
    have := ha.le; have := hb.le
    refine inv_merge conj ha hb id (· + (a.hi - b.lo)) (fun _ _ h => h) (fun _ _ h => by omega)
      (fun i h1 h2 => ⟨h1, by simp only [id]; omega⟩) (fun j h1 h2 => ⟨by omega, by omega⟩)
      (fun i j h1 h2 => by simp only [id]; omega) (by omega) (fun k => ?_) (fun k => ?_) ?_
    · simp only at hL
      rw [hL k, Tab.lookup_toList]
      cases b.lits[k]? <;> cases a.lits[k]? <;> rfl
    · rw [hO k, Tab.lookup_toList]
      cases b.oth[k]? <;> cases a.oth[k]? <;> rfl
    · rw [hF, Bool.or_eq_true, Bool.or_eq_true,
        any_shared conj _ hmemB (comb conj) _ (litsRZ_iff conj), or_assoc]
  · simp only
    rw [Std.TreeMap.foldl_eq_foldl_toList, Std.TreeMap.foldl_eq_foldl_toList]
    have hL := Tab.foldl_get (fun r k => r.1[k]?) (litsL conj (b.lo - a.hi)) (litsLF conj _)
      (litsL_get conj (b.lo - a.hi)) a.lits.toList (b.lits, a.dead || b.dead)
      (Tab.distinct_toList _)
    have hF := Tab.foldl_flag (fun r k => r.1[k]?) (litsL conj (b.lo - a.hi)) (litsLF conj _)
      (litsL_get conj (b.lo - a.hi)) (·.2) (litsLZ conj) (litsL_flag conj (b.lo - a.hi))
      a.lits.toList
      (b.lits, a.dead || b.dead) (Tab.distinct_toList _)
    have hO := Tab.foldl_get (fun m k => m[k]?) (othL (b.lo - a.hi))
      (fun _ x => (x.1 + (b.lo - a.hi), ()))
      (othL_get (b.lo - a.hi)) a.oth.toList b.oth (Tab.distinct_toList _)
    have := ha.le; have := hb.le
    refine inv_merge conj ha hb (· + (b.lo - a.hi)) id (fun _ _ h => by omega) (fun _ _ h => h)
      (fun i h1 h2 => ⟨by omega, by omega⟩) (fun j h1 h2 => ⟨by simp only [id]; omega, h2⟩)
      (fun i j h1 h2 => by simp only [id]; omega) (by omega) (fun k => ?_) (fun k => ?_) ?_
    · simp only at hL
      rw [hL k, Tab.lookup_toList]
      cases a.lits[k]? <;> cases b.lits[k]? <;> rfl
    · rw [hO k, Tab.lookup_toList]
      cases a.oth[k]? <;> cases b.oth[k]? <;> rfl
    · rw [hF, Bool.or_eq_true, Bool.or_eq_true, any_shared conj (A := b.lits) _ hmemA
        (fun u v => comb conj v u) _ (litsLZ_iff conj), or_assoc]
      constructor
      · rintro (h | h | ⟨k, j, v, i, u, h1, h2, h3⟩)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨k, i, u, j, v, h2, h1, h3⟩)
      · rintro (h | h | ⟨k, i, u, j, v, h1, h2, h3⟩)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨k, j, v, i, u, h2, h1, h3⟩)

/-- A state whose combined chain is a node of the connective. -/
def Good (conj : Bool) (s : St) : Prop :=
  s.Inv conj ∧ s.absorbed conj = false ∧ 2 ≤ s.size

/-- For a state satisfying the invariant, every entry of `s.col.lits` is a literal of `s` at some
position. -/
theorem mem_lits {conj : Bool} {s : St} (hs : s.Inv conj) {e : ListPoly × SignSet}
    (he : e ∈ s.col.lits) : ∃ i, s.lits[e.1]? = some (i, e.2) :=
  (Tab.mem_drop hs.lits e.1 e.2).mp he

/-- For a state satisfying the invariant, every entry of `s.col.oth` is another child of `s` at some
position. -/
theorem mem_oth {conj : Bool} {s : St} (hs : s.Inv conj) {e : Formula × Unit}
    (he : e ∈ s.col.oth) : ∃ i, s.oth[e.1]? = some (i, e.2) :=
  (Tab.mem_drop hs.oth e.1 e.2).mp he

/-- For a state satisfying the invariant, every other-child entry of `s.col` differs from
`unit conj` and is neither an atom nor a node of the selected connective. -/
theorem item_col {conj : Bool} {s : St} (hs : s.Inv conj) {e : Formula × Unit}
    (he : e ∈ s.col.oth) : e.1 ≠ unit conj ∧ isAtom e.1 = false ∧ isNode conj e.1 = false := by
  obtain ⟨i, h⟩ := mem_oth hs he
  exact hs.item _ _ h

/-- In a good state no literal has the condition `zsign conj` or `usign conj`. -/
theorem good_lits (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ e ∈ s.col.lits, e.2 ≠ zsign conj ∧ e.2 ≠ usign conj := by
  intro e he
  obtain ⟨i, h⟩ := mem_lits hs.1 he
  refine ⟨fun hz => ?_, hs.1.sign _ _ h⟩
  have hd : s.dead = false := by
    have := hs.2.1; simp only [absorbed, Bool.or_eq_false_iff] at this; exact this.1
  have := hs.1.dead.mpr ⟨e.1, i, by rw [h, hz]⟩
  rw [hd] at this; exact nomatch this

/-- For a state satisfying the invariant, if `zero conj` is not among the other children of `s`, no
other child in `s.col` is `zero conj`. -/
theorem not_zero {conj : Bool} {s : St} (hs : s.Inv conj) (h : s.oth.contains (zero conj) = false) :
    ∀ e ∈ s.col.oth, e.1 ≠ zero conj := by
  intro e he hz
  obtain ⟨i, hi⟩ := mem_oth hs he
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← hz, hi] at h
  exact nomatch h

/-- In a good state the children of the combined chain are neither constants nor nodes of the
connective. -/
theorem items_good (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ φ ∈ s.col.items, isConst φ = false ∧ isNode conj φ = false := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁, h₂⟩ := good_lits conj hs e he
    obtain ⟨k, hk, -⟩ := atom_of conj h₁ h₂ e.1
    rw [hk]; exact ⟨rfl, by cases conj <;> rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, -, hn⟩ := item_col hs.1 he
    have hz : e.1 ≠ zero conj := by
      have := hs.2.1; simp only [absorbed, Bool.or_eq_false_iff] at this
      exact not_zero hs.1 this.2 e he
    refine ⟨?_, hn⟩
    cases hc : isConst e.1
    · rfl
    · rcases isConst_eq conj hc with h | h
      · exact absurd h hu
      · exact absurd h hz

/-- The list of formulas supplied to `join` has one entry per literal-table entry and one per
other-child entry. -/
theorem length_items (s : St) : s.col.items.length = s.size := by
  simp [col, Col.items, size, Tab.length_ord]

/-- The combined chain of a good state is `build conj` of its children. -/
theorem out_good (conj : Bool) {s : St} (hs : s.Good conj) :
    s.out conj = build conj s.col.items := by
  rw [out_eq]
  exact join_build conj _ fun φ h => (items_good conj hs φ h).1

/-- Flattening the combined chain of a good state gives the state's list of children followed
by `acc`. -/
theorem parts_out (conj : Bool) {s : St} (hs : s.Good conj) (acc : List Formula) :
    parts conj (s.out conj) acc = s.col.items ++ acc := by
  rw [out_good conj hs]
  refine parts_build conj _ (fun h => ?_) (fun φ h => (items_good conj hs φ h).2) acc
  have h1 := length_items s
  rw [h, List.length_nil] at h1
  have := hs.2.2
  omega

/-- The combined chain of a good state is a node of its connective. -/
theorem out_node {c : Bool} {s : St} (hs : s.Good c) : ∃ a b, s.out c = node c a b := by
  obtain ⟨a, b, hab⟩ := build_node c (l := s.col.items) (by rw [length_items]; exact hs.2.2)
  exact ⟨a, b, by rw [out_good c hs, hab]⟩

/-- The combined chain of a good state of the other connective is not a node of `conj`, not an atom
and not `unit conj`. -/
theorem out_opp {c conj : Bool} (h : c ≠ conj) {s : St} (hs : s.Good c) :
    isNode conj (s.out c) = false ∧ isAtom (s.out c) = false ∧ s.out c ≠ unit conj := by
  obtain ⟨a, b, hab⟩ := out_node hs
  rw [hab]
  exact isNode_node h a b

/-- Adding the children of a good state to a list collect state `c` one at a time gives the
`KeySeq.mergeL` of `c` and `s.col`. -/
theorem fold_items (conj : Bool) {s : St} (hs : s.Good conj) (c : Col) :
    s.col.items.foldl (Col.step conj) c =
      ⟨KeySeq.mergeL (comb conj) c.lits s.col.lits,
        KeySeq.mergeL (fun x _ => x) c.oth s.col.oth⟩ := by
  rw [Col.items, List.foldl_append, foldl_step_lits conj s.col.lits (good_lits conj hs),
    foldl_step_oth conj s.col.oth
      (fun e he => ⟨(item_col hs.1 he).1, (item_col hs.1 he).2.1⟩)]
  simp only
  rw [KeySeq.foldl_pushL _ _ s.col.lits hs.1.lits.distinct,
    KeySeq.foldl_pushL _ _ s.col.oth hs.1.oth.distinct]

/-- Starting from a state `s` satisfying `Inv`, adding a list of children whose root constructors
differ from the selected connective preserves `Inv`. The resulting list state is the left fold of
`Col.step conj` over those children from `s.col`. -/
theorem steps_spec (conj : Bool) :
    ∀ (l : List Formula) {s : St}, s.Inv conj → (∀ ψ ∈ l, isNode conj ψ = false) →
      (l.foldl (St.step conj) s).Inv conj ∧
        (l.foldl (St.step conj) s).col = l.foldl (Col.step conj) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | ψ :: l, s, hs, hl => by
    obtain ⟨w, hc⟩ := step_spec conj hs (hl ψ (.head _))
    obtain ⟨w', hc'⟩ := steps_spec conj l w fun x hx => hl x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

end St

/-- The formula `s.atom p` is neither a node of the connective nor `expandable`. -/
theorem atom_leaf (conj : Bool) (s : SignSet) (p : ListPoly) :
    isNode conj (s.atom p) = false ∧ expandable (s.atom p) = false := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := s <;> cases conj <;> exact ⟨rfl, rfl⟩

/-- `literal p s` is neither a node of the connective nor `expandable`. -/
theorem literal_leaf (conj : Bool) (p : ListPoly) (s : SignSet) :
    isNode conj (literal p s) = false ∧ expandable (literal p s) = false := by
  unfold literal
  dsimp only
  split
  · split <;> cases conj <;> exact ⟨rfl, rfl⟩
  · exact atom_leaf conj _ _

/-- A simplified formula, a chain still in its collect state, a chain to combine, or a
literal. -/
inductive Res where
  | done (f : Formula)
  | pend (conj : Bool) (s : St)
  /-- A chain no child of which merged: `combine conj cs`, computed when it is consumed. -/
  | lazy (conj : Bool) (cs : List Formula)
  /-- `literal p s` for a polynomial that is not constant, never inspected before it is
  consumed. -/
  | lit (p : ListPoly) (s : SignSet)

/-- The simplified formula. -/
def Res.toF : Res → Formula
  | .done f => f
  | .pend conj s => s.out conj
  | .lazy conj cs => combine conj cs
  | .lit p s => literal p s

/-- The invariant of a result. -/
def Res.Good : Res → Prop
  | .pend conj s => s.Good conj
  | .lazy conj cs => ∀ φ ∈ cs, isNode conj φ = false
  | _ => True

/-- Add a simplified child given as a formula. -/
def absorbF (conj : Bool) (s : St) (f : Formula) : St :=
  if isNode conj f then (parts conj f []).foldl (St.step conj) s else s.step conj f

/-- Add a simplified child to the collect state of a chain. -/
def absorb (conj : Bool) (s : St) : Res → St
  | .pend c x => if c = conj then s.merge conj x else s.step conj (x.out c)
  | .done f => absorbF conj s f
  | .lazy c cs => absorbF conj s (combine c cs)
  | .lit p t => s.step conj (literal p t)

/-- The result of a chain from its collect state. -/
def finish (conj : Bool) (s : St) : Res :=
  if s.absorbed conj then .done (zero conj)
  else if s.size ≤ 1 then .done (s.out conj)
  else .pend conj s

/-- Absorbing any formula into a state satisfying `Inv` preserves `Inv` and agrees with adding to
the list form by `Col.step`, in order, the formula's parts obtained by flattening its outermost
occurrences of the connective selected by `conj`, with the whole formula as a single part when its
root has a different constructor. -/
theorem absorbF_spec (conj : Bool) {s : St} (hs : s.Inv conj) (f : Formula) :
    (absorbF conj s f).Inv conj ∧
      (absorbF conj s f).col = (parts conj f []).foldl (Col.step conj) s.col := by
  unfold absorbF
  split
  · exact St.steps_spec conj _ hs fun ψ h =>
      (isNode_parts conj f [] ψ h).resolve_left (by simp)
  · rename_i hn
    have hn : isNode conj f = false := by simpa using hn
    rw [parts_leaf conj hn]
    exact St.step_spec conj hs hn

/-- Starting from a state `s` satisfying `Inv`, adding a `Good` result preserves `Inv`. The list
form of the resulting state is obtained from `s.col` by adding with `Col.step conj`, in order, the
parts of the result's formula: flatten its outermost occurrences of the connective selected by
`conj` from left to right, and take each subformula whose root has a different constructor as one
part. -/
theorem absorb_spec (conj : Bool) {s : St} (hs : s.Inv conj) {r : Res} (hr : r.Good) :
    (absorb conj s r).Inv conj ∧
      (absorb conj s r).col = (parts conj r.toF []).foldl (Col.step conj) s.col := by
  cases r with
  | done f => exact absorbF_spec conj hs f
  | lazy c cs => exact absorbF_spec conj hs _
  | lit p t =>
    rw [absorb, Res.toF, parts_leaf conj (literal_leaf conj p t).1]
    exact St.step_spec conj hs (literal_leaf conj p t).1
  | pend c x =>
    by_cases hc : c = conj
    · subst hc
      simp only [absorb, ite_true]
      obtain ⟨w, hcol⟩ := St.merge_spec c hs hr.1
      refine ⟨w, ?_⟩
      rw [hcol, Res.toF, St.parts_out c hr, List.append_nil, St.fold_items c hr]
    · simp only [absorb, hc, ite_false]
      obtain ⟨hn, -, -⟩ := St.out_opp hc hr
      rw [Res.toF, parts_leaf conj hn]
      exact St.step_spec conj hs hn

/-- The children of a chain from its simplified children. -/
def chainParts (conj : Bool) (rs : List Res) : List Formula :=
  rs.foldr (fun r acc => parts conj r.toF acc) []

/-- Folding `Col.step` over `chainParts conj rs` is folding it, for each result of `rs` in turn,
over the parts of the result's formula obtained by flattening its outermost occurrences of the
connective selected by `conj`, with the whole formula as a single part when its root has a
different constructor. -/
theorem foldl_chainParts (conj : Bool) :
    ∀ (rs : List Res) (c : Col), (chainParts conj rs).foldl (Col.step conj) c =
      rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) c
  | [], _ => rfl
  | r :: rs, c => by
    rw [chainParts, List.foldr_cons, parts_acc, List.foldl_append, List.foldl_cons]
    exact foldl_chainParts conj rs _

/-- Starting from a state `s` satisfying `Inv`, absorbing `Good` results in order preserves `Inv`.
The list form of the resulting state is obtained from `s.col` by adding with `Col.step conj`, for
each result in turn, the parts of its formula: flatten its outermost occurrences of the connective
selected by `conj` from left to right, and take each subformula whose root has a different
constructor as one part. -/
theorem foldl_absorb (conj : Bool) :
    ∀ (rs : List Res) {s : St}, s.Inv conj → (∀ r ∈ rs, r.Good) →
      (rs.foldl (absorb conj) s).Inv conj ∧ (rs.foldl (absorb conj) s).col =
        rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | r :: rs, s, hs, h => by
    obtain ⟨w, hc⟩ := absorb_spec conj hs (h r (.head _))
    obtain ⟨w', hc'⟩ := foldl_absorb conj rs w fun x hx => h x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

/-- The result `finish conj s` of a state satisfying the invariant is good, and its formula is the
combined chain of `s.col`. -/
theorem finish_spec (conj : Bool) {s : St} (hs : s.Inv conj) :
    (finish conj s).Good ∧ (finish conj s).toF = s.col.out conj := by
  unfold finish
  split
  · rename_i ha
    refine ⟨trivial, (join_zero conj _ ?_).symm⟩
    simp only [St.absorbed, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · obtain ⟨p, i, h⟩ := hs.dead.mp ha
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(p, zsign conj), ?_, atom_zsign conj p⟩)
      exact (Tab.mem_drop hs.lits _ _).mpr ⟨i, h⟩
    · rw [Std.TreeMap.contains_eq_isSome_getElem?] at ha
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(zero conj, ()), ?_, rfl⟩)
      exact (Tab.mem_drop hs.oth _ _).mpr ⟨x.1, hx⟩
  · split
    · exact ⟨trivial, St.out_eq conj s⟩
    · rename_i ha hle
      exact ⟨⟨hs, by simpa using ha, by omega⟩, St.out_eq conj s⟩

/-- Whether two connectives agree. -/
def same : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

/-- How a chain combines its simplified children. -/
inductive Plan where
  /-- Collect the children into one state. -/
  | merge
  /-- Pass up the only child that is not a unit, a chain of the other connective. -/
  | solo (r : Res)
  /-- Combine the children as a list. -/
  | flat

/-- The rest of the children, once `solo` is ruled out: merge if one of them merges. -/
def planRest (conj : Bool) : List Res → Plan
  | [] => .flat
  | .pend c _ :: rs => if same c conj then .merge else planRest conj rs
  | .lazy c _ :: rs => if same c conj then .merge else planRest conj rs
  | _ :: rs => planRest conj rs

/-- One pass: merge if a child merges, else the only child that is not a unit if it is a chain
of the other connective, else flat. -/
def plan (conj : Bool) : Option Res → List Res → Plan
  | none, [] => .flat
  | some r, [] => .solo r
  | cand, .done f :: rs => if isUnitF conj f then plan conj cand rs else planRest conj rs
  | _, .lit .. :: rs => planRest conj rs
  | cand, .pend c x :: rs =>
    if same c conj then .merge
    else match cand with
      | none => plan conj (some (.pend c x)) rs
      | some _ => planRest conj rs
  | cand, .lazy c cs :: rs =>
    if same c conj then .merge
    else match cand with
      | none => plan conj (some (.lazy c cs)) rs
      | some _ => planRest conj rs

/-- How a child enters a plan. -/
inductive Kind where
  | unit
  | merge
  | cand
  | other

/-- How a child enters `plan`: a unit, a chain that merges, a chain of the other connective,
or anything else. -/
def kind (conj : Bool) : Res → Kind
  | .done f => bif isUnitF conj f then .unit else .other
  | .lit .. => .other
  | .pend c _ => bif same c conj then .merge else .cand
  | .lazy c _ => bif same c conj then .merge else .cand

/-- `plan conj none [a, b]`, without list recursion. -/
def plan2 (conj : Bool) (a b : Res) : Plan :=
  match kind conj a, kind conj b with
  | .merge, _ => .merge
  | _, .merge => .merge
  | .cand, .unit => .solo a
  | .unit, .cand => .solo b
  | _, _ => .flat

/-- The only child that is not a unit, a chain of the other connective, passed up as a collect
state: a pending chain unchanged, a lazy chain collected, or `flat` when collecting it does not
give a pending chain. -/
def pass (r flat : Res) : Res :=
  match r with
  | .lazy c cs =>
    match finish c (cs.foldl (St.step c) St.empty) with
    | .pend c' x => .pend c' x
    | _ => flat
  | r => r

/-- `combine` of the simplified children of a chain. -/
def chainImpl (conj : Bool) (rs : List Res) : Res :=
  match rs with
  | [a, b] =>
    match plan2 conj a b with
    | .merge => finish conj (absorb conj (absorb conj St.empty a) b)
    | .solo r => pass r (.lazy conj (parts conj a.toF (parts conj b.toF [])))
    | .flat => .lazy conj (parts conj a.toF (parts conj b.toF []))
  | rs =>
  match plan conj none rs with
  | .merge => finish conj (rs.foldl (absorb conj) St.empty)
  | .solo r => pass r (.lazy conj (rs.foldr (fun r acc => parts conj r.toF acc) []))
  | .flat => .lazy conj (rs.foldr (fun r acc => parts conj r.toF acc) [])

/-- Whether a result is `unit conj`. -/
def Res.isUnit (conj : Bool) : Res → Bool
  | .done f => isUnitF conj f
  | _ => false

/-- A chain of the other connective. -/
def Cand (conj : Bool) (r : Res) : Prop :=
  ∃ c, c ≠ conj ∧ ((∃ x, r = .pend c x) ∨ ∃ cs, r = .lazy c cs)

/-- Connectives that `same` does not identify are distinct. -/
theorem ne_of_same {c conj : Bool} (h : ¬ same c conj = true) : c ≠ conj := by
  cases c <;> cases conj <;> simp_all [same]

/-- Adding the formula of a result whose `isUnit conj` test holds leaves a list collect state
unchanged. -/
theorem unit_parts (conj : Bool) {r : Res} (h : r.isUnit conj = true) (c : Col) :
    (parts conj r.toF []).foldl (Col.step conj) c = c := by
  match r, h with
  | .done f, h =>
    simp only [Res.isUnit, St.isUnitF_eq, decide_eq_true_eq] at h
    subst h
    have hu : isNode conj (unit conj) = false := by cases conj <;> rfl
    have ha : isAtom (unit conj) = false := by cases conj <;> rfl
    rw [Res.toF, parts_leaf conj hu, List.foldl_cons, Col.step_other conj c ha, ite_eq_left rfl]
    rfl

/-- Adding in order the formulas of a list of results whose `isUnit conj` tests all hold leaves a
list collect state unchanged. -/
theorem foldl_units (conj : Bool) :
    ∀ (l : List Res), (∀ x ∈ l, x.isUnit conj = true) → ∀ c : Col,
      l.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) c = c
  | [], _, _ => rfl
  | r :: l, h, c => by
    rw [List.foldl_cons, unit_parts conj (h r (.head _))]
    exact foldl_units conj l (fun x hx => h x (.tail _ hx)) c

/-- `planRest` returns `.merge` if some child is represented as a chain of the selected connective,
a `.pend` or `.lazy` result tagged with it, and `.flat` otherwise, so it never chooses `.solo`. -/
theorem planRest_ne (conj : Bool) {r : Res} : ∀ rs, planRest conj rs ≠ .solo r
  | [] => nofun
  | .pend c _ :: rs | .lazy c _ :: rs => by
    simp only [planRest]; split
    · nofun
    · exact planRest_ne conj rs
  | .done _ :: rs | .lit .. :: rs => planRest_ne conj rs

/-- If `plan` with the candidate `r₀` chooses `solo r`, then `r = r₀` and every remaining child is
`unit conj`. -/
theorem plan_some (conj : Bool) {r : Res} :
    ∀ (r₀ : Res) (rs : List Res), plan conj (some r₀) rs = .solo r →
      r = r₀ ∧ ∀ x ∈ rs, x.isUnit conj = true
  | r₀, [], h => ⟨(Plan.solo.inj h).symm, nofun⟩
  | r₀, .done f :: rs, h => by
    simp only [plan] at h
    split at h
    · rename_i hu
      obtain ⟨h1, h2⟩ := plan_some conj r₀ rs h
      refine ⟨h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact h2 x hx
    · exact absurd h (planRest_ne conj rs)
  | r₀, .lit .. :: rs, h => absurd h (planRest_ne conj rs)
  | r₀, .pend c x :: rs, h | r₀, .lazy c x :: rs, h => by
    simp only [plan] at h
    split at h
    · nomatch h
    · exact absurd h (planRest_ne conj rs)

/-- If `plan` with no candidate chooses `solo r`, then `r` is a `.pend` or `.lazy` result tagged
with the other connective and every other child is `unit conj`. -/
theorem plan_none (conj : Bool) {r : Res} :
    ∀ rs : List Res, plan conj none rs = .solo r →
      ∃ pre post, rs = pre ++ r :: post ∧ (∀ x ∈ pre, x.isUnit conj = true) ∧
        (∀ x ∈ post, x.isUnit conj = true) ∧ Cand conj r
  | [], h => nomatch h
  | .done f :: rs, h => by
    simp only [plan] at h
    split at h
    · rename_i hu
      obtain ⟨pre, post, rfl, h1, h2, h3⟩ := plan_none conj rs h
      refine ⟨.done f :: pre, post, rfl, fun x hx => ?_, h2, h3⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact h1 x hx
    · exact absurd h (planRest_ne conj rs)
  | .lit .. :: rs, h => absurd h (planRest_ne conj rs)
  | .pend c x :: rs, h => by
    simp only [plan] at h
    split at h
    · nomatch h
    · rename_i hc
      obtain ⟨rfl, h2⟩ := plan_some conj _ rs h
      exact ⟨[], rs, rfl, nofun, h2, c, ne_of_same hc, .inl ⟨x, rfl⟩⟩
  | .lazy c cs :: rs, h => by
    simp only [plan] at h
    split at h
    · nomatch h
    · rename_i hc
      obtain ⟨rfl, h2⟩ := plan_some conj _ rs h
      exact ⟨[], rs, rfl, nofun, h2, c, ne_of_same hc, .inr ⟨cs, rfl⟩⟩

/-- A result of kind `unit` is `unit conj`. -/
theorem kind_unit {conj : Bool} {r : Res} (h : kind conj r = .unit) : r.isUnit conj = true := by
  match r, h with
  | .done f, h =>
    simp only [kind] at h
    cases hu : isUnitF conj f
    · rw [hu] at h; nomatch h
    · exact hu
  | .lit .., h => cases h
  | .pend c _, h | .lazy c _, h =>
    simp only [kind] at h; cases hc : same c conj <;> rw [hc] at h <;> cases h

/-- A result of kind `cand` is a `.pend` or `.lazy` result tagged with the other connective. -/
theorem kind_cand {conj : Bool} {r : Res} (h : kind conj r = .cand) : Cand conj r := by
  match r, h with
  | .done f, h =>
    simp only [kind] at h; cases hc : isUnitF conj f <;> rw [hc] at h <;> cases h
  | .lit .., h => cases h
  | .pend c x, h =>
    simp only [kind] at h
    cases hc : same c conj
    · exact ⟨c, ne_of_same (by simp [hc]), .inl ⟨x, rfl⟩⟩
    · rw [hc] at h; nomatch h
  | .lazy c cs, h =>
    simp only [kind] at h
    cases hc : same c conj
    · exact ⟨c, ne_of_same (by simp [hc]), .inr ⟨cs, rfl⟩⟩
    · rw [hc] at h; nomatch h

/-- If `plan2` chooses `solo r`, then `r` is one of the two children, a `.pend` or `.lazy` result
tagged with the other connective, and the other child is `unit conj`. -/
theorem plan2_solo {conj : Bool} {a b r : Res} (h : plan2 conj a b = .solo r) :
    (r = a ∧ Cand conj a ∧ b.isUnit conj = true) ∨
      (r = b ∧ a.isUnit conj = true ∧ Cand conj b) := by
  unfold plan2 at h
  cases ha : kind conj a <;> cases hb : kind conj b <;> rw [ha, hb] at h <;>
    first
    | exact .inl ⟨(Plan.solo.inj h).symm, kind_cand ha, kind_unit hb⟩
    | exact .inr ⟨(Plan.solo.inj h).symm, kind_unit ha, kind_cand hb⟩
    | cases h

/-- No child in `chainParts conj rs` is a node of the connective. -/
theorem chainParts_good (conj : Bool) :
    ∀ rs : List Res, ∀ φ ∈ chainParts conj rs, isNode conj φ = false
  | [], _, h => nomatch h
  | r :: rs, φ, h => by
    rcases isNode_parts conj r.toF _ φ h with h | h
    · exact chainParts_good conj rs φ h
    · exact h

/-- If `finish conj s` is a chain in its collect state, that state is `s` with the connective
`conj`. -/
theorem finish_pend {conj c : Bool} {s x : St} (h : finish conj s = .pend c x) :
    c = conj ∧ x = s := by
  unfold finish at h
  split at h
  · nomatch h
  · split at h
    · nomatch h
    · cases h; exact ⟨rfl, rfl⟩

/-- If adding `chainParts conj rs` to any list collect state agrees with adding the whole formula
`r.toF`, and that formula is the output of a `Good` state `x` of the other connective `c`, then
`x.out c = combine conj (chainParts conj rs)`. -/
theorem solo_out (conj : Bool) {rs : List Res} {r : Res}
    (hf : ∀ c : Col, (chainParts conj rs).foldl (Col.step conj) c =
      (parts conj r.toF []).foldl (Col.step conj) c)
    {c : Bool} (hc : c ≠ conj) {x : St} (hx : x.Good c) (he : r.toF = x.out c) :
    x.out c = combine conj (chainParts conj rs) := by
  obtain ⟨hn, ha, hu⟩ := St.out_opp hc hx
  rw [combine_eq_out, hf, he, parts_leaf conj hn, List.foldl_cons, List.foldl_nil,
    Col.step_other conj _ ha, ite_eq_right hu]
  rfl

/-- If `r` is a `Good` `.pend` or `.lazy` result tagged with the other connective, and folding
`Col.step conj` over `parts conj r.toF []` agrees with folding over `chainParts conj rs` from every
initial list collect state, then `pass r (.lazy conj (chainParts conj rs))` is `Good` and has
formula `combine conj (chainParts conj rs)`. -/
theorem pass_spec (conj : Bool) {rs : List Res} {r : Res} (hr : r.Good) (hc : Cand conj r)
    (hf : ∀ c : Col, (chainParts conj rs).foldl (Col.step conj) c =
      (parts conj r.toF []).foldl (Col.step conj) c) :
    (pass r (.lazy conj (chainParts conj rs))).Good ∧
      (pass r (.lazy conj (chainParts conj rs))).toF = combine conj (chainParts conj rs) := by
  obtain ⟨c, hc, ⟨x, rfl⟩ | ⟨cs, rfl⟩⟩ := hc
  · exact ⟨hr, solo_out conj hf hc hr rfl⟩
  · have hS := St.steps_spec c cs (St.inv_empty c) hr
    have hfin := finish_spec c hS.1
    simp only [pass]
    split
    · rename_i c' x' heq
      obtain ⟨rfl, rfl⟩ := finish_pend heq
      rw [heq] at hfin
      refine ⟨hfin.1, solo_out conj hf hc hfin.1 ?_⟩
      rw [Res.toF, combine_eq_out, ← St.col_empty, ← hS.2]
      exact hfin.2.symm
    · exact ⟨chainParts_good conj rs, rfl⟩

/-- For `Good` inputs, `chainImpl` returns a `Good` result whose formula is `combine conj` of the
concatenated `conj`-parts of their formulas. The `conj`-parts of a formula are obtained by
flattening its outermost occurrences of the connective selected by `conj`, with the whole formula
as a single part when its root has a different constructor. -/
theorem chainImpl_spec (conj : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainImpl conj rs).Good ∧ (chainImpl conj rs).toF = combine conj (chainParts conj rs) := by
  have hmerge : (finish conj (rs.foldl (absorb conj) St.empty)).Good ∧
      (finish conj (rs.foldl (absorb conj) St.empty)).toF = combine conj (chainParts conj rs) := by
    obtain ⟨w, hc⟩ := foldl_absorb conj rs (St.inv_empty conj) h
    obtain ⟨g, ht⟩ := finish_spec conj w
    refine ⟨g, ?_⟩
    rw [ht, hc, St.col_empty, ← foldl_chainParts, ← combine_eq_out]
  have hflat : (Res.lazy conj (chainParts conj rs)).Good ∧
      (Res.lazy conj (chainParts conj rs)).toF = combine conj (chainParts conj rs) :=
    ⟨chainParts_good conj rs, rfl⟩
  have hsolo : ∀ pre r post, rs = pre ++ r :: post → (∀ x ∈ pre, x.isUnit conj = true) →
      (∀ x ∈ post, x.isUnit conj = true) → ∀ c : Col, (chainParts conj rs).foldl (Col.step conj) c =
        (parts conj r.toF []).foldl (Col.step conj) c := by
    intro pre r post e h1 h2 c
    rw [foldl_chainParts, e, List.foldl_append, List.foldl_cons, foldl_units conj pre h1,
      foldl_units conj post h2]
  unfold chainImpl
  split
  · rename_i a b
    split
    · exact hmerge
    · rename_i r hp
      rcases plan2_solo hp with ⟨rfl, hc, hb⟩ | ⟨rfl, ha, hc⟩
      · exact pass_spec conj (h _ (.head _)) hc (hsolo [] _ [b] rfl nofun (by simpa using hb))
      · exact pass_spec conj (h _ (.tail _ (.head _))) hc
          (hsolo [a] _ [] rfl (by simpa using ha) nofun)
    · exact hflat
  · split
    · exact hmerge
    · rename_i r hp
      obtain ⟨pre, post, e, h1, h2, hc⟩ := plan_none conj rs hp
      exact pass_spec conj (h r (by rw [e]; simp)) hc (hsolo pre r post e h1 h2)
    · exact hflat

/-- `iffClose` on results. -/
def iffCloseRes (a b : Res) : Res :=
  match b.toF with
  | .tt => a
  | .ff => .done (neg a.toF)
  | _ => .done (pick (.iff a.toF b.toF))

/-- `isConst` of a result, without building a collect state's chain. -/
def Res.isConst : Res → Bool
  | .pend .. => false
  | r => Simplify.isConst r.toF

/-- For a good result, `Res.isConst` is `isConst` of its formula: whether that formula is `.tt` or
`.ff`. -/
theorem Res.isConst_eq {r : Res} (h : r.Good) : r.isConst = Simplify.isConst r.toF := by
  cases r with
  | pend c s =>
    obtain ⟨a, b, hab⟩ := St.out_node (c := c) (s := s) h
    show false = Simplify.isConst (s.out c)
    rw [hab]
    cases c <;> rfl
  | _ => rfl

/-- `iffOpen` on results. -/
def iffOpenRes (f : Bool → Formula → Res) (pos : Bool) (q : Formula) (a : Res) : Res :=
  if a.isConst then f (constPos pos a.toF) q else iffCloseRes a (f pos q)

/-- `joinIff` on results. -/
def joinIffRes (f : Bool → Formula → Res) (pos : Bool) (p q : Formula) : Res :=
  if isConst p then f (constPos pos p) q
  else if isConst q then f (constPos pos q) p
  else iffOpenRes f pos q (f true p)

/-- `isNode conj` of a result, without building a collect state's chain. -/
def Res.isNodeOf (conj : Bool) : Res → Bool
  | .done f => isNode conj f
  | .lit .. => false
  | .pend c _ => c == conj
  | .lazy c cs => isNode conj (combine c cs)

/-- `expandable` of a result: a collect state's chain or a literal is not a biconditional. -/
def Res.expandable : Res → Bool
  | .done f => Simplify.expandable f
  | .lit .. => false
  | .pend .. => false
  | .lazy c cs => Simplify.expandable (combine c cs)

/-- `expand dnf` of a result. -/
def Res.expand (dnf : Bool) : Res → Res
  | .done f => if Simplify.expandable f then .done (Simplify.expand dnf f) else .done f
  | .lazy c cs =>
    let f := combine c cs
    if Simplify.expandable f then .done (Simplify.expand dnf f) else .lazy c cs
  | r => r

/-- `smaller` of two results. -/
def Res.smaller (a b : Res) : Res :=
  if Formula.nodeCount b.toF ≤ Formula.nodeCount a.toF then b else a

/-- The chain of the connective `conj` from its simplified children `rs`, `iff` telling
whether a child was a biconditional: `expandChain` on results. -/
def chainArm (conj iff : Bool) (rs : List Res) : Res :=
  bif iff && !rs.any (Res.isNodeOf conj) && rs.any Res.expandable then
    (chainImpl conj rs).smaller (chainImpl conj (rs.map (Res.expand false))) |>.smaller
      (chainImpl conj (rs.map (Res.expand true)))
  else chainImpl conj rs

/-- `go`, returning chains that may still grow as collect states. -/
def goImpl : Nat → Bool → Formula → Res
  | 0, pos, φ => .done (if pos then φ else mkNot φ)
  | _ + 1, pos, .atom p c =>
    let s := bif pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl
    match ListPoly.constVal? (MvPoly.Kernel.normalize p) with
    | some _ => .done (literal p s)
    | none => .lit p s
  | _ + 1, pos, .tt => .done (bif pos then .tt else .ff)
  | _ + 1, pos, .ff => .done (bif pos then .ff else .tt)
  | fuel + 1, pos, .not p => goImpl fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    match cs with
    | [a, b] => chainArm pos (isIff a.2 || isIff b.2) [goImpl fuel a.1 a.2, goImpl fuel b.1 b.2]
    | cs => chainArm pos (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    match cs with
    | [a, b] =>
      chainArm (!pos) (isIff a.2 || isIff b.2) [goImpl fuel a.1 a.2, goImpl fuel b.1 b.2]
    | cs => chainArm (!pos) (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .iff p q => joinIffRes (goImpl fuel) pos p q

/-- For a good result `a` and any result `b`, `iffCloseRes a b` is good, and its formula is
`iffClose` of their formulas: `a`'s formula when `b`'s is `.tt`, its negation by `neg` when `b`'s is
`.ff`, and otherwise the smallest of their biconditional and, when that is `expandable`, its
conjunctive and disjunctive expansions, the later on a tie. -/
theorem iffCloseRes_spec {a b : Res} (ha : a.Good) :
    (iffCloseRes a b).Good ∧ (iffCloseRes a b).toF = iffClose a.toF b.toF := by
  unfold iffCloseRes iffClose
  cases b.toF
  case tt => exact ⟨ha, rfl⟩
  all_goals exact ⟨trivial, rfl⟩

/-- If `f` gives good results with the formulas of `g`, then for a good result `a`,
`iffOpenRes f pos q a` is a good result whose formula is `iffOpen g pos q` of `a`'s formula:
`g pos q` when that formula is `.tt`, `g (!pos) q` when it is `.ff`, and otherwise `iffClose` of
it and `g pos q`. -/
theorem iffOpenRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (q : Formula) {a : Res}
    (ha : a.Good) :
    (iffOpenRes f pos q a).Good ∧ (iffOpenRes f pos q a).toF = iffOpen g pos q a.toF := by
  have hc := iffCloseRes_spec (b := f pos q) ha
  rw [(hf pos q).2] at hc
  unfold iffOpenRes iffOpen
  rw [Res.isConst_eq ha]
  by_cases h : Simplify.isConst a.toF
  · simp only [h, ↓reduceIte]; exact hf _ _
  · simp only [h, ↓reduceIte, Bool.false_eq_true]; exact hc

/-- If `f` gives good results with the formulas of `g`, then `joinIffRes f pos p q` is a good result
whose formula is `joinIff g pos p q`: when `p` is `.tt` or `.ff`, `q` simplified by `g` at `pos` or
`!pos` respectively; likewise with `p` and `q` exchanged when only `q` is a constant; and otherwise
the case split of `iffOpen` on the left operand simplified at positive polarity, `g true p`. -/
theorem joinIffRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (p q : Formula) :
    (joinIffRes f pos p q).Good ∧ (joinIffRes f pos p q).toF = joinIff g pos p q := by
  have ho := iffOpenRes_spec f g hf pos q (hf true p).1
  rw [(hf true p).2] at ho
  unfold joinIffRes joinIff
  split
  · exact hf _ _
  split
  · exact hf _ _
  · exact ho

/-- A node of the connective `c` is a node of `conj` iff `c == conj`, and is not `expandable`. -/
theorem node_leaf (c conj : Bool) (a b : Formula) :
    isNode conj (node c a b) = (c == conj) ∧ Simplify.expandable (node c a b) = false := by
  cases c <;> cases conj <;> exact ⟨rfl, rfl⟩

/-- For a good result, `Res.isNodeOf conj` is `isNode conj` of its formula: whether that formula's
root is the connective selected by `conj`. -/
theorem Res.isNodeOf_eq (conj : Bool) {r : Res} (h : r.Good) :
    r.isNodeOf conj = isNode conj r.toF := by
  cases r with
  | done f => rfl
  | lazy c cs => rfl
  | lit p s => exact (literal_leaf conj p s).1.symm
  | pend c s =>
    obtain ⟨a, b, hab⟩ := St.out_node (c := c) h
    rw [Res.isNodeOf, Res.toF, hab, (node_leaf c conj a b).1]

/-- For a good result, `Res.expandable` is `expandable` of its formula: whether that formula is a
biconditional of two biconditional-free operands sharing an atom polynomial. -/
theorem Res.expandable_eq {r : Res} (h : r.Good) : r.expandable = Simplify.expandable r.toF := by
  cases r with
  | done f => rfl
  | lazy c cs => rfl
  | lit p s => exact (literal_leaf true p s).2.symm
  | pend c s =>
    obtain ⟨a, b, hab⟩ := St.out_node (c := c) h
    rw [Res.expandable, Res.toF, hab, (node_leaf c true a b).2]

/-- `Res.expand dnf` of a good result is a good result whose formula is `expand dnf` of its formula:
an `expandable` biconditional becomes its disjunctive expansion for `dnf = true` and its conjunctive
expansion otherwise, and any other formula is unchanged. -/
theorem Res.expand_spec (dnf : Bool) {r : Res} (h : r.Good) :
    (r.expand dnf).Good ∧ (r.expand dnf).toF = Simplify.expand dnf r.toF := by
  cases r with
  | done f =>
    simp only [Res.expand]
    split
    · exact ⟨trivial, rfl⟩
    · rename_i he
      exact ⟨trivial, (expand_of_not (φ := f) (by simpa using he)).symm⟩
  | lazy c cs =>
    simp only [Res.expand]
    split
    · exact ⟨trivial, rfl⟩
    · rename_i he
      exact ⟨h, (expand_of_not (φ := combine c cs) (by simpa using he)).symm⟩
  | lit p s => exact ⟨trivial, (expand_of_not (literal_leaf true p s).2).symm⟩
  | pend c s =>
    obtain ⟨a, b, hab⟩ := St.out_node (c := c) h
    refine ⟨h, ?_⟩
    simp only [Res.expand, Res.toF]
    rw [expand_of_not (by rw [hab]; exact (node_leaf c true a b).2)]

/-- `Res.smaller` of good results is a good result whose formula is `smaller` of their formulas: the
one with fewer syntax nodes, the second on a tie. -/
theorem Res.smaller_spec {a b : Res} (ha : a.Good) (hb : b.Good) :
    (a.smaller b).Good ∧ (a.smaller b).toF = Simplify.smaller a.toF b.toF := by
  unfold Res.smaller Simplify.smaller
  split
  · exact ⟨hb, rfl⟩
  · exact ⟨ha, rfl⟩

/-- For `Good` inputs, expanding the results by `Res.expand dnf` and taking their `conj`-parts
gives the concatenated `conj`-parts of the formulas after `expand dnf`. The `conj`-parts of a
formula are obtained by flattening its outermost occurrences of the connective selected by `conj`,
with the whole formula as a single part when its root has a different constructor. -/
theorem chainParts_expand (conj dnf : Bool) :
    ∀ rs : List Res, (∀ r ∈ rs, r.Good) →
      chainParts conj (rs.map (Res.expand dnf)) =
        (rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []
  | [], _ => rfl
  | r :: rs, h => by
    have ih := chainParts_expand conj dnf rs fun r' hr' => h r' (by simp [hr'])
    simp only [chainParts, List.map_cons, List.foldr_cons] at ih ⊢
    rw [(Res.expand_spec dnf (h r (by simp))).2]
    exact congrArg _ ih

/-- For `Good` inputs, `chainArm` returns a `Good` result whose formula is `expandChain conj` of
their formulas when `iff` holds, and otherwise `combine conj` of the concatenated `conj`-parts of
their formulas. The `conj`-parts of a formula are obtained by flattening its outermost occurrences
of the connective selected by `conj`, with the whole formula as a single part when its root has a
different constructor. -/
theorem chainArm_spec (conj iff : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainArm conj iff rs).Good ∧ (chainArm conj iff rs).toF =
      (bif iff then expandChain conj (rs.map Res.toF)
      else combine conj ((rs.map Res.toF).foldr (parts conj) [])) := by
  have hc := chainImpl_spec conj rs h
  have hn : (chainImpl conj rs).toF = combine conj ((rs.map Res.toF).foldr (parts conj) []) := by
    rw [hc.2, chainParts, List.foldr_map]
  have hx : ∀ dnf, (chainImpl conj (rs.map (Res.expand dnf))).Good ∧
      (chainImpl conj (rs.map (Res.expand dnf))).toF =
        combine conj ((rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []) := by
    intro dnf
    have hg : ∀ r ∈ rs.map (Res.expand dnf), r.Good := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact (Res.expand_spec dnf (h r' hr')).1
    have := chainImpl_spec conj _ hg
    exact ⟨this.1, by rw [this.2, chainParts_expand conj dnf rs h]⟩
  have hnode : rs.any (Res.isNodeOf conj) = (rs.map Res.toF).any (isNode conj) := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.isNodeOf_eq conj (h r hr)
  have hexp : rs.any Res.expandable = (rs.map Res.toF).any expandable := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.expandable_eq (h r hr)
  unfold chainArm
  cases iff
  · exact ⟨hc.1, hn⟩
  · rw [Bool.cond_true, Bool.true_and, hnode, hexp]
    cases hb : (!(rs.map Res.toF).any (isNode conj) && (rs.map Res.toF).any expandable)
    · rw [expandChain_eq conj hb]
      exact ⟨hc.1, hn⟩
    · simp only [Bool.cond_true]
      have h01 := Res.smaller_spec hc.1 (hx false).1
      have h012 := Res.smaller_spec h01.1 (hx true).1
      refine ⟨h012.1, ?_⟩
      rw [h012.2, h01.2, hn, (hx false).2, (hx true).2, expandChain, hb, Bool.cond_true]

/-- If `goImpl fuel` gives a good result with formula `go fuel` for every polarity and formula,
then applying `chainArm` to the results for the children `cs` gives a good result. Its formula is
`expandChain` of the simplified children when an original child is a biconditional, and otherwise
`combine conj` of the concatenated parts of the simplified children, obtained by flattening their
outermost occurrences of the connective selected by `conj` from left to right, taking a formula
with any other root constructor as one part. -/
theorem chain_arm (conj : Bool) (fuel : Nat) (cs : List (Bool × Formula))
    (ih : ∀ c : Bool × Formula, (goImpl fuel c.1 c.2).Good ∧
      (goImpl fuel c.1 c.2).toF = go fuel c.1 c.2) :
    (chainArm conj (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)).Good ∧
      (chainArm conj (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)).toF =
        bif cs.any (fun c => isIff c.2) then expandChain conj (cs.map fun c => go fuel c.1 c.2)
        else combine conj (cs.foldr (fun c acc => parts conj (go fuel c.1 c.2) acc) []) := by
  have hg : ∀ r ∈ cs.map (fun c => goImpl fuel c.1 c.2), Res.Good r := fun r hr => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
    exact (ih c).1
  refine ⟨(chainArm_spec conj _ _ hg).1, ?_⟩
  rw [(chainArm_spec conj _ _ hg).2, List.map_map]
  have : (Res.toF ∘ fun c : Bool × Formula => goImpl fuel c.1 c.2) = fun c => go fuel c.1 c.2 :=
    funext fun c => (ih c).2
  rw [this, List.foldr_map]

/-- `goImpl fuel pos φ` is a good result whose formula is `go fuel pos φ`, the fuel-limited
simplification of `φ` for `pos = true` and of its negation for `pos = false`. At zero fuel that
formula is `φ` or `mkNot φ` respectively. -/
theorem goImpl_spec : ∀ (fuel : Nat) (pos : Bool) (φ : Formula),
    (goImpl fuel pos φ).Good ∧ (goImpl fuel pos φ).toF = go fuel pos φ
  | 0, _, _ => ⟨trivial, rfl⟩
  | _ + 1, pos, .atom p c => by
    rw [goImpl, go]
    dsimp only
    split <;> exact ⟨trivial, by cases pos <;> rfl⟩
  | _ + 1, pos, .tt => ⟨trivial, by cases pos <;> rfl⟩
  | _ + 1, pos, .ff => ⟨trivial, by cases pos <;> rfl⟩
  | fuel + 1, pos, .not p => by
    rw [goImpl, go]
    exact goImpl_spec fuel (!pos) p
  | fuel + 1, pos, .iff p q => by
    rw [goImpl, go]
    exact joinIffRes_spec _ _ (goImpl_spec fuel) pos p q
  | fuel + 1, pos, .and p q => by
    have h := chain_arm pos fuel (chain pos pos (.and p q) []) (fun c => goImpl_spec fuel c.1 c.2)
    rw [goImpl, go]
    dsimp only
    split
    · rename_i a b e
      rw [e] at h
      simp only [e]
      simpa [List.any_cons, List.any_nil, Bool.or_false] using h
    · exact h
  | fuel + 1, pos, .or p q => by
    have h := chain_arm (!pos) fuel (chain (!pos) pos (.or p q) [])
      (fun c => goImpl_spec fuel c.1 c.2)
    rw [goImpl, go]
    dsimp only
    split
    · rename_i a b e
      rw [e] at h
      simp only [e]
      simpa [List.any_cons, List.any_nil, Bool.or_false] using h
    · exact h

end Simplify.Tree

/-- An equivalent formula in negation normal form, apart from biconditionals, with
primitive atoms and merged sign conditions (see the module docstring of
`HexVirtualSubst.Simplify`). The fuel covers the depth of `φ` and the two levels an
expansion of a biconditional adds. -/
def Formula.simplify (φ : Formula) : Formula :=
  (Simplify.Tree.goImpl (Formula.nodeCount φ + 2) true φ).toF

/-- `Formula.simplify φ` is `Simplify.go` at fuel `Formula.nodeCount φ + 2` and positive polarity.
-/
theorem Formula.simplify_eq_go (φ : Formula) :
    Formula.simplify φ = Simplify.go (Formula.nodeCount φ + 2) true φ :=
  (Simplify.Tree.goImpl_spec _ true φ).2

/-- `Formula.simplify` in compiled code, which runs `Simplify.goC` (`Simplify.go_eq_goC`). -/
def Formula.simplifyC (φ : Formula) : Formula := Simplify.go (Formula.nodeCount φ + 2) true φ

/-- For every `φ`, the entry points `Formula.simplify` and `Formula.simplifyC` give the same
positive-polarity simplification with fuel `Formula.nodeCount φ + 2`. -/
@[csimp] theorem Formula.simplify_eq_simplifyC : @Formula.simplify = @Formula.simplifyC :=
  funext Formula.simplify_eq_go

end Hex.VirtualSubst
