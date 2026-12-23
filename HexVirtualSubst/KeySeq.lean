/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic
public import Std.Data.TreeMap.Lemmas
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
Sequences of entries with distinct keys, kept in order of insertion.

An entry is added at either end: `push` adds a new key at the back and `cons` at the
front, and an existing key's value is combined with the new one, the entry staying in
place under `push` and moving to the front under `cons`. `merge` combines two sequences,
the first before the second, by adding the entries of the smaller one to the larger.
A merge moves at most as many entries as were added to its smaller side, so merging
sequences built from `n` additions, in any pattern, moves `O(n log n)` entries, besides
work bounded in terms of `cap` per operation on short sequences and on a change of
representation.

The list operations `pushL`, `consL` and `mergeL` specify the structure `KeySeq`, which
keeps at most `cap` entries in a list, last entry first, and more in a `KeyTree`: a search tree on integer
positions (decreasing at the front, increasing at the back) with a hash index from keys
to positions.
-/

namespace Hex.VirtualSubst

namespace KeySeq

variable {κ β : Type} [BEq κ] [LawfulBEq κ]

/-- Pairwise distinct keys. -/
abbrev Distinct (l : List (κ × β)) : Prop := l.Pairwise fun a b => a.1 ≠ b.1

/-- `e` with `b` combined into its value when its key is `k`. -/
def bump (f : β → β → β) (k : κ) (b : β) (e : κ × β) : κ × β :=
  if e.1 == k then (e.1, f e.2 b) else e

/-- `e` with the value of its key in `B` combined into its value, if there is one. -/
def upd (f : β → β → β) (B : List (κ × β)) (e : κ × β) : κ × β :=
  match B.lookup e.1 with
  | some x => (e.1, f e.2 x)
  | none => e

/-- Add `(k, b)` at the back, or combine `b` into the value of an existing key `k`. -/
def pushL (f : β → β → β) (l : List (κ × β)) (k : κ) (b : β) : List (κ × β) :=
  match l.lookup k with
  | some _ => l.map (bump f k b)
  | none => l ++ [(k, b)]

/-- Add `(k, b)` at the front, combining `b` with the value of an existing key `k`,
whose entry moves to the front. -/
def consL (f : β → β → β) (l : List (κ × β)) (k : κ) (b : β) : List (κ × β) :=
  match l.lookup k with
  | some a => (k, f b a) :: l.filter fun e => e.1 != k
  | none => (k, b) :: l

/-- The value `pushL` leaves at `k`. -/
def pushVal (f : β → β → β) (l : List (κ × β)) (k : κ) (b : β) : β :=
  match l.lookup k with
  | some a => f a b
  | none => b

/-- The value `consL` leaves at `k`. -/
def consVal (f : β → β → β) (l : List (κ × β)) (k : κ) (b : β) : β :=
  match l.lookup k with
  | some a => f b a
  | none => b

/-- `A` followed by `B`: the entries of `A`, combined with those of `B` on shared keys,
then the entries of `B` with new keys. -/
def mergeL (f : β → β → β) (A B : List (κ × β)) : List (κ × β) :=
  A.map (upd f B) ++ B.filter fun x => (A.lookup x.1).isNone

/-- Some entry's value satisfies `z`. -/
def anyVal (z : β → Bool) (l : List (κ × β)) : Bool := l.any fun e => z e.2

/-- `l.lookup k` is `none` exactly when no entry of `l` has key `k`. -/
theorem lookup_none_iff {l : List (κ × β)} {k : κ} : l.lookup k = none ↔ ∀ e ∈ l, e.1 ≠ k := by
  rw [List.lookup_eq_none_iff]
  constructor
  · intro h e he hk
    have := h e he
    rw [hk, bne_self_eq_false] at this
    exact Bool.false_ne_true this
  · intro h e he
    rw [bne_iff_ne]
    exact fun hk => h e he hk.symm

/-- Looking up `k` in a list headed by `(k, b)` gives `b`. -/
theorem lookup_cons_self' (k : κ) (b : β) (l : List (κ × β)) : ((k, b) :: l).lookup k = some b := by
  simp only [List.lookup_cons, BEq.rfl]

/-- Looking up `k'` past a head entry with a different key `k` is looking it up in the tail. -/
theorem lookup_cons_ne {k k' : κ} (h : k' ≠ k) (b : β) (l : List (κ × β)) :
    ((k, b) :: l).lookup k' = l.lookup k' := by
  simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h]

/-- In a list with distinct keys, `l.lookup k = some a` exactly when `(k, a)` is an entry of `l`. -/
theorem lookup_some_iff {l : List (κ × β)} (hl : Distinct l) {k : κ} {a : β} :
    l.lookup k = some a ↔ (k, a) ∈ l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨k', b⟩ := e
    rw [Distinct, List.pairwise_cons] at hl
    rw [List.mem_cons]
    by_cases hk : k = k'
    · subst hk
      rw [lookup_cons_self', Option.some.injEq]
      constructor
      · intro h; exact .inl (by rw [h])
      · rintro (h | h)
        · exact (Prod.mk.inj h).2.symm
        · exact absurd rfl (hl.1 (k, a) h)
    · rw [lookup_cons_ne hk, ih hl.2]
      constructor
      · exact .inr
      · rintro (h | h)
        · exact absurd (Prod.mk.inj h).1 hk
        · exact h

/-- `l.lookup k` is defined exactly when some entry of `l` has key `k`. -/
theorem lookup_isSome_iff {l : List (κ × β)} {k : κ} :
    (l.lookup k).isSome ↔ ∃ e ∈ l, e.1 = k := by
  rw [List.lookup_isSome_iff]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨e, he, (beq_iff_eq.mp h).symm⟩
  · rintro ⟨e, he, h⟩; exact ⟨e, he, beq_iff_eq.mpr h.symm⟩

/-- Mapping a key-preserving function over the entries does not change whether a key is absent. -/
theorem lookup_map_keys {l : List (κ × β)} {g : κ × β → κ × β} (hg : ∀ e, (g e).1 = e.1)
    (k : κ) : ((l.map g).lookup k).isNone = (l.lookup k).isNone := by
  rw [Bool.eq_iff_iff]
  simp only [Option.isNone_iff_eq_none, lookup_none_iff, List.mem_map]
  constructor
  · intro h e he; rw [← hg e]; exact h _ ⟨e, he, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩; rw [hg e]; exact h e he

omit [LawfulBEq κ] in
/-- `bump` preserves the key of an entry. -/
theorem bump_fst (f : β → β → β) (k : κ) (b : β) (e : κ × β) : (bump f k b e).1 = e.1 := by
  unfold bump; split <;> rfl

/-- `bump f k b` leaves an entry whose key is not `k` unchanged. -/
theorem bump_of_ne (f : β → β → β) {k : κ} (b : β) {e : κ × β} (h : e.1 ≠ k) :
    bump f k b e = e := by
  unfold bump; rw [beq_eq_false_iff_ne.mpr h]; rfl

/-- `bump f k b` combines `b` into the value of an entry whose key is `k`. -/
theorem bump_of_eq (f : β → β → β) {k : κ} (b : β) {e : κ × β} (h : e.1 = k) :
    bump f k b e = (e.1, f e.2 b) := by
  unfold bump; rw [beq_iff_eq.mpr h]; rfl

omit [LawfulBEq κ] in
/-- `upd` preserves the key of an entry. -/
theorem upd_fst (f : β → β → β) (B : List (κ × β)) (e : κ × β) : (upd f B e).1 = e.1 := by
  unfold upd; split <;> rfl

omit [LawfulBEq κ] in
/-- `upd f B e` depends on `B` only through the lookup of the key of `e`. -/
theorem upd_congr (f : β → β → β) {B B' : List (κ × β)} {e : κ × β}
    (h : B.lookup e.1 = B'.lookup e.1) : upd f B e = upd f B' e := by
  unfold upd; rw [h]

omit [LawfulBEq κ] in
/-- `upd f B` leaves an entry unchanged when its key is absent from `B`. -/
theorem upd_of_none (f : β → β → β) {B : List (κ × β)} {e : κ × β} (h : B.lookup e.1 = none) :
    upd f B e = e := by
  unfold upd; rw [h]

omit [LawfulBEq κ] in
/-- `upd f B` combines the value `x` of `B` at the key of an entry into the entry's value. -/
theorem upd_of_some (f : β → β → β) {B : List (κ × β)} {e : κ × β} {x : β}
    (h : B.lookup e.1 = some x) : upd f B e = (e.1, f e.2 x) := by
  unfold upd; rw [h]

omit [BEq κ] [LawfulBEq κ] in
/-- Mapping a key-preserving function over a list with distinct keys keeps the keys distinct. -/
theorem distinct_map_keys {l : List (κ × β)} {g : κ × β → κ × β} (hg : ∀ e, (g e).1 = e.1)
    (hl : Distinct l) : Distinct (l.map g) := by
  rw [Distinct, List.pairwise_map]
  exact hl.imp fun h => by rw [hg, hg]; exact h

/-- `pushL` preserves distinctness of keys. -/
theorem distinct_pushL (f : β → β → β) {l : List (κ × β)} (hl : Distinct l) (k : κ) (b : β) :
    Distinct (pushL f l k b) := by
  unfold pushL
  split
  · exact distinct_map_keys (bump_fst f k b) hl
  · rename_i h
    rw [Distinct, List.pairwise_append]
    refine ⟨hl, by simp, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact (lookup_none_iff.mp h) a ha

/-- Looking up a key other than `k` in `[(k, b)]` gives `none`. -/
theorem lookup_singleton_ne {k k' : κ} (h : k' ≠ k) (b : β) : [(k, b)].lookup k' = none := by
  rw [lookup_cons_ne h]; rfl

/-- Pushing the entries of `B` in order is `mergeL`. -/
theorem foldl_pushL (f : β → β → β) :
    ∀ (A B : List (κ × β)), Distinct B →
      B.foldl (fun l e => pushL f l e.1 e.2) A = mergeL f A B
  | A, [], _ => by
    show A = A.map (upd f []) ++ [].filter _
    rw [List.filter_nil, List.append_nil]
    conv => lhs; rw [← List.map_id A]
    exact List.map_congr_left fun e _ => (upd_of_none f rfl).symm
  | A, (k, b) :: B, hB => by
    rw [Distinct, List.pairwise_cons] at hB
    have hx : B.lookup k = none := lookup_none_iff.mpr fun e he h => hB.1 e he h.symm
    rw [List.foldl_cons, foldl_pushL f _ B hB.2]
    unfold pushL mergeL
    split
    · rename_i a ha
      rw [List.map_map, List.filter_cons]
      have hxA : (A.lookup k).isNone = false := by rw [ha]; rfl
      simp only [hxA, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · apply List.map_congr_left
        intro e _
        rw [Function.comp_apply]
        by_cases he : e.1 = k
        · rw [bump_of_eq f b he, upd_of_none f (by rw [he]; exact hx),
            upd_of_some f (x := b) (by rw [he]; exact lookup_cons_self' k b B)]
        · rw [bump_of_ne f b he]
          exact upd_congr f (lookup_cons_ne he b B).symm
      · apply List.filter_congr
        intro y _
        exact lookup_map_keys (bump_fst f k b) y.1
    · rename_i hA
      rw [List.map_append, List.append_assoc, List.filter_cons]
      have hxA : (A.lookup k).isNone = true := by rw [hA]; rfl
      simp only [hxA, ↓reduceIte]
      rw [List.map_singleton, upd_of_none f hx]
      congr 1
      · apply List.map_congr_left
        intro e he
        exact upd_congr f (lookup_cons_ne ((lookup_none_iff.mp hA) e he) b B).symm
      · rw [List.singleton_append]
        congr 1
        apply List.filter_congr
        intro y hy
        have hne : y.1 ≠ k := fun h => hB.1 y hy h.symm
        rw [List.lookup_append, lookup_singleton_ne hne, Option.or_none]

/-- For a key `k` absent from `A`, removing from `B` the entries whose keys occur in `A` does not
change the lookup of `k` in `B`. -/
theorem lookup_filter_isNone {A B : List (κ × β)} {k : κ} (hk : A.lookup k = none) :
    (B.filter fun x => (A.lookup x.1).isNone).lookup k = B.lookup k := by
  induction B with
  | nil => rfl
  | cons y B ih =>
    obtain ⟨k', b⟩ := y
    rw [List.filter_cons]
    by_cases hy : k' = k
    · subst hy
      have : (A.lookup k').isNone = true := by rw [hk]; rfl
      simp only [this, ↓reduceIte]
      rw [lookup_cons_self', lookup_cons_self']
    · split
      · rw [lookup_cons_ne (Ne.symm hy), lookup_cons_ne (Ne.symm hy), ih]
      · rw [lookup_cons_ne (Ne.symm hy), ih]

/-- Consing the entries of `A`, last first, onto `B` is `mergeL`. -/
theorem foldr_consL (f : β → β → β) :
    ∀ (A B : List (κ × β)), Distinct A →
      A.foldr (fun e l => consL f l e.1 e.2) B = mergeL f A B
  | [], B, _ => (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | (k, a) :: A, B, hA => by
    rw [Distinct, List.pairwise_cons] at hA
    have ha : A.lookup k = none := lookup_none_iff.mpr fun e he h => hA.1 e he h.symm
    rw [List.foldr_cons, foldr_consL f A B hA.2]
    have hlk : (mergeL f A B).lookup k = B.lookup k := by
      unfold mergeL
      rw [List.lookup_append]
      have : (A.map (upd f B)).lookup k = none := by
        rw [← Option.isNone_iff_eq_none, lookup_map_keys (upd_fst f B), ha]; rfl
      rw [this, Option.none_or, lookup_filter_isNone ha]
    have hkeep : ∀ e ∈ A, e.1 ≠ k := fun e he => (lookup_none_iff.mp ha) e he
    unfold consL
    simp only
    rw [hlk]
    unfold mergeL
    split
    · rename_i x hx
      rw [List.map_cons, upd_of_some f hx, List.cons_append, List.filter_append]
      congr 1
      congr 1
      · rw [List.filter_eq_self]
        intro y hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        rw [bne_iff_ne, upd_fst]; exact hkeep e he
      · rw [List.filter_filter]
        apply List.filter_congr
        intro y _
        by_cases hy : y.1 = k
        · rw [bne_eq_false_iff_eq.mpr hy, Bool.false_and, hy, lookup_cons_self']; rfl
        · rw [lookup_cons_ne hy, bne_iff_ne.mpr hy, Bool.true_and]
    · rename_i hx
      rw [List.map_cons, upd_of_none f hx, List.cons_append]
      congr 1
      congr 1
      apply List.filter_congr
      intro y hy
      have hne : y.1 ≠ k := fun h => by
        rw [lookup_none_iff] at hx; exact hx y hy h
      rw [lookup_cons_ne hne]

/-- In a list with distinct keys, an entry `(k, a)` found by `lookup` splits the list into a prefix
and a suffix, neither of which has key `k`. -/
theorem split_of_lookup {l : List (κ × β)} (hl : Distinct l) {k : κ} {a : β}
    (h : l.lookup k = some a) :
    ∃ l₁ l₂, l = l₁ ++ (k, a) :: l₂ ∧ (∀ e ∈ l₁, e.1 ≠ k) ∧ (∀ e ∈ l₂, e.1 ≠ k) := by
  obtain ⟨l₁, l₂, rfl, h₁⟩ := List.lookup_eq_some_iff.mp h
  refine ⟨l₁, l₂, rfl, fun e he => ?_, fun e he => ?_⟩
  · have := h₁ e he; simp only [bne_iff_ne, ne_eq] at this; exact fun h => this h.symm
  · rw [Distinct, List.pairwise_append, List.pairwise_cons] at hl
    exact fun h' => hl.2.1.1 e he h'.symm

omit [BEq κ] [LawfulBEq κ] in
/-- A map fixing every entry whose key is not `k` fixes a list with no entry of key `k`. -/
theorem map_upd_of_ne (u : κ × β → κ × β) {k : κ} {l : List (κ × β)}
    (hu : ∀ e, e.1 ≠ k → u e = e) (h : ∀ e ∈ l, e.1 ≠ k) : l.map u = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun e he => hu e (h e he)

/-- Removing the entries with key `k` from a list with no such entry leaves it unchanged. -/
theorem filter_ne_of_ne {k : κ} {l : List (κ × β)} (h : ∀ e ∈ l, e.1 ≠ k) :
    l.filter (fun e => e.1 != k) = l :=
  List.filter_eq_self.mpr fun e he => bne_iff_ne.mpr (h e he)

/-- When `z a` implies `z (f a b)`, some value of `pushL f l k b` satisfies `z` exactly when some
value of `l` does or the value `pushVal f l k b` does. -/
theorem anyVal_pushL (f : β → β → β) (z : β → Bool) (habs : ∀ a b, z a = true → z (f a b) = true)
    {l : List (κ × β)} (hl : Distinct l) (k : κ) (b : β) :
    anyVal z (pushL f l k b) = (anyVal z l || z (pushVal f l k b)) := by
  unfold pushL pushVal anyVal
  split
  · rename_i a ha
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := split_of_lookup hl ha
    have hu : ∀ e : κ × β, e.1 ≠ k → bump f k b e = e := fun e he => bump_of_ne f b he
    rw [List.map_append, List.map_cons, map_upd_of_ne _ hu h₁, map_upd_of_ne _ hu h₂,
      bump_of_eq (k := k) (e := (k, a)) f b rfl]
    simp only [List.any_append, List.any_cons]
    have := habs a b
    revert this
    cases z a <;> cases z (f a b) <;> simp_all
  · simp [List.any_append]

/-- When `z a` implies `z (f b a)`, some value of `consL f l k b` satisfies `z` exactly when some
value of `l` does or the value `consVal f l k b` does. -/
theorem anyVal_consL (f : β → β → β) (z : β → Bool) (habs : ∀ a b, z a = true → z (f b a) = true)
    {l : List (κ × β)} (hl : Distinct l) (k : κ) (b : β) :
    anyVal z (consL f l k b) = (anyVal z l || z (consVal f l k b)) := by
  unfold consL consVal anyVal
  split
  · rename_i a ha
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := split_of_lookup hl ha
    rw [List.filter_append, List.filter_cons, filter_ne_of_ne h₁, filter_ne_of_ne h₂]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.any_cons, List.any_append]
    have := habs a b
    revert this
    cases z a <;> cases z (f b a) <;> simp_all
  · simp only [List.any_cons]
    cases z b <;> simp

/-- A property of every entry, preserved by combining values, holds after `mergeL`. -/
theorem forall_mergeL (f : β → β → β) (P : κ × β → Prop)
    (hf : ∀ k a b, P (k, a) → P (k, b) → P (k, f a b)) {A B : List (κ × β)} (hB : Distinct B)
    (hA' : ∀ e ∈ A, P e) (hB' : ∀ e ∈ B, P e) : ∀ e ∈ mergeL f A B, P e := by
  intro e he
  unfold mergeL at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    unfold upd
    split
    · rename_i c hc
      exact hf _ _ _ (hA' x hx) (hB' _ ((lookup_some_iff hB).mp hc))
    · exact hA' x hx
  · exact hB' e (List.mem_filter.mp he).1

/-- A property of every entry, preserved by combining values and held by `(k, b)`, holds after
`pushL`. -/
theorem forall_pushL (f : β → β → β) (P : κ × β → Prop)
    (hf : ∀ k a b, P (k, a) → P (k, b) → P (k, f a b)) {l : List (κ × β)}
    (hl : ∀ e ∈ l, P e) (k : κ) (b : β) (hb : P (k, b)) : ∀ e ∈ pushL f l k b, P e := by
  intro e he
  unfold pushL at he
  split at he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    unfold bump
    split
    · rename_i h
      have h : x.1 = k := beq_iff_eq.mp h
      obtain ⟨k', c⟩ := x
      simp only at h
      subst h
      exact hf _ _ _ (hl _ hx) hb
    · exact hl x hx
  · rcases List.mem_append.mp he with he | he
    · exact hl e he
    · simp only [List.mem_singleton] at he; subst he; exact hb


section Map

variable {κ' : Type} [BEq κ'] [LawfulBEq κ'] {g : κ → κ'}

/-- An entry with its key mapped by `g`. -/
def mapKey (g : κ → κ') (e : κ × β) : κ' × β := (g e.1, e.2)

/-- For injective `g`, `g a == g k` agrees with `a == k`. -/
theorem beq_map (hg : ∀ a b, g a = g b → a = b) (a k : κ) : (g a == g k) = (a == k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨hg a k, congrArg g⟩

/-- For injective `g`, looking up `g k` after mapping the keys by `g` is looking up `k`. -/
theorem lookup_map (hg : ∀ a b, g a = g b → a = b) (l : List (κ × β)) (k : κ) :
    (l.map (mapKey g)).lookup (g k) = l.lookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k', b⟩ := e
    simp only [List.map_cons, mapKey, List.lookup_cons, beq_map hg k k', ih]

/-- For injective `g`, `pushL` commutes with mapping the keys by `g`. -/
theorem pushL_map (hg : ∀ a b, g a = g b → a = b) (f : β → β → β) (l : List (κ × β)) (k : κ)
    (b : β) : pushL f (l.map (mapKey g)) (g k) b = (pushL f l k b).map (mapKey g) := by
  unfold pushL
  rw [lookup_map hg]
  cases l.lookup k with
  | some _ =>
    simp only [List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp, mapKey, bump, beq_map hg]
    split <;> rfl
  | none => simp [mapKey]

/-- For injective `g`, `mergeL` commutes with mapping the keys by `g`. -/
theorem mergeL_map (hg : ∀ a b, g a = g b → a = b) (f : β → β → β) (A B : List (κ × β)) :
    mergeL f (A.map (mapKey g)) (B.map (mapKey g)) = (mergeL f A B).map (mapKey g) := by
  unfold mergeL
  simp only [List.map_append, List.map_map, List.filter_map]
  congr 1
  · apply List.map_congr_left
    intro e _
    simp only [Function.comp, mapKey, upd]
    rw [lookup_map hg]
    cases B.lookup e.1 <;> rfl
  · congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp, mapKey]
    rw [lookup_map hg]

omit [BEq κ] [LawfulBEq κ] [BEq κ'] [LawfulBEq κ'] in
/-- A list whose keys are distinct after mapping by `g` has distinct keys. -/
theorem distinct_of_map {l : List (κ × β)} (h : Distinct (l.map (mapKey g))) : Distinct l := by
  rw [Distinct, List.pairwise_map] at h
  exact h.imp fun hne heq => hne (by simp only [mapKey]; rw [heq])

end Map

end KeySeq

/-- A sequence of entries with distinct keys: the entries by position in `ord`, every
position in `[lo, hi)`, and the position of each key in `idx`. -/
structure KeyTree (κ β : Type) [BEq κ] [Hashable κ] where
  /-- The entries, by position. -/
  ord : Std.TreeMap Int (κ × β) compare
  /-- The position of each key. -/
  idx : Std.HashMap κ Int
  /-- The least position allowed for an entry. -/
  lo : Int
  /-- One more than the greatest position allowed for an entry. -/
  hi : Int

namespace KeyTree

open KeySeq

variable {κ β : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]

/-- No entries. -/
def empty : KeyTree κ β := ⟨∅, ∅, 0, 0⟩

/-- The entries in order. -/
def toList (s : KeyTree κ β) : List (κ × β) := s.ord.toList.map (·.2)

/-- The number of entries. -/
def size (s : KeyTree κ β) : Nat := s.ord.size

/-- `pushL` on the structure, also returning the value left at `k`. -/
def push (f : β → β → β) (s : KeyTree κ β) (k : κ) (b : β) : KeyTree κ β × β :=
  match s.idx[k]? with
  | some i =>
    match s.ord[i]? with
    | some (k', a) => ({ s with ord := s.ord.insert i (k', f a b) }, f a b)
    | none => (s, b)
  | none =>
    ({ ord := s.ord.insert s.hi (k, b), idx := s.idx.insert k s.hi, lo := s.lo, hi := s.hi + 1 }, b)

/-- `consL` on the structure, also returning the value left at `k`. -/
def cons (f : β → β → β) (s : KeyTree κ β) (k : κ) (b : β) : KeyTree κ β × β :=
  match s.idx[k]? with
  | some i =>
    match s.ord[i]? with
    | some (_, a) =>
      ({ ord := (s.ord.erase i).insert (s.lo - 1) (k, f b a), idx := s.idx.insert k (s.lo - 1),
         lo := s.lo - 1, hi := s.hi }, f b a)
    | none => (s, b)
  | none =>
    ({ ord := s.ord.insert (s.lo - 1) (k, b), idx := s.idx.insert k (s.lo - 1),
       lo := s.lo - 1, hi := s.hi }, b)

/-- One step of `merge` that pushes `e`. -/
def pushStep (f : β → β → β) (z : β → Bool) (r : KeyTree κ β × Bool) (e : κ × β) :
    KeyTree κ β × Bool :=
  let p := push f r.1 e.1 e.2
  (p.1, r.2 || z p.2)

/-- One step of `merge` that conses `e`. -/
def consStep (f : β → β → β) (z : β → Bool) (e : κ × β) (r : KeyTree κ β × Bool) :
    KeyTree κ β × Bool :=
  let p := cons f r.1 e.1 e.2
  (p.1, r.2 || z p.2)

/-- `mergeL` of `a` followed by `b`, adding the entries of the smaller to the larger, and
whether some value satisfies `z`, given that for `a` (`da`) and for `b` (`db`). -/
def merge (f : β → β → β) (z : β → Bool) (a b : KeyTree κ β) (da db : Bool) : KeyTree κ β × Bool :=
  if b.size ≤ a.size then b.ord.foldl (fun r _ e => pushStep f z r e) (a, da)
  else a.ord.foldr (fun _ e r => consStep f z e r) (b, db)

/-- The invariant of the structure. -/
structure WF (s : KeyTree κ β) : Prop where
  /-- `idx` maps `k` to `i` exactly when the entry at position `i` has key `k`. -/
  idx : ∀ (k : κ) (i : Int), s.idx[k]? = some i ↔ ∃ b : β, s.ord[i]? = some (k, b)
  /-- Every position holding an entry lies in `[lo, hi)`. -/
  bound : ∀ (i : Int) (e : κ × β), s.ord[i]? = some e → s.lo ≤ i ∧ i < s.hi
  /-- `lo ≤ hi`. -/
  le : s.lo ≤ s.hi

omit [BEq κ] [LawfulBEq κ] [Hashable κ] in
/-- Looking up `j` in a tree map after inserting `v` at `i` gives `v` if `i = j`, and the old value
otherwise. -/
theorem get_insert {γ : Type} (t : Std.TreeMap Int γ compare) (i j : Int) (v : γ) :
    (t.insert i v)[j]? = if i = j then some v else t[j]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : i = j
  · rw [ite_eq_left (Int.compare_eq_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (Int.compare_eq_eq.mp e)), ite_eq_right h]

omit [BEq κ] [LawfulBEq κ] [Hashable κ] in
/-- Looking up `j` in a tree map after erasing `i` gives `none` if `i = j`, and the old value
otherwise. -/
theorem get_erase {γ : Type} (t : Std.TreeMap Int γ compare) (i j : Int) :
    (t.erase i)[j]? = if i = j then none else t[j]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : i = j
  · rw [ite_eq_left (Int.compare_eq_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (Int.compare_eq_eq.mp e)), ite_eq_right h]

open Classical in
/-- Looking up `k₂` in a hash map after inserting `i` at `k` gives `i` if `k = k₂`, and the old
value otherwise. -/
theorem idx_insert (m : Std.HashMap κ Int) (k k₂ : κ) (i : Int) :
    (m.insert k i)[k₂]? = if k = k₂ then some i else m[k₂]? := by
  rw [Std.HashMap.getElem?_insert]
  by_cases h : k = k₂
  · rw [ite_eq_left (beq_iff_eq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (by rw [beq_eq_false_iff_ne.mpr h]; exact Bool.false_ne_true), ite_eq_right h]

omit [BEq κ] [LawfulBEq κ] [Hashable κ] in
/-- The entry list of a tree map on integers is strictly increasing in its keys. -/
theorem sorted_toList {γ : Type} (t : Std.TreeMap Int γ compare) :
    t.toList.Pairwise fun a b => a.1 < b.1 :=
  Std.TreeMap.ordered_keys_toList.imp fun h => Int.compare_eq_lt.mp h

omit [BEq κ] [LawfulBEq κ] [Hashable κ] in
/-- A tree's entry list is the strictly increasing list with the same entries. -/
theorem toList_ext {γ : Type} (t : Std.TreeMap Int γ compare) {l : List (Int × γ)}
    (hl : l.Pairwise fun a b => a.1 < b.1) (h : ∀ i v, t[i]? = some v ↔ (i, v) ∈ l) :
    t.toList = l :=
  ListPoly.eq_of_pairwise (r := fun a b : Int × γ => a.1 < b.1)
    (fun _ _ h h' => Int.lt_asymm h h') (sorted_toList t) hl
    fun ⟨i, v⟩ => by rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]; exact h i v

omit [LawfulBEq κ] in
/-- `e` is an entry of `s.toList` exactly when `s.ord` holds it at some position. -/
theorem mem_toList {s : KeyTree κ β} {e : κ × β} : e ∈ s.toList ↔ ∃ i : Int, s.ord[i]? = some e := by
  simp only [toList, List.mem_map]
  constructor
  · rintro ⟨⟨i, e⟩, h, rfl⟩
    exact ⟨i, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨(i, e), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

omit [LawfulBEq κ] in
/-- In a well-formed tree, if the entry at position `i` has key `k` and `idx` maps `k'` to `i`, then
`k = k'`. -/
theorem key_eq {s : KeyTree κ β} (hs : WF s) {i : Int} {k k' : κ} {b : β}
    (h : s.ord[i]? = some (k, b)) (h' : s.idx[k']? = some i) : k = k' := by
  obtain ⟨c, hc⟩ := (hs.idx k' i).mp h'
  rw [h] at hc
  exact (Prod.mk.inj (Option.some.inj hc)).1

omit [LawfulBEq κ] in
/-- The entries of a well-formed tree have distinct keys. -/
theorem distinct_toList {s : KeyTree κ β} (hs : WF s) : Distinct s.toList := by
  rw [toList, Distinct, List.pairwise_map]
  refine (sorted_toList s.ord).imp_of_mem fun {x y} hx hy hlt heq => ?_
  obtain ⟨i, k, b⟩ := x
  obtain ⟨j, k', b'⟩ := y
  simp only at hlt heq
  subst heq
  have hi := (hs.idx k i).mpr ⟨b, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx⟩
  have hj := (hs.idx k j).mpr ⟨b', Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hy⟩
  rw [hi] at hj
  exact absurd (Option.some.inj hj) (Int.ne_of_lt hlt)

/-- In a well-formed tree, a key absent from `idx` is absent from the entries. -/
theorem lookup_of_none {s : KeyTree κ β} (hs : WF s) {k : κ} (h : s.idx[k]? = none) :
    s.toList.lookup k = none := by
  rw [lookup_none_iff]
  rintro ⟨k', b⟩ he rfl
  obtain ⟨i, hi⟩ := mem_toList.mp he
  rw [(hs.idx k' i).mpr ⟨b, hi⟩] at h
  exact nomatch h

/-- In a well-formed tree, if `idx` maps `k` to `i` and the entry at `i` has value `a`, then looking
up `k` in the entries gives `a`. -/
theorem lookup_of_some {s : KeyTree κ β} (hs : WF s) {k k' : κ} {i : Int} {a : β}
    (hi : s.idx[k]? = some i) (ho : s.ord[i]? = some (k', a)) : s.toList.lookup k = some a := by
  have := key_eq hs ho hi
  subst this
  exact (lookup_some_iff (distinct_toList hs)).mpr (mem_toList.mpr ⟨i, ho⟩)

omit [LawfulBEq κ] in
/-- The empty tree is well formed. -/
theorem wf_empty : WF (empty : KeyTree κ β) where
  idx k i := by
    simp only [empty, Std.HashMap.getElem?_empty, Std.TreeMap.getElem?_emptyc]
    constructor
    · intro h; exact nomatch h
    · rintro ⟨_, h⟩; exact nomatch h
  bound i e h := by simp only [empty, Std.TreeMap.getElem?_emptyc] at h; exact nomatch h
  le := Int.le_refl 0

omit [LawfulBEq κ] in
/-- The empty tree has no entries. -/
theorem toList_empty : (empty : KeyTree κ β).toList = [] := by
  rw [toList, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  intro ⟨i, v⟩ he
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at he
  exact nomatch (show (∅ : Std.TreeMap Int (κ × β) compare)[i]? = some v from he)

open Classical in
/-- On a well-formed tree, `push` gives a well-formed tree whose entries are `pushL` of the old
entries, and returns the value `pushVal` leaves at `k`. -/
theorem push_spec (f : β → β → β) {s : KeyTree κ β} (hs : WF s) (k : κ) (b : β) :
    WF (push f s k b).1 ∧ (push f s k b).1.toList = pushL f s.toList k b ∧
      (push f s k b).2 = pushVal f s.toList k b := by
  unfold push
  split
  · rename_i i hi
    split
    · rename_i k' a ho
      have hk := key_eq hs ho hi
      subst k'
      have hl := lookup_of_some hs hi ho
      refine ⟨⟨fun k₂ j => ?_, fun j e he => ?_, hs.le⟩, ?_, ?_⟩
      · simp only [get_insert]
        by_cases hj : i = j
        · subst hj
          simp only [ite_true]
          rw [hs.idx k₂ i, ho]
          constructor
          · rintro ⟨c, hc⟩
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hc)
            exact ⟨_, rfl⟩
          · rintro ⟨c, hc⟩
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hc)
            exact ⟨_, rfl⟩
        · simp only [hj, ite_false]
          exact hs.idx k₂ j
      · simp only [get_insert] at he
        by_cases hj : i = j
        · subst hj; exact hs.bound i _ ho
        · rw [ite_eq_right hj] at he; exact hs.bound j e he
      · have hord : (s.ord.insert i (k, f a b)).toList =
            s.ord.toList.map fun p => if p.1 = i then (i, (k, f a b)) else p := by
          apply toList_ext
          · have hg : ∀ p : Int × (κ × β), (if p.1 = i then (i, (k, f a b)) else p).1 = p.1 :=
              fun p => by by_cases h : p.1 = i <;> simp [h]
            rw [List.pairwise_map]
            exact (sorted_toList s.ord).imp fun h => by rw [hg, hg]; exact h
          · intro j v
            rw [get_insert, List.mem_map]
            constructor
            · intro h
              by_cases hj : i = j
              · subst hj
                rw [ite_eq_left rfl] at h
                exact ⟨(i, (k, a)), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ho,
                  by rw [ite_eq_left rfl, Option.some.inj h]⟩
              · rw [ite_eq_right hj] at h
                refine ⟨(j, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, ?_⟩
                rw [ite_eq_right (Ne.symm hj)]
            · rintro ⟨⟨j', w⟩, hm, he⟩
              have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
              by_cases hj : j' = i
              · rw [ite_eq_left hj] at he
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
                rw [ite_eq_left rfl]
              · rw [ite_eq_right hj] at he
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
                rw [ite_eq_right (Ne.symm hj)]
                exact hm
        simp only [toList] at hl ⊢
        simp only [hord, List.map_map, pushL, hl]
        apply List.map_congr_left
        rintro ⟨j, k₂, c⟩ hm
        have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        simp only [Function.comp_apply]
        by_cases hj : j = i
        · subst hj
          rw [ho] at hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
          rw [ite_eq_left rfl, bump_of_eq (k := k) (e := (k, a)) f b rfl]
        · rw [ite_eq_right hj, bump_of_ne f b]
          intro hk
          change k₂ = k at hk
          have := (hs.idx k₂ j).mpr ⟨c, hm⟩
          rw [hk, hi] at this
          exact hj (Option.some.inj this).symm
      · simp only [pushVal, hl]
    · rename_i ho
      obtain ⟨c, hc⟩ := (hs.idx k i).mp hi
      rw [ho] at hc
      exact nomatch hc
  · rename_i hi
    have hl := lookup_of_none hs hi
    refine ⟨⟨fun k₂ j => ?_, fun j e he => ?_, Int.le_trans hs.le (Int.le_add_one (Int.le_refl _))⟩,
      ?_, ?_⟩
    · simp only [get_insert, idx_insert]
      by_cases hk : k = k₂
      · subst hk
        simp only [ite_true]
        by_cases hj : s.hi = j
        · subst hj; simp
        · simp only [hj, ite_false]
          constructor
          · intro h; exact absurd (Option.some.inj h) hj
          · rintro ⟨c, hc⟩
            rw [(hs.idx k j).mpr ⟨c, hc⟩] at hi
            exact nomatch hi
      · simp only [hk, ite_false]
        by_cases hj : s.hi = j
        · subst hj
          simp only [ite_true]
          constructor
          · intro h
            obtain ⟨c, hc⟩ := (hs.idx k₂ s.hi).mp h
            exact absurd (hs.bound _ _ hc).2 (Int.lt_irrefl _)
          · rintro ⟨c, hc⟩
            exact absurd (Prod.mk.inj (Option.some.inj hc)).1 hk
        · simp only [hj, ite_false]
          exact hs.idx k₂ j
    · simp only [get_insert] at he
      by_cases hj : s.hi = j
      · subst hj; exact ⟨hs.le, Int.lt_add_one_iff.mpr (Int.le_refl _)⟩
      · rw [ite_eq_right hj] at he
        obtain ⟨h₁, h₂⟩ := hs.bound j e he
        exact ⟨h₁, Int.lt_trans h₂ (Int.lt_add_one_iff.mpr (Int.le_refl _))⟩
    · have hord : (s.ord.insert s.hi (k, b)).toList = s.ord.toList ++ [(s.hi, (k, b))] := by
        apply toList_ext
        · rw [List.pairwise_append]
          refine ⟨sorted_toList s.ord, by simp, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          exact (hs.bound x.1 x.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)).2
        · intro j v
          rw [get_insert, List.mem_append, List.mem_singleton,
            Std.TreeMap.mem_toList_iff_getElem?_eq_some]
          by_cases hj : s.hi = j
          · subst hj
            rw [ite_eq_left rfl]
            constructor
            · intro h; exact .inr (by rw [Option.some.inj h])
            · rintro (h | h)
              · exact absurd (hs.bound _ _ h).2 (Int.lt_irrefl _)
              · obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
          · rw [ite_eq_right hj]
            constructor
            · exact .inl
            · rintro (h | h)
              · exact h
              · exact absurd (Prod.mk.inj h).1.symm hj
      simp only [toList] at hl ⊢
      simp only [hord, List.map_append, List.map_singleton, pushL, hl]
    · simp only [pushVal, hl]

open Classical in
/-- On a well-formed tree, `cons` gives a well-formed tree whose entries are `consL` of the old
entries, and returns the value `consVal` leaves at `k`. -/
theorem cons_spec (f : β → β → β) {s : KeyTree κ β} (hs : WF s) (k : κ) (b : β) :
    WF (cons f s k b).1 ∧ (cons f s k b).1.toList = consL f s.toList k b ∧
      (cons f s k b).2 = consVal f s.toList k b := by
  have hlo : s.lo - 1 < s.lo := Int.sub_one_lt_iff.mpr (Int.le_refl _)
  have hbelow : ∀ j e, s.ord[j]? = some e → s.lo - 1 ≠ j := fun j e h hj => by
    have := (hs.bound j e h).1; omega
  unfold cons
  split
  · rename_i i hi
    split
    · rename_i k' a ho
      have hk := key_eq hs ho hi
      subst hk
      have hl := lookup_of_some hs hi ho
      refine ⟨⟨fun k₂ j => ?_, fun j e he => ?_, by show s.lo - 1 ≤ s.hi; have := hs.le; omega⟩, ?_, ?_⟩
      · simp only [get_insert, get_erase, idx_insert]
        by_cases hk : k' = k₂
        · subst hk
          simp only [ite_true]
          by_cases hj : s.lo - 1 = j
          · subst hj; simp
          · simp only [hj, ite_false]
            constructor
            · intro h; exact absurd (Option.some.inj h) hj
            · rintro ⟨c, hc⟩
              by_cases hij : i = j
              · rw [ite_eq_left hij] at hc; exact nomatch hc
              · rw [ite_eq_right hij] at hc
                rw [(hs.idx k' j).mpr ⟨c, hc⟩] at hi
                exact (hij (Option.some.inj hi).symm).elim
        · simp only [hk, ite_false]
          by_cases hj : s.lo - 1 = j
          · subst hj
            simp only [ite_true]
            constructor
            · intro h
              obtain ⟨c, hc⟩ := (hs.idx k₂ _).mp h
              exact absurd rfl (hbelow _ _ hc)
            · rintro ⟨c, hc⟩
              exact absurd (Prod.mk.inj (Option.some.inj hc)).1 hk
          · simp only [hj, ite_false]
            by_cases hij : i = j
            · subst hij
              simp only [ite_true]
              constructor
              · intro h
                exact absurd (key_eq hs ho h) hk
              · rintro ⟨c, hc⟩; exact nomatch hc
            · simp only [hij, ite_false]
              exact hs.idx k₂ j
      · simp only [get_insert, get_erase] at he
        by_cases hj : s.lo - 1 = j
        · subst hj; show s.lo - 1 ≤ s.lo - 1 ∧ s.lo - 1 < s.hi; have := hs.le; omega
        · rw [ite_eq_right hj] at he
          by_cases hij : i = j
          · rw [ite_eq_left hij] at he; exact nomatch he
          · rw [ite_eq_right hij] at he
            have := hs.bound j e he; show s.lo - 1 ≤ j ∧ j < s.hi; omega
      · have hord : ((s.ord.erase i).insert (s.lo - 1) (k', f b a)).toList =
            (s.lo - 1, (k', f b a)) :: s.ord.toList.filter fun p => p.1 != i := by
          apply toList_ext
          · rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, (sorted_toList s.ord).filter _⟩
            have := (hs.bound x.1 x.2
              (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp hx).1)).1
            exact Int.lt_of_lt_of_le hlo this
          · intro j v
            rw [get_insert, get_erase, List.mem_cons, List.mem_filter,
              Std.TreeMap.mem_toList_iff_getElem?_eq_some]
            by_cases hj : s.lo - 1 = j
            · subst hj
              rw [ite_eq_left rfl]
              constructor
              · intro h; exact .inl (by rw [Option.some.inj h])
              · rintro (h | ⟨h, -⟩)
                · obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
                · exact absurd rfl (hbelow _ _ h)
            · rw [ite_eq_right hj]
              by_cases hij : i = j
              · subst hij
                rw [ite_eq_left rfl]
                constructor
                · intro h; exact nomatch h
                · rintro (h | ⟨-, h⟩)
                  · exact absurd (Prod.mk.inj h).1.symm hj
                  · simp at h
              · rw [ite_eq_right hij]
                constructor
                · intro h; exact .inr ⟨h, bne_iff_ne.mpr (Ne.symm hij)⟩
                · rintro (h | ⟨h, -⟩)
                  · exact absurd (Prod.mk.inj h).1.symm hj
                  · exact h
        simp only [toList] at hl ⊢
        simp only [hord, List.map_cons, consL, hl]
        congr 1
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        rintro ⟨j, k₂, c⟩ hm
        have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        simp only [Function.comp_apply]
        by_cases hj : j = i
        · subst hj
          rw [ho] at hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
          simp
        · rw [bne_iff_ne.mpr hj]
          symm
          rw [bne_iff_ne]
          intro hk
          have := (hs.idx k₂ j).mpr ⟨c, hm⟩
          rw [hk, hi] at this
          exact hj (Option.some.inj this).symm
      · simp only [consVal, hl]
    · rename_i ho
      obtain ⟨c, hc⟩ := (hs.idx k i).mp hi
      rw [ho] at hc
      exact nomatch hc
  · rename_i hi
    have hl := lookup_of_none hs hi
    refine ⟨⟨fun k₂ j => ?_, fun j e he => ?_, by show s.lo - 1 ≤ s.hi; have := hs.le; omega⟩, ?_, ?_⟩
    · simp only [get_insert, idx_insert]
      by_cases hk : k = k₂
      · subst hk
        simp only [ite_true]
        by_cases hj : s.lo - 1 = j
        · subst hj; simp
        · simp only [hj, ite_false]
          constructor
          · intro h; exact absurd (Option.some.inj h) hj
          · rintro ⟨c, hc⟩
            rw [(hs.idx k j).mpr ⟨c, hc⟩] at hi
            exact nomatch hi
      · simp only [hk, ite_false]
        by_cases hj : s.lo - 1 = j
        · subst hj
          simp only [ite_true]
          constructor
          · intro h
            obtain ⟨c, hc⟩ := (hs.idx k₂ _).mp h
            exact absurd rfl (hbelow _ _ hc)
          · rintro ⟨c, hc⟩
            exact absurd (Prod.mk.inj (Option.some.inj hc)).1 hk
        · simp only [hj, ite_false]
          exact hs.idx k₂ j
    · simp only [get_insert] at he
      by_cases hj : s.lo - 1 = j
      · subst hj; show s.lo - 1 ≤ s.lo - 1 ∧ s.lo - 1 < s.hi; have := hs.le; omega
      · rw [ite_eq_right hj] at he
        have := hs.bound j e he; show s.lo - 1 ≤ j ∧ j < s.hi; omega
    · have hord : (s.ord.insert (s.lo - 1) (k, b)).toList = (s.lo - 1, (k, b)) :: s.ord.toList := by
        apply toList_ext
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, sorted_toList s.ord⟩
          exact Int.lt_of_lt_of_le hlo
            (hs.bound x.1 x.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)).1
        · intro j v
          rw [get_insert, List.mem_cons, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
          by_cases hj : s.lo - 1 = j
          · subst hj
            rw [ite_eq_left rfl]
            constructor
            · intro h; exact .inl (by rw [Option.some.inj h])
            · rintro (h | h)
              · obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
              · exact absurd rfl (hbelow _ _ h)
          · rw [ite_eq_right hj]
            constructor
            · exact .inr
            · rintro (h | h)
              · exact absurd (Prod.mk.inj h).1.symm hj
              · exact h
      simp only [toList] at hl ⊢
      simp only [hord, List.map_cons, consL, hl]
    · simp only [consVal, hl]

/-- Folding `pushStep` over `L` from a well-formed tree whose flag records whether some value
satisfies `z` gives a well-formed tree whose entries are those of pushing the entries of `L` in
turn with `pushL`, and whose flag again records whether some value satisfies `z`. -/
theorem foldl_pushStep (f : β → β → β) (z : β → Bool)
    (habs : ∀ a b, z a = true → z (f a b) = true) :
    ∀ (L : List (κ × β)) (r : KeyTree κ β × Bool), WF r.1 → r.2 = anyVal z r.1.toList →
      WF (L.foldl (pushStep f z) r).1 ∧
        (L.foldl (pushStep f z) r).1.toList = L.foldl (fun l e => pushL f l e.1 e.2) r.1.toList ∧
        (L.foldl (pushStep f z) r).2 = anyVal z (L.foldl (pushStep f z) r).1.toList
  | [], _, h₁, h₂ => ⟨h₁, rfl, h₂⟩
  | e :: L, r, h₁, h₂ => by
    obtain ⟨w, ht, hv⟩ := push_spec f h₁ e.1 e.2
    have h₂' : (pushStep f z r e).2 = anyVal z (pushStep f z r e).1.toList := by
      simp only [pushStep]
      rw [ht, anyVal_pushL f z habs (distinct_toList h₁), h₂, hv]
    obtain ⟨w', ht', hv'⟩ := foldl_pushStep f z habs L (pushStep f z r e) w h₂'
    refine ⟨w', ?_, hv'⟩
    rw [List.foldl_cons, ht', List.foldl_cons]
    simp only [pushStep]
    rw [ht]

/-- Folding `consStep` over `L` from the right, from a well-formed tree whose flag records whether
some value satisfies `z`, gives a well-formed tree whose entries are those of consing the entries
of `L`, last first, with `consL`, and whose flag again records whether some value satisfies `z`. -/
theorem foldr_consStep (f : β → β → β) (z : β → Bool)
    (habs' : ∀ a b, z a = true → z (f b a) = true) :
    ∀ (L : List (κ × β)) (r : KeyTree κ β × Bool), WF r.1 → r.2 = anyVal z r.1.toList →
      WF (L.foldr (consStep f z) r).1 ∧
        (L.foldr (consStep f z) r).1.toList = L.foldr (fun e l => consL f l e.1 e.2) r.1.toList ∧
        (L.foldr (consStep f z) r).2 = anyVal z (L.foldr (consStep f z) r).1.toList
  | [], _, h₁, h₂ => ⟨h₁, rfl, h₂⟩
  | e :: L, r, h₁, h₂ => by
    obtain ⟨w, ht, hv⟩ := foldr_consStep f z habs' L r h₁ h₂
    obtain ⟨w', ht', hv'⟩ := cons_spec f w e.1 e.2
    simp only [List.foldr_cons, consStep]
    refine ⟨w', ?_, ?_⟩
    · rw [ht', ht]
    · rw [ht', anyVal_consL f z habs' (distinct_toList w), ← hv, hv']

/-- On well-formed trees whose flags record whether some value satisfies `z`, `merge` gives a
well-formed tree whose entries are `mergeL` of the two entry lists, together with whether some
value satisfies `z`. -/
theorem merge_spec (f : β → β → β) (z : β → Bool)
    (habs : ∀ a b, z a = true → z (f a b) = true) (habs' : ∀ a b, z a = true → z (f b a) = true)
    {a b : KeyTree κ β} (ha : WF a) (hb : WF b) {da db : Bool} (hda : da = anyVal z a.toList)
    (hdb : db = anyVal z b.toList) :
    WF (merge f z a b da db).1 ∧ (merge f z a b da db).1.toList = mergeL f a.toList b.toList ∧
      (merge f z a b da db).2 = anyVal z (merge f z a b da db).1.toList := by
  unfold merge
  split
  · rw [Std.TreeMap.foldl_eq_foldl_toList]
    have e : (b.ord.toList.foldl (fun acc p => pushStep f z acc p.2) (a, da)) =
        (b.ord.toList.map (·.2)).foldl (pushStep f z) (a, da) := by rw [List.foldl_map]
    rw [e]
    obtain ⟨w, ht, hv⟩ := foldl_pushStep f z habs (b.ord.toList.map (·.2)) (a, da) ha hda
    refine ⟨w, ?_, hv⟩
    rw [ht]
    exact foldl_pushL f a.toList b.toList (distinct_toList hb)
  · rw [Std.TreeMap.foldr_eq_foldr_toList]
    have e : (a.ord.toList.foldr (fun p acc => consStep f z p.2 acc) (b, db)) =
        (a.ord.toList.map (·.2)).foldr (consStep f z) (b, db) := by rw [List.foldr_map]
    rw [e]
    obtain ⟨w, ht, hv⟩ := foldr_consStep f z habs' (a.ord.toList.map (·.2)) (b, db) hb hdb
    refine ⟨w, ?_, hv⟩
    rw [ht]
    exact foldr_consL f a.toList b.toList (distinct_toList ha)

end KeyTree


/-- A sequence of entries with distinct keys: while short, a list of them in reverse
order; a `KeyTree` once it has more than `KeySeq.cap` entries. -/
inductive KeySeq (κ β : Type) [BEq κ] [Hashable κ] where
  | small (r : List (κ × β))
  | big (t : KeyTree κ β)

namespace KeySeq

variable {κ β : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]

/-- The length at which a list becomes a tree. -/
def cap : Nat := 8

/-- No entries. -/
def empty : KeySeq κ β := .small []

/-- The entries in order. -/
def toList : KeySeq κ β → List (κ × β)
  | .small r => r.reverse
  | .big t => t.toList

/-- The number of entries. -/
def size : KeySeq κ β → Nat
  | .small r => r.length
  | .big t => t.size

/-- Whether some entry has key `k`. -/
def contains (s : KeySeq κ β) (k : κ) : Bool :=
  match s with
  | .small r => (r.lookup k).isSome
  | .big t => t.idx.contains k

/-- The tree of a list of entries with distinct keys. -/
def grow (l : List (κ × β)) : KeyTree κ β :=
  l.foldl (fun t e => (t.push (fun a _ => a) e.1 e.2).1) KeyTree.empty

/-- `pushL` on the structure, also returning the value left at `k`. -/
def push (f : β → β → β) (s : KeySeq κ β) (k : κ) (b : β) : KeySeq κ β × β :=
  match s with
  | .small r =>
    if r.length < cap then
      match r.lookup k with
      | some a => (.small (r.map (bump f k b)), f a b)
      | none => (.small ((k, b) :: r), b)
    else let p := (grow r.reverse).push f k b; (.big p.1, p.2)
  | .big t => let p := t.push f k b; (.big p.1, p.2)

/-- The tree of a sequence. -/
def tree : KeySeq κ β → KeyTree κ β
  | .small r => grow r.reverse
  | .big t => t

/-- `mergeL` on the structure, also returning whether some value satisfies `z`, given
`da` and `db` for `a` and `b`. -/
def merge (f : β → β → β) (z : β → Bool) (a b : KeySeq κ β) (da db : Bool) : KeySeq κ β × Bool :=
  match a, b with
  | .small A, .small B =>
    if A.length + B.length ≤ cap then
      let l := mergeL f A.reverse B.reverse
      (.small l.reverse, anyVal z l)
    else let r := KeyTree.merge f z (grow A.reverse) (grow B.reverse) da db; (.big r.1, r.2)
  | a, b => let r := KeyTree.merge f z a.tree b.tree da db; (.big r.1, r.2)

/-- The invariant of the structure. -/
def WF : KeySeq κ β → Prop
  | .small r => Distinct r.reverse
  | .big t => t.WF

/-- Pushing the entries of `l` in turn, keeping existing values, onto a well-formed tree gives a
well-formed tree whose entries are those of the same pushes with `pushL` on its entries. -/
theorem grow_spec : ∀ (l : List (κ × β)) {t : KeyTree κ β}, t.WF →
    (l.foldl (fun t e => (t.push (fun a _ => a) e.1 e.2).1) t).WF ∧
      (l.foldl (fun t e => (t.push (fun a _ => a) e.1 e.2).1) t).toList =
        l.foldl (fun acc e => pushL (fun a _ => a) acc e.1 e.2) t.toList
  | [], _, ht => ⟨ht, rfl⟩
  | e :: l, t, ht => by
    obtain ⟨w, h, -⟩ := KeyTree.push_spec (fun a _ => a) ht e.1 e.2
    obtain ⟨w', h'⟩ := grow_spec l w
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, h', h, List.foldl_cons]

omit [LawfulBEq κ] [Hashable κ] in
/-- `mergeL` of the empty list and `B` is `B`. -/
theorem mergeL_nil (f : β → β → β) (B : List (κ × β)) : mergeL f [] B = B := by
  simp [mergeL]

omit [Hashable κ] in
/-- Pushing entries in turn with `pushL` preserves distinctness of keys. -/
theorem distinct_foldl (f : β → β → β) : ∀ (B A : List (κ × β)), Distinct A →
    Distinct (B.foldl (fun l e => pushL f l e.1 e.2) A)
  | [], _, h => h
  | e :: B, _, h => distinct_foldl f B _ (distinct_pushL f h e.1 e.2)

/-- For a list `l` with distinct keys, `grow l` is a well-formed tree with entries `l`. -/
theorem wf_grow {l : List (κ × β)} (hl : Distinct l) : (grow l).WF ∧ (grow l).toList = l := by
  obtain ⟨w, h⟩ := grow_spec l KeyTree.wf_empty
  refine ⟨w, ?_⟩
  rw [grow, h, KeyTree.toList_empty, foldl_pushL _ _ _ hl, mergeL_nil]

/-- The tree of a well-formed sequence is well formed and has the same entries. -/
theorem wf_tree {s : KeySeq κ β} (hs : s.WF) : s.tree.WF ∧ s.tree.toList = s.toList := by
  cases s with
  | small r => exact wf_grow hs
  | big t => exact ⟨hs, rfl⟩

omit [Hashable κ] in
/-- When `r.reverse` has distinct keys, looking up `k` in `r.reverse` is looking it up in `r`. -/
theorem lookup_rev {r : List (κ × β)} (hr : Distinct r.reverse) (k : κ) :
    r.reverse.lookup k = r.lookup k := by
  have hr' : Distinct r := by
    rw [Distinct, List.pairwise_reverse] at hr
    exact hr.imp fun h e => h e.symm
  cases h : r.lookup k with
  | none =>
    rw [lookup_none_iff] at h ⊢
    exact fun e he => h e (List.mem_reverse.mp he)
  | some a =>
    rw [lookup_some_iff hr'] at h
    rw [lookup_some_iff hr]
    exact List.mem_reverse.mpr h

omit [LawfulBEq κ] in
/-- The entries of a well-formed sequence have distinct keys. -/
theorem distinct_toList {s : KeySeq κ β} (hs : s.WF) : Distinct s.toList := by
  cases s with
  | small r => exact hs
  | big t => exact KeyTree.distinct_toList hs

omit [LawfulBEq κ] in
/-- `size` is the number of entries. -/
theorem size_eq (s : KeySeq κ β) : s.size = s.toList.length := by
  cases s with
  | small r => simp [size, toList]
  | big t => simp [size, toList, KeyTree.size, KeyTree.toList, Std.TreeMap.length_toList]

/-- In a well-formed sequence, `contains k` holds exactly when some entry has key `k`. -/
theorem contains_iff {s : KeySeq κ β} (hs : s.WF) (k : κ) :
    s.contains k = true ↔ ∃ b, (k, b) ∈ s.toList := by
  cases s with
  | small r =>
    show (r.lookup k).isSome = true ↔ ∃ b, (k, b) ∈ r.reverse
    rw [lookup_isSome_iff]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.2, List.mem_reverse.mpr he⟩
    · rintro ⟨b, hb⟩; exact ⟨_, List.mem_reverse.mp hb, rfl⟩
  | big t =>
    show t.idx.contains k = true ↔ ∃ b, (k, b) ∈ t.toList
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨b, hb⟩ := (hs.idx k i).mp hi
      exact ⟨b, KeyTree.mem_toList.mpr ⟨i, hb⟩⟩
    · rintro ⟨b, hb⟩
      obtain ⟨i, hi⟩ := KeyTree.mem_toList.mp hb
      exact ⟨i, (hs.idx k i).mpr ⟨b, hi⟩⟩

omit [LawfulBEq κ] in
/-- The empty sequence is well formed. -/
theorem wf_empty : (empty : KeySeq κ β).WF := List.Pairwise.nil

omit [LawfulBEq κ] in
/-- The empty sequence has no entries; `simp` uses it as a definitional step, which leaves no
constant in the proof term. -/
theorem toList_empty : (empty : KeySeq κ β).toList = [] := rfl

/-- On a well-formed sequence, `push` gives a well-formed sequence whose entries are `pushL` of the
old entries, and returns the value `pushVal` leaves at `k`. -/
theorem push_spec (f : β → β → β) {s : KeySeq κ β} (hs : s.WF) (k : κ) (b : β) :
    (s.push f k b).1.WF ∧ (s.push f k b).1.toList = pushL f s.toList k b ∧
      (s.push f k b).2 = pushVal f s.toList k b := by
  cases s with
  | small r =>
    have hr : Distinct r.reverse := hs
    by_cases hc : r.length < cap
    · have hl := lookup_rev hr k
      cases hk : r.lookup k with
      | some a =>
        have e : push f (small r) k b = (.small (r.map (bump f k b)), f a b) := by
          simp only [push, hc, ↓reduceIte, hk]
        have t : (small (r.map (bump f k b)) : KeySeq κ β).toList = pushL f r.reverse k b := by
          show (r.map _).reverse = _
          rw [← List.map_reverse]
          unfold pushL
          rw [hl, hk]
        rw [e]
        refine ⟨?_, t, ?_⟩
        · show Distinct (small (r.map (bump f k b)) : KeySeq κ β).toList
          rw [t]; exact distinct_pushL f hr k b
        · show f a b = pushVal f r.reverse k b
          unfold pushVal
          rw [hl, hk]
      | none =>
        have e : push f (small r) k b = (.small ((k, b) :: r), b) := by
          simp only [push, hc, ↓reduceIte, hk]
        have t : (small ((k, b) :: r) : KeySeq κ β).toList = pushL f r.reverse k b := by
          show ((k, b) :: r).reverse = _
          unfold pushL
          rw [hl, hk, List.reverse_cons]
        rw [e]
        refine ⟨?_, t, ?_⟩
        · show Distinct (small ((k, b) :: r) : KeySeq κ β).toList
          rw [t]; exact distinct_pushL f hr k b
        · show b = pushVal f r.reverse k b
          unfold pushVal
          rw [hl, hk]
    · have e : push f (small r) k b =
          (.big ((grow r.reverse).push f k b).1, ((grow r.reverse).push f k b).2) := by
        simp only [push, hc, ↓reduceIte]
      rw [e]
      obtain ⟨w, h⟩ := wf_grow hr
      obtain ⟨w', h', v⟩ := KeyTree.push_spec f w k b
      refine ⟨w', ?_, ?_⟩
      · show ((grow r.reverse).push f k b).1.toList = _
        rw [h', h]; rfl
      · show ((grow r.reverse).push f k b).2 = _
        rw [v, h]; rfl
  | big t => exact KeyTree.push_spec f hs k b

/-- On well-formed sequences whose flags record whether some value satisfies `z`, `merge` gives a
well-formed sequence whose entries are `mergeL` of the two entry lists, together with whether
some value satisfies `z`. -/
theorem merge_spec (f : β → β → β) (z : β → Bool)
    (habs : ∀ a b, z a = true → z (f a b) = true) (habs' : ∀ a b, z a = true → z (f b a) = true)
    {a b : KeySeq κ β} (ha : a.WF) (hb : b.WF) {da db : Bool} (hda : da = anyVal z a.toList)
    (hdb : db = anyVal z b.toList) :
    (merge f z a b da db).1.WF ∧ (merge f z a b da db).1.toList = mergeL f a.toList b.toList ∧
      (merge f z a b da db).2 = anyVal z (merge f z a b da db).1.toList := by
  have hbig : ∀ {x y : KeyTree κ β}, x.WF → y.WF → x.toList = a.toList → y.toList = b.toList →
      (KeyTree.merge f z x y da db).1.WF ∧
        (KeyTree.merge f z x y da db).1.toList = mergeL f a.toList b.toList ∧
        (KeyTree.merge f z x y da db).2 = anyVal z (KeyTree.merge f z x y da db).1.toList := by
    intro x y hx hy ex ey
    rw [← ex, ← ey]
    exact KeyTree.merge_spec f z habs habs' hx hy (by rw [ex]; exact hda) (by rw [ey]; exact hdb)
  have hgen := hbig (wf_tree ha).1 (wf_tree hb).1 (wf_tree ha).2 (wf_tree hb).2
  cases a with
  | small A =>
    cases b with
    | small B =>
      by_cases hc : A.length + B.length ≤ cap
      · have e : merge f z (small A) (small B) da db =
            (.small (mergeL f A.reverse B.reverse).reverse,
              anyVal z (mergeL f A.reverse B.reverse)) := by
          simp only [merge, hc, ↓reduceIte]
        rw [e]
        have t : (small (mergeL f A.reverse B.reverse).reverse : KeySeq κ β).toList =
            mergeL f A.reverse B.reverse := List.reverse_reverse _
        refine ⟨?_, t, by rw [t]⟩
        show Distinct (small (mergeL f A.reverse B.reverse).reverse : KeySeq κ β).toList
        rw [t, ← foldl_pushL f A.reverse B.reverse hb]
        exact distinct_foldl f B.reverse A.reverse ha
      · have e : merge f z (small A) (small B) da db =
            (.big (KeyTree.merge f z (grow A.reverse) (grow B.reverse) da db).1,
              (KeyTree.merge f z (grow A.reverse) (grow B.reverse) da db).2) := by
          simp only [merge, hc, ↓reduceIte]
        rw [e]
        exact hgen
    | big _ => exact hgen
  | big _ => cases b <;> exact hgen

end KeySeq

end Hex.VirtualSubst
