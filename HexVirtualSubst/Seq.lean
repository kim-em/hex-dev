/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

@[expose] public section

/-!
Persistent sequences with logarithmic positional access.

A `Seq α σ` is a height-balanced (AVL) binary tree whose in-order traversal is the sequence
(`toList`). Every node caches its height, its size and a summary of its elements, combined by a
`Measure α σ` instance. Reading (`get?`) and replacing (`set`) an element, and inserting one
(`insertAt`), take `O(log n)` steps and share all untouched subtrees, so the old sequence stays
valid. `ofList` builds a balanced sequence in linear time.

Only the sequence is specified: `toList` of each operation is stated with list operations,
assuming the cached sizes are correct (`Sized`), which every operation preserves. The balance,
and with it the logarithmic bounds, is a property of the implementation that no statement depends
on.
-/

namespace Hex.VirtualSubst

/-- A summary of sequence elements, kept at every node of a `Seq`: `measure` summarizes one
element, `combine` two adjacent parts, and `empty` the empty sequence. -/
class Measure (α : Type) (σ : Type) where
  /-- The summary of a single element. -/
  measure : α → σ
  /-- The summary of the empty sequence. -/
  empty (α) : σ
  /-- The summary of two adjacent parts, given the summaries of the left and right parts. -/
  combine (α) : σ → σ → σ

/-- No summary. -/
instance {α : Type} : Measure α Unit := ⟨fun _ => (), (), fun _ _ => ()⟩

/-- A sequence as a height-balanced binary tree: each node caches its height, its size and
the summary of its elements. -/
inductive Seq (α σ : Type) where
  | nil
  | node (height size : Nat) (sum : σ) (l : Seq α σ) (x : α) (r : Seq α σ)
  deriving Inhabited

namespace Seq

variable {α σ : Type}

/-- The elements in order. Compiled code prepends them to an accumulator
(`toList_eq_toListImpl`). -/
noncomputable def toList : Seq α σ → List α
  | nil => []
  | node _ _ _ l x r => l.toList ++ x :: r.toList

/-- The elements in order, prepended to `acc`, in time linear in the size. -/
def toListOnto : Seq α σ → List α → List α
  | nil, acc => acc
  | node _ _ _ l x r, acc => l.toListOnto (x :: r.toListOnto acc)

/-- `toListOnto` prepends the elements to the accumulator. -/
theorem toListOnto_eq : ∀ (t : Seq α σ) (acc : List α), t.toListOnto acc = t.toList ++ acc
  | nil, _ => rfl
  | node _ _ _ l x r, acc => by
    simp [toListOnto, toList, toListOnto_eq l, toListOnto_eq r]

/-- `toList` through `toListOnto`. -/
def toListImpl (t : Seq α σ) : List α := t.toListOnto []

/-- Compiled `toList` runs `toListOnto`. -/
@[csimp] theorem toList_eq_toListImpl : @toList = @toListImpl := by
  funext α σ t
  simp [toListImpl, toListOnto_eq]

/-- The cached height. -/
def height : Seq α σ → Nat
  | nil => 0
  | node h .. => h

/-- The cached size. -/
def size : Seq α σ → Nat
  | nil => 0
  | node _ n .. => n

/-- Every cached size is the number of elements below it. -/
def Sized : Seq α σ → Prop
  | nil => True
  | node _ n _ l _ r => n = l.size + r.size + 1 ∧ l.Sized ∧ r.Sized

/-- The cached size of a sized sequence is its length. -/
theorem size_eq : ∀ {t : Seq α σ}, t.Sized → t.size = t.toList.length
  | nil, _ => rfl
  | node _ n _ l _ r, ⟨hn, hl, hr⟩ => by
    show n = (l.toList ++ _ :: r.toList).length
    rw [hn, size_eq hl, size_eq hr]; simp; omega

/-- Element `i`, if there is one. -/
def get? : Seq α σ → Nat → Option α
  | nil, _ => none
  | node _ _ _ l x r, i =>
    if i < l.size then l.get? i
    else if i = l.size then some x
    else r.get? (i - l.size - 1)

/-- `get?` reads the list of elements. -/
theorem get?_eq : ∀ {t : Seq α σ}, t.Sized → ∀ i, t.get? i = t.toList[i]?
  | nil, _, _ => rfl
  | node _ _ _ l x r, ⟨_, hl, hr⟩, i => by
    simp only [get?, toList, size_eq hl]
    split
    · rw [get?_eq hl, List.getElem?_append_left ‹_›]
    · split
      · subst i; simp
      · rw [get?_eq hr, List.getElem?_append_right (by omega),
          show i - l.toList.length = (i - l.toList.length - 1) + 1 by omega]
        rfl

variable [Measure α σ]

/-- The cached summary. -/
def sum : Seq α σ → σ
  | nil => Measure.empty α
  | node _ _ s .. => s

/-- The node `l x r`, with its height, size and summary computed from the children. -/
def mk (l : Seq α σ) (x : α) (r : Seq α σ) : Seq α σ :=
  node (max l.height r.height + 1) (l.size + r.size + 1)
    (Measure.combine α (Measure.combine α l.sum (Measure.measure x)) r.sum) l x r

/-- The elements of a node. -/
@[simp] theorem toList_mk (l : Seq α σ) (x : α) (r : Seq α σ) :
    (mk l x r).toList = l.toList ++ x :: r.toList := rfl

/-- `mk` of sized children is sized. -/
theorem sized_mk {l r : Seq α σ} (x : α) (hl : l.Sized) (hr : r.Sized) : (mk l x r).Sized :=
  ⟨rfl, hl, hr⟩

/-- `mk l x r`, rotated right when `l` is two levels higher than `r`. -/
def rotR (l : Seq α σ) (x : α) (r : Seq α σ) : Seq α σ :=
  match l with
  | node _ _ _ ll lx lr =>
    if lr.height ≤ ll.height then mk ll lx (mk lr x r)
    else
      match lr with
      | node _ _ _ a y b => mk (mk ll lx a) y (mk b x r)
      | nil => mk l x r
  | nil => mk l x r

/-- `mk l x r`, rotated left when `r` is two levels higher than `l`. -/
def rotL (l : Seq α σ) (x : α) (r : Seq α σ) : Seq α σ :=
  match r with
  | node _ _ _ rl rx rr =>
    if rl.height ≤ rr.height then mk (mk l x rl) rx rr
    else
      match rl with
      | node _ _ _ a y b => mk (mk l x a) y (mk b rx rr)
      | nil => mk l x r
  | nil => mk l x r

/-- The node `l x r`, rebalanced when the heights of `l` and `r` differ by two. -/
def bal (l : Seq α σ) (x : α) (r : Seq α σ) : Seq α σ :=
  if r.height + 1 < l.height then rotR l x r
  else if l.height + 1 < r.height then rotL l x r
  else mk l x r

/-- A right rotation keeps the elements in order. -/
@[simp] theorem toList_rotR (l : Seq α σ) (x : α) (r : Seq α σ) :
    (rotR l x r).toList = l.toList ++ x :: r.toList := by
  unfold rotR
  split
  · rename_i ll lx lr
    split
    · simp [toList]
    · split <;> simp [toList]
  · rfl

/-- A left rotation keeps the elements in order. -/
@[simp] theorem toList_rotL (l : Seq α σ) (x : α) (r : Seq α σ) :
    (rotL l x r).toList = l.toList ++ x :: r.toList := by
  unfold rotL
  split
  · split
    · simp [toList]
    · split <;> simp [toList]
  · rfl

/-- Rebalancing keeps the elements in order. -/
@[simp] theorem toList_bal (l : Seq α σ) (x : α) (r : Seq α σ) :
    (bal l x r).toList = l.toList ++ x :: r.toList := by
  unfold bal; split
  · exact toList_rotR ..
  · split
    · exact toList_rotL ..
    · rfl

/-- A right rotation of sized children is sized. -/
theorem sized_rotR {l r : Seq α σ} (x : α) (hl : l.Sized) (hr : r.Sized) :
    (rotR l x r).Sized := by
  unfold rotR
  split
  · obtain ⟨_, hll, hlr⟩ := hl
    split
    · exact sized_mk _ hll (sized_mk _ hlr hr)
    · split
      · obtain ⟨_, ha, hb⟩ := hlr
        exact sized_mk _ (sized_mk _ hll ha) (sized_mk _ hb hr)
      · exact sized_mk _ ⟨‹_›, hll, hlr⟩ hr
  · exact sized_mk _ hl hr

/-- A left rotation of sized children is sized. -/
theorem sized_rotL {l r : Seq α σ} (x : α) (hl : l.Sized) (hr : r.Sized) :
    (rotL l x r).Sized := by
  unfold rotL
  split
  · obtain ⟨_, hrl, hrr⟩ := hr
    split
    · exact sized_mk _ (sized_mk _ hl hrl) hrr
    · split
      · obtain ⟨_, ha, hb⟩ := hrl
        exact sized_mk _ (sized_mk _ hl ha) (sized_mk _ hb hrr)
      · exact sized_mk _ hl ⟨‹_›, hrl, hrr⟩
  · exact sized_mk _ hl hr

/-- Rebalancing sized children gives a sized sequence. -/
theorem sized_bal {l r : Seq α σ} (x : α) (hl : l.Sized) (hr : r.Sized) : (bal l x r).Sized := by
  unfold bal; split
  · exact sized_rotR _ hl hr
  · split
    · exact sized_rotL _ hl hr
    · exact sized_mk _ hl hr

/-- The sequence with element `i` replaced by `y`; unchanged if there is no element `i`. -/
def set : Seq α σ → Nat → α → Seq α σ
  | nil, _, _ => nil
  | node _ _ _ l x r, i, y =>
    if i < l.size then mk (l.set i y) x r
    else if i = l.size then mk l y r
    else mk l x (r.set (i - l.size - 1) y)

/-- `set` keeps a sequence sized. -/
theorem sized_set : ∀ {t : Seq α σ} (i : Nat) (y : α), t.Sized → (t.set i y).Sized
  | nil, _, _, _ => trivial
  | node _ _ _ l x r, i, y, ⟨_, hl, hr⟩ => by
    simp only [set]
    split
    · exact sized_mk _ (sized_set i y hl) hr
    · split
      · exact sized_mk _ hl hr
      · exact sized_mk _ hl (sized_set _ y hr)

/-- `set` replaces one element of the list. -/
theorem toList_set : ∀ {t : Seq α σ}, t.Sized → ∀ (i : Nat) (y : α),
    (t.set i y).toList = t.toList.set i y
  | nil, _, _, _ => rfl
  | node _ _ _ l x r, ⟨_, hl, hr⟩, i, y => by
    simp only [set, toList, size_eq hl]
    split
    · simp [toList_set hl, List.set_append_left _ _ ‹_›]
    · split
      · subst i; simp
      · rw [toList_mk, toList_set hr, List.set_append_right _ _ (by omega),
          show i - l.toList.length = (i - l.toList.length - 1) + 1 by omega]
        rfl

/-- The sequence with `y` inserted before element `i`, or at the end if there are at most `i`
elements. -/
def insertAt : Seq α σ → Nat → α → Seq α σ
  | nil, _, y => mk nil y nil
  | node _ _ _ l x r, i, y =>
    if i ≤ l.size then bal (l.insertAt i y) x r
    else bal l x (r.insertAt (i - l.size - 1) y)

/-- `insertAt` keeps a sequence sized. -/
theorem sized_insertAt : ∀ {t : Seq α σ} (i : Nat) (y : α), t.Sized → (t.insertAt i y).Sized
  | nil, _, _, _ => sized_mk _ trivial trivial
  | node _ _ _ l x r, i, y, ⟨_, hl, hr⟩ => by
    simp only [insertAt]
    split
    · exact sized_bal _ (sized_insertAt i y hl) hr
    · exact sized_bal _ hl (sized_insertAt _ y hr)

/-- `insertAt` inserts into the list. -/
theorem toList_insertAt : ∀ {t : Seq α σ}, t.Sized → ∀ (i : Nat) (y : α),
    i ≤ t.toList.length → (t.insertAt i y).toList = t.toList.take i ++ y :: t.toList.drop i
  | nil, _, i, y, h => by simp_all [insertAt, toList]
  | node _ _ _ l x r, ⟨_, hl, hr⟩, i, y, h => by
    simp only [insertAt, size_eq hl]
    simp only [toList, List.length_append, List.length_cons] at h ⊢
    split
    · rw [toList_bal, toList_insertAt hl i y ‹_›, List.take_append_of_le_length ‹_›,
        List.drop_append_of_le_length ‹_›]
      simp
    · have h1 : l.toList.take i = l.toList := List.take_of_length_le (by omega)
      have h2 : l.toList.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hj : i - l.toList.length = (i - l.toList.length - 1) + 1 := by omega
      rw [toList_bal, toList_insertAt hr _ y (by omega), List.take_append, List.drop_append,
        h1, h2, hj]
      simp

/-- `zs` inserted before element `i`, in order. -/
def insertAll (t : Seq α σ) (i : Nat) : List α → Seq α σ
  | [] => t
  | z :: zs => (t.insertAt i z).insertAll (i + 1) zs

/-- `insertAll` keeps a sequence sized. -/
theorem sized_insertAll : ∀ {t : Seq α σ} (i : Nat) (zs : List α), t.Sized →
    (t.insertAll i zs).Sized
  | _, _, [], h => h
  | _, i, _ :: zs, h => sized_insertAll (i + 1) zs (sized_insertAt i _ h)

/-- `insertAll` inserts a list into the list. -/
theorem toList_insertAll : ∀ {t : Seq α σ}, t.Sized → ∀ (i : Nat) (zs : List α),
    i ≤ t.toList.length → (t.insertAll i zs).toList = t.toList.take i ++ zs ++ t.toList.drop i
  | _, _, _, [], _ => by simp [insertAll]
  | t, h, i, z :: zs, hi => by
    have e := toList_insertAt h i z hi
    have hA : (t.toList.take i).length = i := by simp; omega
    have hl : i + 1 ≤ (t.insertAt i z).toList.length := by rw [e]; simp; omega
    have h1 : (t.toList.take i).take (i + 1) = t.toList.take i :=
      List.take_of_length_le (by omega)
    have h2 : (t.toList.take i).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [insertAll, toList_insertAll (sized_insertAt i z h) (i + 1) zs hl, e,
      List.take_append, List.drop_append, hA, h1, h2, show i + 1 - i = 1 by omega]
    simp

/-- The first `n` elements of `xs` as a balanced sequence, and the remaining elements. -/
def build : Nat → List α → Seq α σ × List α
  | 0, xs => (nil, xs)
  | n + 1, xs =>
    let p := build (n / 2) xs
    match p.2 with
    | [] => (p.1, [])
    | x :: ys =>
      let q := build (n - n / 2) ys
      (mk p.1 x q.1, q.2)
termination_by n => n
decreasing_by all_goals omega

/-- `build n xs` is a sized sequence of the first `n` elements, and returns the rest. -/
theorem build_spec : ∀ (n : Nat) (xs : List α),
    (build (σ := σ) n xs).1.Sized ∧ (build (σ := σ) n xs).1.toList = xs.take n ∧
      (build (σ := σ) n xs).2 = xs.drop n
  | 0, xs => by simp [build, Sized, toList]
  | n + 1, xs => by
    obtain ⟨hl1, hl2, hl3⟩ := build_spec (n / 2) xs
    rw [build]
    dsimp only
    split
    · rename_i h
      rw [h] at hl3
      have hlen : xs.length ≤ n / 2 := by
        have := congrArg List.length hl3; simp at this; omega
      refine ⟨hl1, ?_, ?_⟩
      · rw [hl2, List.take_of_length_le hlen, List.take_of_length_le (by omega)]
      · simp; omega
    · rename_i x ys h
      rw [h] at hl3
      obtain ⟨hr1, hr2, hr3⟩ := build_spec (n - n / 2) ys
      have hx : xs = xs.take (n / 2) ++ x :: ys := by rw [hl3, List.take_append_drop]
      have hA : (xs.take (n / 2)).length = n / 2 := by
        have := congrArg List.length hl3; simp at this; simp; omega
      have hk : n + 1 - n / 2 = (n - n / 2) + 1 := by omega
      have h1 : (xs.take (n / 2)).take (n + 1) = xs.take (n / 2) :=
        List.take_of_length_le (by omega)
      have h2 : (xs.take (n / 2)).drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨sized_mk _ hl1 hr1, ?_, ?_⟩
      · rw [toList_mk, hl2, hr2]
        conv => rhs; rw [hx]
        rw [List.take_append, h1, hA, hk]
        simp
      · rw [hr3]
        conv => rhs; rw [hx]
        rw [List.drop_append, h2, hA, hk]
        simp
termination_by n => n
decreasing_by all_goals omega

/-- The elements of `xs` as a balanced sequence. -/
def ofList (xs : List α) : Seq α σ := (build xs.length xs).1

/-- `ofList` is sized. -/
theorem sized_ofList (xs : List α) : (ofList (σ := σ) xs).Sized := (build_spec _ xs).1

/-- `ofList` keeps the elements in order. -/
@[simp] theorem toList_ofList (xs : List α) : (ofList (σ := σ) xs).toList = xs := by
  rw [ofList, (build_spec _ xs).2.1, List.take_length]

end Seq

end Hex.VirtualSubst
