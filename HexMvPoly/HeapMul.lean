/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.DenseMul

@[expose] public section
set_option backward.proofsInPublic true

/-!
Heap multiplication of sparse polynomials (Johnson's algorithm, in the form of
Monagan and Pearce, *Sparse polynomial multiplication and division in Maple
14*, 2009).

The term products `p[i] · q[j]` are read in rows: the rows run over the
factor with fewer terms and each row over the other factor's terms, from the
greatest down. Under a monomial order every row decreases, so a max-heap
holding each row's next unread product yields all `s·t` products in decreasing
order while it holds at most `min s t` of them, and the products at a
monomial come out together. Each monomial's products are summed as they are
read, so the output is produced in order without sorting the products.

The reference multiplication adds the products at a monomial from `0` in
order of `i`, and the coefficient ring need not be commutative or
associative. The heap breaks ties between equal monomials by the smaller `i`,
and the loop checks as it reads that the monomials of successive groups
strictly decrease and that within a group `i` strictly increases. These
checks hold for every monomial order. If one fails, or the comparator is not
a monomial order, `mulHeap` falls back to sorting the products, so it is
`ofTerms (products p q)` for every comparator.
-/

namespace Hex.MvPoly

universe u v

namespace HeapMul

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- The term product `p[i] · q[j]`, keyed by its monomial. -/
structure Entry (n : Nat) where
  key : Mono n
  i : Nat
  j : Nat

variable (cmp) in
/-- Heap order on entries: by key, and among equal keys the entry with the
smaller `i` is greater, so it is read first. -/
@[inline] def Entry.le (a b : Entry n) : Bool :=
  match cmp a.key b.key with
  | .lt => true
  | .eq => b.i ≤ a.i
  | .gt => false

/-! # A binary max-heap in an array

Only the heap's contents up to permutation matter for correctness, so each
operation is stated as a permutation of its array; the heap order only makes
the reads come out in order. -/

namespace ArrayHeap

variable (cmp)

/-- Swap the entry at `i` down while a child is greater, at most `fuel` times. -/
@[specialize] def siftDown : Nat → Array (Entry n) → Nat → Array (Entry n)
  | 0, a, _ => a
  | fuel + 1, a, i =>
      if hi : i < a.size then
        let l := 2 * i + 1
        if hl : l < a.size then
          let m : Fin a.size := if Entry.le cmp a[i] a[l] then ⟨l, hl⟩ else ⟨i, hi⟩
          let m : Fin a.size :=
            if hr : l + 1 < a.size then (if Entry.le cmp a[m] a[l + 1] then ⟨l + 1, hr⟩ else m) else m
          if m.1 == i then a else siftDown fuel (a.swap i m.1 hi m.2) m.1
        else a
      else a

/-- Replace the greatest entry by `x`. -/
@[specialize] def replaceTop (a : Array (Entry n)) (x : Entry n) : Array (Entry n) :=
  siftDown cmp a.size (a.setIfInBounds 0 x) 0

/-- Remove the greatest entry. -/
@[specialize] def popTop (a : Array (Entry n)) : Array (Entry n) :=
  match a.back? with
  | none => a
  | some b =>
      let a := a.pop
      if a.size = 0 then a else siftDown cmp a.size (a.setIfInBounds 0 b) 0

/-- Arrange an array as a heap. -/
@[specialize] def heapify (a : Array (Entry n)) : Array (Entry n) :=
  (List.range (a.size / 2)).foldl (fun a k => siftDown cmp a.size a (a.size / 2 - 1 - k)) a

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem siftDown_perm : ∀ (fuel : Nat) (a : Array (Entry n)) (i : Nat),
    (siftDown cmp fuel a i).toList.Perm a.toList
  | 0, _, _ => List.Perm.refl _
  | fuel + 1, a, i => by
    unfold siftDown
    dsimp only
    repeat' split
    all_goals first
      | exact List.Perm.refl _
      | exact (siftDown_perm fuel _ _).trans (Array.perm_iff_toList_perm.mp (Array.swap_perm _ _))

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem replaceTop_perm {a : Array (Entry n)} {e : Entry n} {t : List (Entry n)} (h : a.toList = e :: t) (x : Entry n) :
    (replaceTop cmp a x).toList.Perm (x :: t) := by
  unfold replaceTop
  refine (siftDown_perm cmp _ _ _).trans ?_
  rw [Array.toList_setIfInBounds, h]
  exact List.Perm.refl _

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem popTop_perm {a : Array (Entry n)} {e : Entry n} {t : List (Entry n)} (h : a.toList = e :: t) :
    (popTop cmp a).toList.Perm t := by
  unfold popTop
  have hb : a.back? = (e :: t).getLast? := by rw [← h, Array.getLast?_toList]
  rw [hb]
  split
  · rename_i hn; simp at hn
  · rename_i b hb'
    dsimp only
    have hpop : a.pop.toList = (e :: t).dropLast := by rw [Array.toList_pop, h]
    split
    · rename_i h0
      have : a.pop.toList = [] := by rw [← Array.length_toList, List.length_eq_zero_iff] at h0; exact h0
      rw [this]
      rw [hpop] at this
      cases t with
      | nil => exact List.Perm.refl _
      | cons _ _ => simp at this
    · rename_i h0
      refine (siftDown_perm cmp _ _ _).trans ?_
      rw [Array.toList_setIfInBounds, hpop]
      cases t with
      | nil =>
          exfalso; apply h0
          rw [Array.size_pop, ← Array.length_toList, h]; rfl
      | cons u t =>
          have hl : (e :: u :: t).getLast? = (u :: t).getLast? := rfl
          rw [hl, List.getLast?_eq_some_iff] at hb'
          obtain ⟨ys, hys⟩ := hb'
          rw [hys]
          simp only [List.dropLast_cons_of_ne_nil (by simp : ys ++ [b] ≠ []),
            List.dropLast_concat, List.set_cons_zero]
          exact List.perm_append_singleton b ys |>.symm

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem heapify_perm (a : Array (Entry n)) : (heapify cmp a).toList.Perm a.toList := by
  unfold heapify
  generalize List.range (a.size / 2) = l
  induction l generalizing a with
  | nil => exact List.Perm.refl _
  | cons k l ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans (siftDown_perm cmp _ _ _)

end ArrayHeap

/-- The running sum of one group of products at the monomial `key`; `i` is
the row of the last product added. -/
structure Group (n : Nat) (R : Type u) where
  key : Mono n
  i : Nat
  sum : R

section Exec

variable [Zero R] [Add R] [Mul R] [BEq R]

/-- Default term for out-of-range reads. -/
def zeroTerm : Mono n × R := (Mono.zero, 0)

/-- The monomial of `p[i] · q[j]`. -/
@[inline] def keyAt (p q : MvPoly n R cmp) (i j : Nat) : Mono n :=
  Mono.mul (p.terms[i]?.getD zeroTerm).1 (q.terms[j]?.getD zeroTerm).1

/-- The coefficient of `p[i] · q[j]`. -/
@[inline] def coefAt (p q : MvPoly n R cmp) (i j : Nat) : R :=
  (p.terms[i]?.getD zeroTerm).2 * (q.terms[j]?.getD zeroTerm).2

/-- The term product at an index pair. -/
def prod (p q : MvPoly n R cmp) (x : Nat × Nat) : Mono n × R :=
  (keyAt p q x.1 x.2, coefAt p q x.1 x.2)

/-- The entry for `p[i] · q[j]`. -/
@[inline] def entry (p q : MvPoly n R cmp) (i j : Nat) : Entry n :=
  ⟨keyAt p q i j, i, j⟩

/-- The next entry in `e`'s row: rows run over `p` when `byP`, otherwise
over `q`, each from the greatest index down. -/
@[inline] def next (p q : MvPoly n R cmp) (byP : Bool) (e : Entry n) : Option (Entry n) :=
  if byP then (if e.j = 0 then none else some (entry p q e.i (e.j - 1)))
  else (if e.i = 0 then none else some (entry p q (e.i - 1) e.j))

variable (cmp) in
/-- Replace the greatest entry `e` of the heap by the next entry of its row, or
remove it at the end of the row. -/
@[inline] def advance (p q : MvPoly n R cmp) (byP : Bool) (e : Entry n)
    (H : Array (Entry n)) : Array (Entry n) :=
  match next p q byP e with
  | none => ArrayHeap.popTop cmp H
  | some e' => ArrayHeap.replaceTop cmp H e'

/-- The first entry of every row. -/
def initList (p q : MvPoly n R cmp) (byP : Bool) : List (Entry n) :=
  if byP then (List.range p.terms.size).map fun i => entry p q i (q.terms.size - 1)
  else (List.range q.terms.size).map fun j => entry p q (p.terms.size - 1) j

/-- The heap of the first entry of every row. -/
def init (p q : MvPoly n R cmp) (byP : Bool) : Array (Entry n) :=
  ArrayHeap.heapify cmp (initList p q byP).toArray

/-- Close a group, keeping its sum when it is nonzero. -/
@[inline] def flush (out : Array (Mono n × R)) (g : Group n R) : Array (Mono n × R) :=
  if g.sum == 0 then out else out.push (g.key, g.sum)

/-- Close the open group, if any. -/
def finish (out : Array (Mono n × R)) : Option (Group n R) → Array (Mono n × R)
  | none => out
  | some g => flush out g

variable (cmp) in
/-- Add the product with monomial `m`, row `i` and coefficient `c`. It joins
the open group when its monomial is the group's and its row is later, and
opens a new group when its monomial is smaller. Otherwise the check fails. -/
@[inline] def step (out : Array (Mono n × R)) (g : Option (Group n R)) (m : Mono n) (i : Nat)
    (c : R) : Option (Array (Mono n × R) × Option (Group n R)) :=
  match g with
  | none => some (out, some ⟨m, i, 0 + c⟩)
  | some g =>
      match cmp m g.key with
      | .eq => if g.i < i then some (out, some ⟨g.key, i, g.sum + c⟩) else none
      | .lt => some (flush out g, some ⟨m, i, 0 + c⟩)
      | .gt => none

/-- Read the heap to the end, at most `fuel` products, returning the nonzero
groups in decreasing order of monomial, or `none` when a check fails or the
fuel runs out. -/
def loop (p q : MvPoly n R cmp) (byP : Bool) :
    Nat → Array (Entry n) → Array (Mono n × R) → Option (Group n R) →
      Option (Array (Mono n × R))
  | fuel, H, out, g =>
      match H[0]? with
      | none => some (finish out g)
      | some e =>
          match fuel with
          | 0 => none
          | fuel + 1 =>
              match step cmp out g e.key e.i (coefAt p q e.i e.j) with
              | none => none
              | some (out', g') => loop p q byP fuel (advance cmp p q byP e H) out' g'

/-- At most `k` steps of `loop`: `.inl r` when the loop ends with `r` within
them, otherwise `.inr` of the state after `k` steps. -/
def loopFor (p q : MvPoly n R cmp) (byP : Bool) :
    Nat → Nat → Array (Entry n) → Array (Mono n × R) → Option (Group n R) →
      Option (Array (Mono n × R)) ⊕
        (Nat × Array (Entry n) × Array (Mono n × R) × Option (Group n R))
  | 0, fuel, H, out, g => .inr (fuel, H, out, g)
  | k + 1, fuel, H, out, g =>
      match H[0]? with
      | none => .inl (some (finish out g))
      | some e =>
          match fuel with
          | 0 => .inl none
          | fuel + 1 =>
              match step cmp out g e.key e.i (coefAt p q e.i e.j) with
              | none => .inl none
              | some (out', g') => loopFor p q byP k fuel (advance cmp p q byP e H) out' g'

theorem loopFor_eq (p q : MvPoly n R cmp) (byP : Bool) :
    ∀ (k fuel : Nat) (H : Array (Entry n)) (out : Array (Mono n × R)) (g : Option (Group n R)),
      loop p q byP fuel H out g =
        match loopFor p q byP k fuel H out g with
        | .inl r => r
        | .inr (fuel', H', out', g') => loop p q byP fuel' H' out' g'
  | 0, fuel, H, out, g => rfl
  | k + 1, fuel, H, out, g => by
    conv => lhs; unfold loop
    simp only [loopFor]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact loopFor_eq p q byP k _ _ _ _

/-- `loop` in a monad, running `tick` before each batch of `1024` products. The
`rounds` bound only makes the recursion structural; with fewer rounds than
batches the rest runs as `loop`, without ticks. -/
def loopM {m : Type u → Type v} [Monad m] (tick : m PUnit) (p q : MvPoly n R cmp) (byP : Bool) :
    Nat → Nat → Array (Entry n) → Array (Mono n × R) → Option (Group n R) →
      m (Option (Array (Mono n × R)))
  | 0, fuel, H, out, g => pure (loop p q byP fuel H out g)
  | rounds + 1, fuel, H, out, g => do
      tick
      match loopFor p q byP 1024 fuel H out g with
      | .inl r => pure r
      | .inr (fuel', H', out', g') => loopM tick p q byP rounds fuel' H' out' g'

theorem loopM_id (p q : MvPoly n R cmp) (byP : Bool) :
    ∀ (rounds fuel : Nat) (H : Array (Entry n)) (out : Array (Mono n × R))
      (g : Option (Group n R)),
      Id.run (loopM (pure PUnit.unit) p q byP rounds fuel H out g) = loop p q byP fuel H out g
  | 0, fuel, H, out, g => rfl
  | rounds + 1, fuel, H, out, g => by
    rw [loopFor_eq p q byP 1024]
    simp only [loopM, pure_bind]
    split
    · rfl
    · exact loopM_id p q byP rounds _ _ _ _

variable (cmp) in
/-- Strictly increasing monomials, checked along adjacent terms. -/
def chainLT : List (Mono n × R) → Bool
  | a :: b :: l => cmp a.1 b.1 == .lt && chainLT (b :: l)
  | _ => true

end Exec

section Proof

variable [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R]

/-! # Index bookkeeping -/

/-- The index pairs of all term products, in the order of `DenseMul.products`. -/
def idx (s t : Nat) : List (Nat × Nat) :=
  (List.range s).flatMap fun i => (List.range t).map fun j => (i, j)

theorem toList_eq_map_range {α : Type _} (a : Array α) (d : α) :
    a.toList = (List.range a.size).map fun i => a[i]?.getD d := by
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [Array.length_toList] at h₁
    simp [h₁]

omit [Add R] [BEq R] [LawfulBEq R] in
theorem products_eq (p q : MvPoly n R cmp) :
    DenseMul.products p q = (idx p.terms.size q.terms.size).map (prod p q) := by
  unfold DenseMul.products termsList idx
  rw [toList_eq_map_range p.terms zeroTerm, toList_eq_map_range q.terms zeroTerm]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- The products still to be read from an entry's row. -/
def pending (byP : Bool) (e : Entry n) : List (Nat × Nat) :=
  if byP then (List.range (e.j + 1)).map fun j => (e.i, j)
  else (List.range (e.i + 1)).map fun i => (i, e.j)

/-- The products still to be read from a heap. -/
def pendingH (byP : Bool) (H : Array (Entry n)) : List (Nat × Nat) :=
  H.toList.flatMap (pending byP)

theorem toList_of_getElem? {H : Array (Entry n)} {e : Entry n} (h : H[0]? = some e) :
    H.toList = e :: H.toList.tail := by
  rw [← Array.getElem?_toList] at h
  cases ht : H.toList with
  | nil => rw [ht] at h; simp at h
  | cons x t => rw [ht] at h; simp at h; rw [h]; rfl

theorem toList_of_getElem?_none {H : Array (Entry n)} (h : H[0]? = none) : H.toList = [] := by
  rw [← Array.getElem?_toList] at h
  cases ht : H.toList with
  | nil => rfl
  | cons x t => rw [ht] at h; simp at h

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem advance_perm (p q : MvPoly n R cmp) (byP : Bool) {e : Entry n} {H : Array (Entry n)}
    {t : List (Entry n)} (h : H.toList = e :: t) :
    (advance cmp p q byP e H).toList.Perm ((next p q byP e).toList ++ t) := by
  unfold advance
  split
  · rename_i hn; rw [hn]; exact ArrayHeap.popTop_perm _ h
  · rename_i e' hn; rw [hn]; exact ArrayHeap.replaceTop_perm _ h e'

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem pending_advance (p q : MvPoly n R cmp) (byP : Bool) {e : Entry n}
    {H : Array (Entry n)} {t : List (Entry n)} (h : H.toList = e :: t) :
    ((e.i, e.j) :: pendingH byP (advance cmp p q byP e H)).Perm
      (pending byP e ++ t.flatMap (pending byP)) := by
  unfold pendingH
  refine (List.Perm.cons _ (List.Perm.flatMap_right _ (advance_perm p q byP h))).trans ?_
  rw [List.flatMap_append]
  unfold next
  cases byP with
  | true =>
      simp only [↓reduceIte]
      by_cases hj : e.j = 0
      · simp only [hj, ↓reduceIte, pending, Nat.zero_add, List.range_one, List.map_cons,
          List.map_nil, Option.toList_none, List.flatMap_nil, List.nil_append,
          List.cons_append]
        exact List.Perm.refl _
      · simp only [hj, ↓reduceIte, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, pending, entry]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj), List.range_succ, List.map_append,
          List.append_assoc]
        exact List.perm_middle.symm
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi : e.i = 0
      · simp only [hi, ↓reduceIte, pending, Bool.false_eq_true, Nat.zero_add, List.range_one,
          List.map_cons, List.map_nil, Option.toList_none, List.flatMap_nil, List.nil_append,
          List.cons_append]
        exact List.Perm.refl _
      · simp only [hi, ↓reduceIte, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, pending, Bool.false_eq_true, entry]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), List.range_succ, List.map_append,
          List.append_assoc]
        exact List.perm_middle.symm

/-- Every entry's key is its product's monomial. -/
def WF (p q : MvPoly n R cmp) (H : Array (Entry n)) : Prop :=
  ∀ e ∈ H.toList, e.key = keyAt p q e.i e.j

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem wf_advance {p q : MvPoly n R cmp} {byP : Bool} {e : Entry n} {H : Array (Entry n)}
    {t : List (Entry n)} (h : H.toList = e :: t)
    (hH : WF p q H) : WF p q (advance cmp p q byP e H) := by
  intro x hx
  rcases List.mem_append.mp ((advance_perm p q byP h).mem_iff.mp hx) with hx | hx
  · cases hn : next p q byP e with
    | none => rw [hn] at hx; simp at hx
    | some e' =>
        rw [hn] at hx
        simp only [Option.toList_some, List.mem_singleton] at hx
        subst hx
        unfold next at hn
        split at hn <;> split at hn <;> simp only [Option.some.injEq, reduceCtorEq] at hn <;>
          (subst hn; rfl)
  · exact hH x (by rw [h]; exact List.mem_cons_of_mem _ hx)

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem wf_init (p q : MvPoly n R cmp) (byP : Bool) : WF p q (init p q byP) := by
  intro e he
  have he := (ArrayHeap.heapify_perm _ _).mem_iff.mp he
  rw [List.toList_toArray] at he
  unfold initList at he
  split at he
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; rfl

theorem nodup_rows {s t : Nat} :
    ((List.range s).flatMap fun i => (List.range t).map fun j => (i, j)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => List.Pairwise.map _ (fun a b h hab => h (Prod.mk.inj hab).2) List.nodup_range, ?_⟩
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  exact Nat.ne_of_lt hab (Prod.mk.inj hxy).1

theorem nodup_cols {s t : Nat} :
    ((List.range t).flatMap fun j => (List.range s).map fun i => (i, j)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => List.Pairwise.map _ (fun a b h hab => h (Prod.mk.inj hab).1) List.nodup_range, ?_⟩
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  exact Nat.ne_of_lt hab (Prod.mk.inj hxy).2

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem pendingH_init (p q : MvPoly n R cmp) (byP : Bool) (hp : p.terms.size ≠ 0)
    (hq : q.terms.size ≠ 0) :
    (pendingH byP (init p q byP)).Perm (idx p.terms.size q.terms.size) := by
  unfold pendingH init
  refine (List.Perm.flatMap_right _ (ArrayHeap.heapify_perm _ _)).trans ?_
  rw [List.toList_toArray]
  unfold initList
  cases byP with
  | true =>
      simp only [↓reduceIte, List.flatMap_map, idx]
      apply List.Perm.of_eq
      congr 1
      funext i
      simp only [pending, ↓reduceIte, entry]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]
      have : (List.range q.terms.size).flatMap
          (fun j => pending false (entry p q (p.terms.size - 1) j)) =
          (List.range q.terms.size).flatMap fun j =>
            (List.range p.terms.size).map fun i => (i, j) := by
        congr 1
        funext j
        simp only [pending, Bool.false_eq_true, ↓reduceIte, entry]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
      rw [this]
      apply (List.perm_ext_iff_of_nodup nodup_cols nodup_rows).mpr
      intro x
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
      · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨j, hj, i, hi, rfl⟩

/-! # The loop reads every pending product once -/

variable (cmp) in
/-- `loop`'s group computation along a list of index pairs. -/
def foldL (p q : MvPoly n R cmp) :
    List (Nat × Nat) → Array (Mono n × R) → Option (Group n R) →
      Option (Array (Mono n × R) × Option (Group n R))
  | [], out, g => some (out, g)
  | x :: L, out, g =>
      match step cmp out g (keyAt p q x.1 x.2) x.1 (coefAt p q x.1 x.2) with
      | none => none
      | some (out', g') => foldL p q L out' g'

omit [LawfulBEq R] in
theorem loop_spec (p q : MvPoly n R cmp) (byP : Bool) :
    ∀ (fuel : Nat) (H : Array (Entry n)) (out : Array (Mono n × R)) (g : Option (Group n R))
      (res : Array (Mono n × R)), WF p q H → loop p q byP fuel H out g = some res →
      ∃ L, L.Perm (pendingH byP H) ∧ ∃ out' g', foldL cmp p q L out g = some (out', g') ∧
        res = finish out' g'
  | fuel, H, out, g, res, hwf, h => by
    unfold loop at h
    split at h
    · rename_i hp
      refine ⟨[], ?_, out, g, rfl, (Option.some.inj h).symm⟩
      simp [pendingH, toList_of_getElem?_none hp]
    · rename_i e hp
      have hH := toList_of_getElem? hp
      have he : e.key = keyAt p q e.i e.j := hwf e (by rw [hH]; exact List.mem_cons_self)
      split at h
      · cases h
      · rename_i fuel
        split at h
        · cases h
        · rename_i out' g' hs
          obtain ⟨L, hL, o, g'', hf, hres⟩ :=
            loop_spec p q byP fuel _ out' g' res (wf_advance hH hwf) h
          refine ⟨(e.i, e.j) :: L, ?_, o, g'', ?_, hres⟩
          · refine (List.Perm.cons _ hL).trans ((pending_advance p q byP hH).trans ?_)
            unfold pendingH
            rw [hH, List.flatMap_cons]
            exact List.Perm.refl _
          · simp only [foldL]
            rw [← he, hs]
            exact hf

/-! # Group invariant -/

omit [Mul R] [BEq R] [LawfulBEq R] in
theorem sumAt_append_single (k : Mono n) (l : List (Mono n × R)) (t : Mono n × R) :
    Terms.sumAt k (l ++ [t]) = if t.1 = k then Terms.sumAt k l + t.2 else Terms.sumAt k l := by
  unfold Terms.sumAt
  rw [List.filter_append]
  by_cases h : t.1 = k <;> simp [h, List.foldl_append]

omit [Mul R] [BEq R] [LawfulBEq R] in
theorem sumAt_of_forall (k : Mono n) (l : List (Mono n × R)) (h : ∀ t ∈ l, t.1 ≠ k) :
    Terms.sumAt k l = 0 := by
  unfold Terms.sumAt
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

/-- What the group state says about the products read so far, `P`. -/
structure Inv (p q : MvPoly n R cmp) (P : List (Nat × Nat)) (out : Array (Mono n × R))
    (g : Option (Group n R)) : Prop where
  none : g = none → P = [] ∧ out = #[]
  sum : ∀ G, g = some G → Terms.sumAt G.key (P.map (prod p q)) = G.sum
  ge : ∀ G, g = some G → ∀ x ∈ P, cmp (keyAt p q x.1 x.2) G.key ≠ .lt
  row : ∀ G, g = some G → ∀ x ∈ P, keyAt p q x.1 x.2 = G.key → x.1 ≤ G.i
  out : ∀ G, g = some G → ∀ k c, (k, c) ∈ out.toList ↔
    cmp k G.key = .gt ∧ c = Terms.sumAt k (P.map (prod p q)) ∧ c ≠ 0
  rows : ∀ k, (P.filter fun x => keyAt p q x.1 x.2 = k).Pairwise fun a b => a.1 < b.1

omit [BEq R] [LawfulBEq R] in
theorem inv_nil (p q : MvPoly n R cmp) : Inv p q [] #[] none where
  none := fun _ => ⟨rfl, rfl⟩
  sum := fun _ h => by cases h
  ge := fun _ h => by cases h
  row := fun _ h => by cases h
  out := fun _ h => by cases h
  rows := fun _ => List.Pairwise.nil

omit [Add R] [Mul R] in
theorem mem_flush {out : Array (Mono n × R)} {G : Group n R} {k : Mono n} {c : R} :
    (k, c) ∈ (flush out G).toList ↔ (k, c) ∈ out.toList ∨ (k = G.key ∧ c = G.sum ∧ G.sum ≠ 0) := by
  unfold flush
  by_cases h : G.sum = 0
  · simp [h]
  · have : (G.sum == 0) = false := by simpa using h
    simp only [this, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append,
      List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (h' | ⟨rfl, rfl⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, rfl, h⟩
    · rintro (h' | ⟨rfl, rfl, -⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, rfl⟩

theorem inv_step {p q : MvPoly n R cmp} {P : List (Nat × Nat)} {out : Array (Mono n × R)}
    {g : Option (Group n R)} (x : Nat × Nat) {out' : Array (Mono n × R)}
    {g' : Option (Group n R)} (hinv : Inv p q P out g)
    (hs : step cmp out g (keyAt p q x.1 x.2) x.1 (coefAt p q x.1 x.2) = some (out', g')) :
    Inv p q (P ++ [x]) out' g' := by
  have hmap : (P ++ [x]).map (prod p q) = P.map (prod p q) ++ [(keyAt p q x.1 x.2, coefAt p q x.1 x.2)] := by
    simp [prod]
  have hfilt : ∀ k, (P ++ [x]).filter (fun y => keyAt p q y.1 y.2 = k) =
      P.filter (fun y => keyAt p q y.1 y.2 = k) ++
        (if keyAt p q x.1 x.2 = k then [x] else []) := by
    intro k; rw [List.filter_append]; by_cases h : keyAt p q x.1 x.2 = k <;> simp [h]
  unfold step at hs
  split at hs
  · -- first product
    obtain ⟨rfl, rfl⟩ := hinv.none rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨(fun h => by cases h), ?_, ?_, ?_, ?_, ?_⟩
    · rintro G ⟨⟩; simp [Terms.sumAt, prod]
    · rintro G ⟨⟩ y hy; simp only [List.nil_append, List.mem_singleton] at hy; subst hy
      simp [Std.ReflCmp.compare_self]
    · rintro G ⟨⟩ y hy _; simp only [List.nil_append, List.mem_singleton] at hy; subst hy
      exact Nat.le_refl _
    · rintro G ⟨⟩ k c
      simp only [List.not_mem_nil, false_iff, List.nil_append, not_and]
      intro hk hc
      have hne : keyAt p q x.1 x.2 ≠ k := by
        intro h; subst h; simp [Std.ReflCmp.compare_self] at hk
      rw [hc, sumAt_of_forall]
      · simp
      · simpa [prod] using hne
    · intro k; simp only [List.nil_append]
      exact (List.pairwise_singleton _ x).sublist List.filter_sublist
  · rename_i G
    have hsum := hinv.sum G rfl
    have hge := hinv.ge G rfl
    have hrow := hinv.row G rfl
    have hout := hinv.out G rfl
    split at hs
    · -- same monomial
      rename_i heq
      have hkey : keyAt p q x.1 x.2 = G.key := Std.LawfulEqCmp.eq_of_compare heq
      split at hs
      · rename_i hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨(fun h => by cases h), ?_, ?_, ?_, ?_, ?_⟩
        · rintro G' ⟨⟩
          rw [hmap, sumAt_append_single, ite_eq_left hkey, hsum]
        · rintro G' ⟨⟩ y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hge y hy
          · rw [List.mem_singleton.mp hy, hkey]; simp [Std.ReflCmp.compare_self]
        · rintro G' ⟨⟩ y hy hyk
          rcases List.mem_append.mp hy with hy | hy
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hrow y hy hyk) hlt)
          · rw [List.mem_singleton.mp hy]; exact Nat.le_refl _
        · rintro G' ⟨⟩ k c
          rw [hout k c]
          constructor
          · rintro ⟨hk, hc, hc0⟩
            refine ⟨hk, ?_, hc0⟩
            have : keyAt p q x.1 x.2 ≠ k := by
              intro h; rw [← h, hkey] at hk; simp [Std.ReflCmp.compare_self] at hk
            rw [hmap, sumAt_append_single, ite_eq_right this, hc]
          · rintro ⟨hk, hc, hc0⟩
            refine ⟨hk, ?_, hc0⟩
            have : keyAt p q x.1 x.2 ≠ k := by
              intro h; rw [← h, hkey] at hk; simp [Std.ReflCmp.compare_self] at hk
            rw [hc, hmap, sumAt_append_single, ite_eq_right this]
        · intro k
          rw [hfilt k]
          split
          · rename_i hk
            refine List.pairwise_append.mpr ⟨hinv.rows k, List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            have ha' := List.mem_filter.mp ha
            exact Nat.lt_of_le_of_lt (hrow a ha'.1 (by rw [of_decide_eq_true ha'.2, ← hk, hkey]))
              hlt
          · simpa using hinv.rows k
      · cases hs
    · -- smaller monomial: a new group
      rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hnot : ∀ y ∈ P, keyAt p q y.1 y.2 ≠ keyAt p q x.1 x.2 := by
        intro y hy h; exact hge y hy (by rw [h]; exact hlt)
      have habove : ∀ k, cmp k G.key ≠ .gt → cmp k G.key ≠ .eq →
          ∀ y ∈ P, keyAt p q y.1 y.2 ≠ k := by
        intro k hk1 hk2 y hy h
        have hlt' : cmp k G.key = .lt := by
          cases hc : cmp k G.key <;> simp_all
        exact hge y hy (by rw [h]; exact hlt')
      refine ⟨(fun h => by cases h), ?_, ?_, ?_, ?_, ?_⟩
      · rintro G' ⟨⟩
        rw [hmap, sumAt_append_single, ite_eq_left rfl, sumAt_of_forall]
        intro t ht
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
        exact hnot y hy
      · rintro G' ⟨⟩ y hy
        rcases List.mem_append.mp hy with hy | hy
        · intro h
          exact hge y hy (Std.TransCmp.lt_trans h hlt)
        · rw [List.mem_singleton.mp hy]; simp [Std.ReflCmp.compare_self]
      · rintro G' ⟨⟩ y hy hyk
        rcases List.mem_append.mp hy with hy | hy
        · exact absurd hyk (hnot y hy)
        · rw [List.mem_singleton.mp hy]; exact Nat.le_refl _
      · rintro G' ⟨⟩ k c
        rw [mem_flush, hout k c]
        have hgt : cmp G.key (keyAt p q x.1 x.2) = .gt := Std.OrientedCmp.gt_of_lt hlt
        constructor
        · rintro (⟨hk, hc, hc0⟩ | ⟨rfl, rfl, hc0⟩)
          · have hk' : cmp k (keyAt p q x.1 x.2) = .gt := Std.TransCmp.gt_trans hk hgt
            refine ⟨hk', ?_, hc0⟩
            have : keyAt p q x.1 x.2 ≠ k := by
              intro h; rw [h] at hk'; simp [Std.ReflCmp.compare_self] at hk'
            rw [hmap, sumAt_append_single, ite_eq_right this, hc]
          · refine ⟨hgt, ?_, hc0⟩
            have : keyAt p q x.1 x.2 ≠ G.key := by
              intro h; rw [h] at hgt; simp [Std.ReflCmp.compare_self] at hgt
            rw [hmap, sumAt_append_single, ite_eq_right this, hsum]
        · rintro ⟨hk, hc, hc0⟩
          have hne : keyAt p q x.1 x.2 ≠ k := by
            intro h; rw [h] at hk; simp [Std.ReflCmp.compare_self] at hk
          rw [hmap, sumAt_append_single, ite_eq_right hne] at hc
          cases hcg : cmp k G.key with
          | gt => exact Or.inl ⟨rfl, hc, hc0⟩
          | eq =>
              have := Std.LawfulEqCmp.eq_of_compare hcg
              subst this
              exact Or.inr ⟨rfl, hc.trans hsum, hsum ▸ hc ▸ hc0⟩
          | lt =>
              exfalso
              apply hc0
              rw [hc, sumAt_of_forall]
              have := habove k (by simp [hcg]) (by simp [hcg])
              intro t ht
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
              exact this y hy
      · intro k
        rw [hfilt k]
        split
        · rename_i hk
          have : P.filter (fun y => keyAt p q y.1 y.2 = k) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro y hy; simpa [← hk] using hnot y hy
          rw [this]; exact List.pairwise_singleton _ _
        · simpa using hinv.rows k
    · cases hs

theorem inv_foldL {p q : MvPoly n R cmp} :
    ∀ (L P : List (Nat × Nat)) (out : Array (Mono n × R)) (g : Option (Group n R))
      (out' : Array (Mono n × R)) (g' : Option (Group n R)),
      Inv p q P out g → foldL cmp p q L out g = some (out', g') → Inv p q (P ++ L) out' g'
  | [], P, out, g, out', g', hinv, h => by
    simp only [foldL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hinv
  | x :: L, P, out, g, out', g', hinv, h => by
    simp only [foldL] at h
    split at h
    · cases h
    · rename_i o g'' hs
      have := inv_foldL L (P ++ [x]) o g'' out' g' (inv_step x hinv hs) h
      simpa using this

theorem mem_finish {p q : MvPoly n R cmp} {P : List (Nat × Nat)} {out : Array (Mono n × R)}
    {g : Option (Group n R)} (hinv : Inv p q P out g) (k : Mono n) (c : R) :
    (k, c) ∈ (finish out g).toList ↔ c = Terms.sumAt k (P.map (prod p q)) ∧ c ≠ 0 := by
  cases g with
  | none =>
      obtain ⟨rfl, rfl⟩ := hinv.none rfl
      simp [finish, Terms.sumAt]
  | some G =>
      have hsum := hinv.sum G rfl
      simp only [finish]
      rw [mem_flush, hinv.out G rfl k c]
      constructor
      · rintro (⟨-, hc, hc0⟩ | ⟨rfl, rfl, hc0⟩)
        · exact ⟨hc, hc0⟩
        · exact ⟨hsum.symm, hc0⟩
      · rintro ⟨hc, hc0⟩
        cases hcg : cmp k G.key with
        | gt => exact Or.inl ⟨rfl, hc, hc0⟩
        | eq =>
            have := Std.LawfulEqCmp.eq_of_compare hcg
            subst this
            exact Or.inr ⟨rfl, hc.trans hsum, hsum ▸ hc ▸ hc0⟩
        | lt =>
            exfalso
            apply hc0
            rw [hc, sumAt_of_forall]
            intro t ht h
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
            exact hinv.ge G rfl y hy (by simp only [prod] at h; rw [h]; exact hcg)

/-! # The groups' sums are the reference sums -/

omit [BEq R] [LawfulBEq R] in
theorem sumAt_map (p q : MvPoly n R cmp) (k : Mono n) (L : List (Nat × Nat)) :
    Terms.sumAt k (L.map (prod p q)) =
      ((L.filter fun x => keyAt p q x.1 x.2 = k).map (prod p q)).foldl
        (fun a t => a + t.2) 0 := by
  unfold Terms.sumAt
  rw [List.filter_map]
  rfl

theorem pairwise_idx (s t : Nat) : (idx s t).Pairwise fun a b => a.1 ≤ b.1 := by
  unfold idx
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => Nat.le_refl _
  · refine (List.pairwise_lt_range).imp ?_
    intro a b hab x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Nat.le_of_lt hab

omit [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem filter_eq {p q : MvPoly n R cmp} {L : List (Nat × Nat)} (hL : L.Perm (idx p.terms.size q.terms.size))
    (k : Mono n) (hrows : (L.filter fun x => keyAt p q x.1 x.2 = k).Pairwise fun a b => a.1 < b.1) :
    L.filter (fun x => keyAt p q x.1 x.2 = k) =
      (idx p.terms.size q.terms.size).filter (fun x => keyAt p q x.1 x.2 = k) := by
  have hperm := hL.filter (fun x => keyAt p q x.1 x.2 = k)
  have hnd : ((idx p.terms.size q.terms.size).filter
      (fun x => keyAt p q x.1 x.2 = k)).Pairwise fun a b => a.1 ≠ b.1 := by
    have : ((L.filter fun x => keyAt p q x.1 x.2 = k).map Prod.fst).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hrows.imp Nat.ne_of_lt
    have := (hperm.map Prod.fst).nodup_iff.mp this
    rw [List.Nodup, List.pairwise_map] at this
    exact this
  have hle := (pairwise_idx p.terms.size q.terms.size).sublist
    (@List.filter_sublist _ (fun x => decide (keyAt p q x.1 x.2 = k)) _)
  have hlt : ((idx p.terms.size q.terms.size).filter
      (fun x => keyAt p q x.1 x.2 = k)).Pairwise fun a b => a.1 < b.1 :=
    (hle.and hnd).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  exact hperm.eq_of_pairwise (fun a _ b _ hab hba => absurd (Nat.lt_trans hab hba) (Nat.lt_irrefl _))
    hrows hlt

omit [Std.LawfulEqCmp cmp] [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R] in
theorem sorted_of_chainLT :
    ∀ {l : List (Mono n × R)}, chainLT cmp l = true → Terms.Sorted cmp l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
      simp only [chainLT, Bool.and_eq_true, beq_iff_eq] at h
      have ih := sorted_of_chainLT h.2
      refine List.Pairwise.cons ?_ ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Std.TransCmp.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

end Proof

/-! # Heap multiplication -/

section Mul

variable [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R]

/-- Rows run over `p` when it has at most as many terms as `q`. -/
@[inline] def byP (p q : MvPoly n R cmp) : Bool := decide (p.terms.size ≤ q.terms.size)

/-- The polynomial with the increasing, nonzero terms `l`, checked. -/
@[inline] def ofChecked (l : List (Mono n × R))
    (h : chainLT cmp l = true ∧ (l.all fun t => !(t.2 == 0)) = true) : MvPoly n R cmp where
  terms := l.toArray
  sorted := by rw [List.toList_toArray]; exact sorted_of_chainLT h.1
  nonzero := by
    rw [List.toList_toArray]
    intro t ht
    have := List.all_eq_true.mp h.2 t ht
    simpa using this

/-- `p * q` by heap multiplication, falling back to sorting the term products
when a check fails. -/
def mulHeap (p q : MvPoly n R cmp) : MvPoly n R cmp :=
  if p.terms.size = 0 ∨ q.terms.size = 0 then ofTerms (DenseMul.products p q)
  else
    match loop p q (byP p q) (p.terms.size * q.terms.size) (init p q (byP p q)) #[] none with
    | none => ofTerms (DenseMul.products p q)
    | some out =>
        let l := out.toList.reverse
        if h : chainLT cmp l = true ∧ (l.all fun t => !(t.2 == 0)) = true then ofChecked l h
        else ofTerms (DenseMul.products p q)

/-- `mulHeap` in a monad, running `tick` before each batch of `1024` products
read. Building the heap and the output, and the fallback sort, do not tick;
the worst unticked gap is about 15 ms on 5.3M products (112 × 23584 terms). -/
def mulHeapM {m : Type u → Type v} [Monad m] (tick : m PUnit) (p q : MvPoly n R cmp) :
    m (MvPoly n R cmp) :=
  if p.terms.size = 0 ∨ q.terms.size = 0 then pure (ofTerms (DenseMul.products p q))
  else do
    match ← loopM tick p q (byP p q) (p.terms.size * q.terms.size / 1024 + 1)
        (p.terms.size * q.terms.size) (init p q (byP p q)) #[] none with
    | none => pure (ofTerms (DenseMul.products p q))
    | some out =>
        let l := out.toList.reverse
        if h : chainLT cmp l = true ∧ (l.all fun t => !(t.2 == 0)) = true then
          pure (ofChecked l h)
        else pure (ofTerms (DenseMul.products p q))

theorem mulHeapM_id (p q : MvPoly n R cmp) :
    Id.run (mulHeapM (pure PUnit.unit) p q) = mulHeap p q := by
  unfold mulHeapM mulHeap
  split
  · rfl
  · simp only [Id.run_bind, loopM_id]
    rfl

/-- Heap multiplication is the canonical form of the term products. -/
theorem mulHeap_eq (p q : MvPoly n R cmp) : mulHeap p q = ofTerms (DenseMul.products p q) := by
  unfold mulHeap
  split
  · rfl
  rename_i hsz
  have hp : p.terms.size ≠ 0 := fun h => hsz (Or.inl h)
  have hq : q.terms.size ≠ 0 := fun h => hsz (Or.inr h)
  split
  · rfl
  rename_i out hloop
  dsimp only
  split
  case isFalse => rfl
  rename_i hchk
  obtain ⟨L, hL, o, g, hf, rfl⟩ := loop_spec p q (byP p q) _ _ _ _ _ (wf_init p q _) hloop
  have hinv := inv_foldL L [] #[] none o g (inv_nil p q) hf
  rw [List.nil_append] at hinv
  have hidx := hL.trans (pendingH_init p q (byP p q) hp hq)
  have hmem : ∀ k c, (k, c) ∈ (finish o g).toList.reverse ↔
      c = Terms.sumAt k (DenseMul.products p q) ∧ c ≠ 0 := by
    intro k c
    rw [List.mem_reverse, mem_finish hinv, sumAt_map, filter_eq hidx k (hinv.rows k),
      ← sumAt_map, products_eq]
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  apply termsList_inj
  rw [termsList_ofTerms]
  have hs : Terms.Sorted cmp (finish o g).toList.reverse := sorted_of_chainLT hchk.1
  apply Terms.ext hs (Terms.sorted_ofList _)
  intro k
  rw [Terms.get?_ofList]
  split
  · rename_i h0
    apply (Terms.get?_eq_none_iff hs).mpr
    intro c hc
    exact ((hmem k c).mp hc).2 (((hmem k c).mp hc).1.trans h0)
  · rename_i h0
    exact (Terms.get?_eq_some_iff hs).mpr ((hmem k _).mpr ⟨rfl, h0⟩)

end Mul

end HeapMul

end Hex.MvPoly
