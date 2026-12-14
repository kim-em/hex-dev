/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Basic

@[expose] public section

/-! Band reduction of ordered elimination.

`Native.Signature.bandPortable` reduces a band of rows together: by the pivots,
and each row by the band rows before it, through the multiples `rel` it records
lazily. `band_spec` gives its result on a valid pivot table and canonical,
nonzero band rows: each remainder is a valid entry list with no entry at a pivot
column, no entry left of its row's leading column, and a leading column that no
other remainder of the band shares; and remainder `b` minus row `b` lies in the
span of the pivots and the remainders of the band rows before `b`.

The proof tracks one linear identity per band row,
`row b = u + dense b + out b + ∑ a < b, rel b a • out a` with `u` in the pivot
span, through every column. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Std.Do

/-! Array updates. -/

theorem get!_modify {α : Type} [Inhabited α] (xs : Array α) (c : Nat) (f : α → α) (b : Nat) :
    (xs.modify c f)[b]! = if b = c ∧ c < xs.size then f xs[b]! else xs[b]! := by
  by_cases hb : b < xs.size
  · simp only [getElem!_pos (xs.modify c f) b (by simpa using hb), Array.getElem_modify,
      getElem!_pos xs b hb]
    by_cases h : b = c
    · subst h; simp [hb]
    · simp [Ne.symm h, h]
  · have hb' : ¬ b < (xs.modify c f).size := by simpa using hb
    rw [getElem!_neg (xs.modify c f) b hb', getElem!_neg xs b hb]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2) hb
    · rfl

@[simp] theorem size_modify' {α : Type} (xs : Array α) (c : Nat) (f : α → α) :
    (xs.modify c f).size = xs.size := Array.size_modify

theorem get!_set! {α : Type} [Inhabited α] (xs : Array α) (j : Nat) (x : α) (i : Nat) :
    (xs.set! j x)[i]! = if i = j ∧ j < xs.size then x else xs[i]! := by
  by_cases hi : i < xs.size
  · rw [getElem!_pos (xs.set! j x) i (by simpa using hi), getElem!_pos xs i hi]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi]
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [h, Ne.symm h]
  · rw [getElem!_neg (xs.set! j x) i (by simpa using hi), getElem!_neg xs i hi]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2) hi
    · rfl

theorem get!_replicate {α : Type} [Inhabited α] (n : Nat) (x : α) (i : Nat) (hi : i < n) :
    (Array.replicate n x)[i]! = x := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp

/-- Slot of column `c`: pivot index plus one, or zero. -/
abbrev slotAt (slot : ByteArray) (c : Nat) : Nat := read slot 4 (4 * c)

/-- The data of one band call. -/
structure Band where
  p : Nat
  columns : Nat
  pivots : Array ByteArray
  pivotVs : Array ByteArray
  slot : ByteArray
  w : Nat
  rows : Array (ByteArray × ByteArray)

/-- The pivot table seen by ordered elimination, as `stepCore` validates it:
canonical monic nonzero pivots, each registered at the slot of its leading
column, and every nonzero slot naming the pivot of its column. -/
structure Table (p w columns : Nat) (pivots pivotVs : Array ByteArray) (slot : ByteArray) : Prop where
  size : pivotVs.size = pivots.size
  slot_size : slot.size = 4 * columns
  canon : ∀ i < pivots.size, Canon p w columns pivots[i]! pivotVs[i]!
  pos : ∀ i < pivots.size, 0 < pivots[i]!.size / 4
  monic : ∀ i < pivots.size, val w pivotVs[i]! 0 = 1
  slot_lead : ∀ i < pivots.size, slotAt slot (col pivots[i]! 0) = i + 1
  lead_slot : ∀ c < columns, slotAt slot c ≤ pivots.size ∧
    (slotAt slot c ≠ 0 → col pivots[slotAt slot c - 1]! 0 = c)

namespace Band
variable (B : Band)

/-- The vectors of the pivots. -/
def pivotSet : Set (ℕ →₀ ZMod B.p) :=
  {v | ∃ i < B.pivots.size, v = packedVec B.p B.w B.pivots[i]! B.pivotVs[i]!}

/-- The pivot span. -/
def span : Submodule (ZMod B.p) (ℕ →₀ ZMod B.p) := Submodule.span (ZMod B.p) B.pivotSet

/-- The vector of band row `b`. -/
def row (b : Nat) : ℕ →₀ ZMod B.p := packedVec B.p B.w B.rows[b]!.1 B.rows[b]!.2

/-- The leading column of band row `b`. -/
def head (b : Nat) : Nat := col B.rows[b]!.1 0

/-- Hypotheses of a band call. -/
structure Pre : Prop where
  prime : B.p.Prime
  small : B.p < 2 ^ 64
  table : Table B.p B.w B.columns B.pivots B.pivotVs B.slot
  canon : ∀ b < B.rows.size, Canon B.p B.w B.columns B.rows[b]!.1 B.rows[b]!.2
  pos : ∀ b < B.rows.size, 0 < B.rows[b]!.1.size / 4

/-- A valid remainder of band row `b` below column `k`: entries at strictly
increasing free columns from the row's leading column to before `k`, with
nonzero residues. -/
structure Entries (b k : Nat) (out : Array (Nat × Nat)) : Prop where
  sorted : out.toList.Pairwise fun x y => x.1 < y.1
  head_le : ∀ x ∈ out, B.head b ≤ x.1
  lt : ∀ x ∈ out, x.1 < k
  pos : ∀ x ∈ out, 0 < x.2
  val_lt : ∀ x ∈ out, x.2 < B.p
  free : ∀ x ∈ out, slotAt B.slot x.1 = 0

/-- The remainders of band rows `a < b`. -/
def earlier (out : Array (Array (Nat × Nat))) (b : Nat) : Set (ℕ →₀ ZMod B.p) :=
  {v | ∃ a < b, v = entriesVec B.p out[a]!.toList}

/-- Array sizes and canonical cells of the band state. -/
structure Shape (dense rel : Array (Array Nat)) (e inv : Array Nat) (lead : Array Bool)
    (out : Array (Array (Nat × Nat))) : Prop where
  dense_size : dense.size = B.rows.size
  row_size : ∀ b < B.rows.size, dense[b]!.size = B.columns
  rel_size : rel.size = B.rows.size
  rel_row : ∀ b < B.rows.size, rel[b]!.size = B.rows.size
  e_size : e.size = B.rows.size
  inv_size : inv.size = B.rows.size
  lead_size : lead.size = B.rows.size
  out_size : out.size = B.rows.size
  cell : ∀ b < B.rows.size, ∀ j < B.columns, (dense[b]!)[j]! < B.p

/-- Leading entries: `lead` marks the nonempty remainders, `inv` inverts their
leading residues, and their leading columns are distinct. -/
structure Leads (inv : Array Nat) (lead : Array Bool) (out : Array (Array (Nat × Nat))) : Prop where
  marked : ∀ b < B.rows.size, (lead[b]! = true ↔ out[b]! ≠ #[])
  inverse : ∀ b < B.rows.size, out[b]! ≠ #[] → inv[b]! * (out[b]!)[0]!.2 % B.p = 1
  distinct : ∀ a < B.rows.size, ∀ b < B.rows.size, a ≠ b → out[a]! ≠ #[] → out[b]! ≠ #[] →
    (out[a]!)[0]!.1 ≠ (out[b]!)[0]!.1

/-- The linear identity of band row `b`, less a pending vector `x`. -/
def Ident (dense rel : Array (Array Nat)) (out : Array (Array (Nat × Nat))) (b : Nat)
    (x : ℕ →₀ ZMod B.p) : Prop :=
  B.row b - (denseVec B.p dense[b]! + entriesVec B.p out[b]!.toList +
    ∑ a ∈ Finset.range b, ((rel[b]!)[a]! : ZMod B.p) • entriesVec B.p out[a]!.toList - x) ∈ B.span

/-- The band state at column `k`, with the rows `b < c` already past column
`k`, and dense cells beyond `L` zero. -/
structure Cols (k c L : Nat) (dense rel : Array (Array Nat)) (e inv : Array Nat) (lead : Array Bool)
    (out : Array (Array (Nat × Nat))) : Prop where
  shape : B.Shape dense rel e inv lead out
  leads : B.Leads inv lead out
  zero : ∀ b < B.rows.size, ∀ j < B.columns, (j < k ∨ (j = k ∧ b < c) ∨ L < j ∨ j < B.head b) →
    (dense[b]!)[j]! = 0
  ident : ∀ b < B.rows.size, B.Ident dense rel out b 0
  entries : ∀ b < B.rows.size, B.Entries b k out[b]!
  multiples : ∀ b < B.rows.size, ∀ a < B.rows.size, (rel[b]!)[a]! ≠ 0 →
    a < b ∧ out[a]! ≠ #[] ∧ B.head b ≤ (out[a]!)[0]!.1 ∧ (out[a]!)[0]!.1 < k

/-- The band state within free column `k`: rows `b < c` processed, `owner` the
row whose leading column `k` is, if any, and `e` the values recorded at `k`. -/
structure Free (k c owner L : Nat) (dense rel : Array (Array Nat)) (e inv : Array Nat)
    (lead : Array Bool) (out : Array (Array (Nat × Nat))) : Prop where
  shape : B.Shape dense rel e inv lead out
  leads : B.Leads inv lead out
  zero : ∀ b < B.rows.size, ∀ j < B.columns, (j < k ∨ (j = k ∧ b < c) ∨ L < j ∨ j < B.head b) →
    (dense[b]!)[j]! = 0
  ident : ∀ b < B.rows.size, B.Ident dense rel out b
    ((if c ≤ b then ∑ a ∈ Finset.range c, ((rel[b]!)[a]! : ZMod B.p) * (e[a]! : ZMod B.p) else 0) •
      Finsupp.single k 1)
  entries : ∀ b < B.rows.size, B.Entries b (if b < c then k + 1 else k) out[b]!
  multiples : ∀ b < B.rows.size, ∀ a < B.rows.size, (rel[b]!)[a]! ≠ 0 →
    a < b ∧ out[a]! ≠ #[] ∧ B.head b ≤ (out[a]!)[0]!.1 ∧ (out[a]!)[0]!.1 < (if b < c then k + 1 else k)
  recorded : ∀ a < c, e[a]! < B.p ∧ (e[a]! ≠ 0 → out[a]! ≠ #[] ∧ (out[a]!)[0]!.1 ≤ k)
  owner : (owner = B.rows.size ∧ ∀ a < c, out[a]! ≠ #[] → (out[a]!)[0]!.1 ≠ k) ∨
    (owner < c ∧ out[owner]!.size = 1 ∧ (out[owner]!)[0]!.1 = k)
  c_le : c ≤ B.rows.size

/-- The last column of band row `b`. -/
def tail (b : Nat) : Nat := col B.rows[b]!.1 (B.rows[b]!.1.size / 4 - 1)

/-- Dense rows after scattering the band rows `b < c`, with `first` and
`last` bounding their columns. -/
structure Init (c first last : Nat) (dense : Array (Array Nat)) : Prop where
  size : dense.size = B.rows.size
  row_size : ∀ b < B.rows.size, dense[b]!.size = B.columns
  cell : ∀ b < B.rows.size, ∀ j < B.columns, (dense[b]!)[j]! < B.p
  later : ∀ b < B.rows.size, c ≤ b → ∀ j : Nat, (dense[b]!)[j]! = 0
  vec : ∀ b < c, denseVec B.p dense[b]! = B.row b
  outside : ∀ b < c, ∀ j : Nat, (j < B.head b ∨ B.tail b < j) → (dense[b]!)[j]! = 0
  first_le : first ≤ B.columns
  bounds : ∀ b < c, first ≤ B.head b ∧ B.tail b ≤ last

/-- The partial pivot vector: its entries before `i`. -/
def pre (s i : Nat) : ℕ →₀ ZMod B.p :=
  ∑ i' ∈ Finset.range i, Finsupp.single (col B.pivots[s - 1]! i') (val B.w B.pivotVs[s - 1]! i' : ZMod B.p)

/-- The band state while row `c` subtracts `v` times pivot `s - 1`, its
entries before `i` applied. -/
structure Tail (k c L s v i : Nat) (dense rel : Array (Array Nat)) (e inv : Array Nat)
    (lead : Array Bool) (out : Array (Array (Nat × Nat))) : Prop where
  c_lt : c < B.rows.size
  k_lt : k < B.columns
  slot : slotAt B.slot k = s
  s_ne : s ≠ 0
  v_lt : v < B.p
  head_le : B.head c ≤ k
  L_ge : col B.pivots[s - 1]! (B.pivots[s - 1]!.size / 4 - 1) ≤ L
  i_pos : 1 ≤ i
  shape : B.Shape dense rel e inv lead out
  leads : B.Leads inv lead out
  zero : ∀ b < B.rows.size, ∀ j < B.columns,
    (j < k ∨ (j = k ∧ b ≤ c) ∨ L < j ∨ j < B.head b) → (dense[b]!)[j]! = 0
  ident : ∀ b < B.rows.size, b ≠ c → B.Ident dense rel out b 0
  ident_row : B.Ident dense rel out c (-((v : ZMod B.p) • B.pre s i))
  entries : ∀ b < B.rows.size, B.Entries b k out[b]!
  multiples : ∀ b < B.rows.size, ∀ a < B.rows.size, (rel[b]!)[a]! ≠ 0 →
    a < b ∧ out[a]! ≠ #[] ∧ B.head b ≤ (out[a]!)[0]!.1 ∧ (out[a]!)[0]!.1 < k

/-- Dense rows while row `c` is scattered, its entries before `i` written, from
the dense rows `d0`. -/
structure Fill (c i : Nat) (d0 dense : Array (Array Nat)) : Prop where
  size : dense.size = d0.size
  row_size : ∀ b < dense.size, dense[b]!.size = d0[b]!.size
  other : ∀ b, b ≠ c → dense[b]! = d0[b]!
  i_le : i ≤ B.rows[c]!.1.size / 4
  vec : denseVec B.p dense[c]! = ∑ i' ∈ Finset.range i,
    Finsupp.single (col B.rows[c]!.1 i') (val B.w B.rows[c]!.2 i' : ZMod B.p)
  cell : ∀ j : Nat, (∀ i' < i, col B.rows[c]!.1 i' ≠ j) → (dense[c]!)[j]! = (d0[c]!)[j]!
  written : ∀ i' < i, (dense[c]!)[col B.rows[c]!.1 i']! = val B.w B.rows[c]!.2 i'

/-- The result of a band call. -/
structure Result (out : Array (Array (Nat × Nat))) : Prop where
  size : out.size = B.rows.size
  entries : ∀ b < B.rows.size, B.Entries b B.columns out[b]!
  distinct : ∀ a < B.rows.size, ∀ b < B.rows.size, a ≠ b → out[a]! ≠ #[] → out[b]! ≠ #[] →
    (out[a]!)[0]!.1 ≠ (out[b]!)[0]!.1
  span : ∀ b < B.rows.size, entriesVec B.p out[b]!.toList - B.row b ∈
    Submodule.span (ZMod B.p) (B.pivotSet ∪ B.earlier out b)

end Band

end HexGroebnerTheory.Refines.Ordered
