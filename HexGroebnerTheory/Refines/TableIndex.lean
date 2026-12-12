/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.MonomialIndex
public import HexGroebnerTheory.Refines.TableBytes
import all HexGroebner.MonomialIndex
import all HexGroebner.Packed
import all HexGroebner.Native

public section

/-! Correctness of the packed monomial hash index.

`IndexValid index count hash` says that the bucket heads and collision links
encode, for every bucket, the chain of all identifiers below `count` whose
hash selects that bucket, in decreasing order: a head stores the largest such
identifier plus one, and the link of an identifier stores the next smaller
identifier of its bucket plus one (zero ends a chain). `MonomialIndex.insert`
preserves this, including when it grows the bucket array and rehashes every
identifier. Consequently a chain walk from `index.head h` visits every
identifier whose bucket is that of `h`. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- The bucket selected by a hash in a power-of-two bucket array. -/
def bucket (hash : UInt64) (capacity : Nat) : Nat := MonomialIndex.slot hash capacity

theorem bucket_lt (hash : UInt64) {capacity : Nat} (h : 0 < capacity) :
    bucket hash capacity < capacity := by
  unfold bucket MonomialIndex.slot
  rw [UInt64.toNat_and]
  have := Nat.and_le_right (n := (MonomialIndex.mix hash).toNat) (m := (capacity - 1).toUInt64.toNat)
  have : (capacity - 1).toUInt64.toNat ≤ capacity - 1 := by
    simp only [Nat.toUInt64]; exact Nat.mod_le _ _
  omega

/-- `top p k` is one more than the largest `j < k` with `p j`, or zero if
there is none: the encoding of a chain entry. -/
def top (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if p k then k + 1 else top p k

theorem top_le (p : Nat → Bool) (k : Nat) : top p k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => unfold top; split <;> omega

theorem top_zero {p : Nat → Bool} {k : Nat} (h : top p k = 0) : ∀ j < k, p j = false := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    unfold top at h
    split at h
    · omega
    · rename_i hk
      intro j hj
      by_cases e : j = k
      · subst e; simpa using hk
      · exact ih h j (by omega)

theorem top_succ {p : Nat → Bool} {k j : Nat} (h : top p k = j + 1) :
    j < k ∧ p j = true ∧ ∀ i, j < i → i < k → p i = false := by
  induction k with
  | zero => simp [top] at h
  | succ k ih =>
    unfold top at h
    split at h
    · rename_i hk
      have : j = k := by omega
      subst this
      exact ⟨by omega, hk, fun i h1 h2 => by omega⟩
    · rename_i hk
      obtain ⟨a, b, c⟩ := ih h
      refine ⟨by omega, b, fun i h1 h2 => ?_⟩
      by_cases e : i = k
      · subst e; simpa using hk
      · exact c i h1 (by omega)

theorem lt_top {p : Nat → Bool} {k j : Nat} (hj : j < k) (hp : p j = true) : j < top p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold top
    split
    · omega
    · rename_i hk
      have : j ≠ k := fun e => by subst e; simp_all
      have := ih (by omega)
      omega

theorem top_congr {p q : Nat → Bool} {k : Nat} (h : ∀ j < k, p j = q j) : top p k = top q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [top, h k (by omega), ih (fun j hj => h j (by omega))]

/-- Bucket heads and links of `count` identifiers, without capacity policy. -/
structure Chains (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop where
  heads : index.heads.size = 4 * index.capacity
  links : index.links.size = 4 * count
  head : ∀ s < index.capacity, (Packed.read .u32 index.heads s).toNat =
    top (fun j => bucket (hash j) index.capacity == s) count
  next : ∀ id < count, (Packed.read .u32 index.links id).toNat =
    top (fun j => bucket (hash j) index.capacity == bucket (hash id) index.capacity) id

/-- The full index invariant: chains plus the packed shape policy checked by
`MonomialIndex.shape` (an empty index for no identifiers, otherwise a
power-of-two bucket array at least twice the identifier count). -/
structure IndexValid (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop
    extends Chains index count hash where
  empty : count = 0 → index.capacity = 0
  capacity : 0 < count → 2 * count ≤ index.capacity ∧ index.capacity.isPowerOfTwo

theorem Chains.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : Chains index count hash) (e : ∀ j < count, hash j = hash' j) : Chains index count hash' where
  heads := h.heads
  links := h.links
  head s hs := by
    rw [h.head s hs]; exact top_congr fun j hj => by rw [e j hj]
  next id hid := by
    rw [h.next id hid, e id hid]; exact top_congr fun j hj => by rw [e j (by omega)]

theorem IndexValid.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : IndexValid index count hash) (e : ∀ j < count, hash j = hash' j) :
    IndexValid index count hash' :=
  { h.toChains.congr e with empty := h.empty, capacity := h.capacity }

theorem IndexValid.shape {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) : index.shape count = true := by
  unfold MonomialIndex.shape
  have hh := h.heads
  have hl := h.links
  simp only [MonomialIndex.capacity] at *
  by_cases c : count = 0
  · have := h.empty c
    simp [c, MonomialIndex.capacity] at *
    exact ⟨⟨by omega, hl⟩, this⟩
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    have := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr h2
    simp [c, MonomialIndex.capacity] at *
    omega

/-- The empty index is valid for no identifiers. -/
theorem IndexValid.empty' (hash : Nat → UInt64) : IndexValid {} 0 hash where
  heads := rfl
  links := rfl
  head s hs := by simp [MonomialIndex.capacity] at hs
  next id hid := by omega
  empty _ := rfl
  capacity h := by omega

/-- A chain walk starts at the largest identifier of the bucket. -/
theorem IndexValid.head_eq {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) (key : UInt64) :
    index.head key = top (fun j => bucket (hash j) index.capacity == bucket key index.capacity) count := by
  unfold MonomialIndex.head
  by_cases c : index.capacity = 0
  · have : count = 0 := by
      by_cases c' : count = 0
      · exact c'
      · have := (h.capacity (by omega)).1; omega
    subst this
    simp [c, top]
  · simp only [c, beq_iff_eq, ite_false]
    exact h.head _ (bucket_lt key (by omega))

/-- Following a link moves to the next smaller identifier of the same bucket. -/
theorem Chains.next_eq {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Chains index count hash) {id : Nat} (hid : id < count) :
    index.next id = top (fun j => bucket (hash j) index.capacity == bucket (hash id) index.capacity) id :=
  h.next id hid


private theorem setHead_eq (heads : ByteArray) (key : UInt64) (id : Nat) :
    MonomialIndex.setHead heads key id = [0, 1, 2, 3].foldl (fun b a =>
      b.set! (4 * bucket key (heads.size / 4) + a) (((id + 1).toUInt64 >>> (8 * a).toUInt64).toUInt8))
      heads := by
  unfold MonomialIndex.setHead
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure]
  rfl

@[simp] private theorem size_setHead (heads : ByteArray) (key : UInt64) (id : Nat) :
    (MonomialIndex.setHead heads key id).size = heads.size := by
  rw [setHead_eq]; simp only [List.foldl, ByteArray.size_set!]

private theorem read_setHead (heads : ByteArray) (key : UInt64) (id s : Nat) (hs : 4 * s + 4 ≤ heads.size) :
    Native.read (MonomialIndex.setHead heads key id) 4 (4 * s) =
      if s = bucket key (heads.size / 4) then (id + 1) % 4294967296 else Native.read heads 4 (4 * s) := by
  rw [setHead_eq]
  split
  · rename_i e
    rw [← e, Bytes.read_set4 _ _ _ hs, Bytes.word_bytes]
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide)]
  · simp only [List.foldl]
    rw [Bytes.read_set _ _ _ (by omega), Bytes.read_set _ _ _ (by omega),
      Bytes.read_set _ _ _ (by omega), Bytes.read_set _ _ _ (by omega)]


theorem Chains.head_eq {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Chains index count hash) (cap : 0 < index.capacity) (key : UInt64) :
    index.head key = top (fun j => bucket (hash j) index.capacity == bucket key index.capacity) count := by
  unfold MonomialIndex.head
  have : (index.capacity == 0) = false := by simp; omega
  rw [this, ite_eq_right (by simp)]
  exact h.head _ (bucket_lt key cap)

private theorem Chains.push {heads links : ByteArray} {k : Nat} {hash : Nat → UInt64}
    (h : Chains ⟨heads, links⟩ k hash) (hk : k + 1 < 4294967296) (cap : 0 < heads.size / 4) :
    Chains ⟨MonomialIndex.setHead heads (hash k) k,
      Packed.push .u32 links (MonomialIndex.head ⟨heads, links⟩ (hash k)).toUInt64⟩ (k + 1) hash := by
  have hh := h.heads
  have hl := h.links
  simp only [MonomialIndex.capacity] at hh hl
  have cap' : (MonomialIndex.setHead heads (hash k) k).size / 4 = heads.size / 4 := by
    rw [size_setHead]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MonomialIndex.capacity, size_setHead]; exact hh
  · simp only [Bytes.size_push, Width.bytes]; omega
  · intro s hs
    simp only [MonomialIndex.capacity, cap'] at hs ⊢
    rw [Bytes.toNat_read, Width.bytes, Nat.mul_comm s 4, read_setHead _ _ _ _ (by omega)]
    have hold := h.head s hs
    simp only [MonomialIndex.capacity] at hold
    rw [Bytes.toNat_read, Width.bytes, Nat.mul_comm s 4] at hold
    split
    · rename_i e
      subst e
      simp only [top, beq_self_eq_true, ite_true]
      omega
    · rename_i e
      rw [hold]
      simp only [top]
      rw [ite_eq_right (by simpa using fun e' => e e'.symm)]
  · intro id hid
    simp only [MonomialIndex.capacity, cap']
    rw [Bytes.toNat_read, Width.bytes]
    by_cases e : id < k
    · rw [Bytes.read_push_old _ _ _ (by omega)]
      have := h.next id e
      simp only [MonomialIndex.capacity] at this
      rw [Bytes.toNat_read, Width.bytes] at this
      exact this
    · have : id = k := by omega
      subst this
      rw [show id * 4 = links.size by omega]
      have := Bytes.read_push_new .u32 links (MonomialIndex.head ⟨heads, links⟩ (hash id)).toUInt64
      simp only [Width.bytes] at this
      rw [this, h.head_eq (by simpa [MonomialIndex.capacity] using cap) (hash id)]
      simp only [MonomialIndex.capacity]
      have := top_le (fun j => bucket (hash j) (heads.size / 4) == bucket (hash id) (heads.size / 4)) id
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide)]
      exact Nat.mod_eq_of_lt (by omega)


private theorem zeros_spec (l : List Nat) (d : ByteArray) (hd : ∀ i : Nat, d[i]! = 0) :
    (l.foldl (fun b _ => b.push 0) d).size = d.size + l.length ∧
      ∀ i : Nat, (l.foldl (fun b _ => b.push 0) d)[i]! = 0 := by
  induction l generalizing d with
  | nil => exact ⟨rfl, hd⟩
  | cons a l ih =>
    simp only [List.foldl]
    obtain ⟨h1, h2⟩ := ih (d.push 0) (fun i => by rw [ByteArray.getElem!_push]; split <;> simp [hd])
    refine ⟨?_, h2⟩
    rw [h1, ByteArray.size_push, List.length_cons]; omega

private theorem rebuild_spec (heads : ByteArray) (cap : Nat) (hcap : 0 < cap)
    (hs : heads.size = 4 * cap) (hz : ∀ i : Nat, heads[i]! = 0) (links : ByteArray) (hl : links.size = 0)
    (hashAt : Nat → UInt64) (k : Nat) (hk : k < 4294967296) :
    let r := (List.range' 0 k).foldl (fun b a =>
      { heads := MonomialIndex.setHead b.heads (hashAt a) a,
        links := Packed.push Width.u32 b.links (b.head (hashAt a)).toUInt64 })
      ({ heads := heads, links := links } : MonomialIndex)
    Chains r k hashAt ∧ r.heads.size = 4 * cap := by
  induction k with
  | zero =>
    refine ⟨⟨by simp [MonomialIndex.capacity, hs], hl, ?_, fun id hid => by omega⟩, hs⟩
    intro s hsc
    simp only [List.range'_zero, List.foldl, top]
    rw [Bytes.toNat_read]
    have : ∀ k off, Native.read heads k off = 0 := by
      intro k; induction k with
      | zero => intro; rfl
      | succ k ih => intro off; simp [Native.read, hz, ih]
    exact this _ _
  | succ k ih =>
    intro r
    simp only [r]
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl, Nat.zero_add]
    obtain ⟨ih, ihs⟩ := ih (by omega)
    generalize List.foldl _ _ (List.range' 0 k) = r at ih ihs ⊢
    exact ⟨Chains.push (heads := r.heads) (links := r.links) ih (by omega) (by omega),
      by rw [size_setHead]; exact ihs⟩

private theorem grownCapacity_spec {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) :
    0 < index.grownCapacity count ∧ 2 * (count + 1) ≤ index.grownCapacity count ∧
      (index.grownCapacity count).isPowerOfTwo := by
  unfold MonomialIndex.grownCapacity
  by_cases c : count = 0
  · subst c
    have := h.empty rfl
    rw [this]
    decide
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    split
    · refine ⟨by omega, by omega, ?_⟩
      by_cases m : 16 ≤ index.capacity * 2
      · rw [Nat.max_eq_right m]; exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo h2
      · rw [Nat.max_eq_left (by omega)]; decide
    · exact ⟨by omega, by omega, h2⟩

/-- Inserting the next identifier keeps the index valid, whether or not the
bucket array grows. `hashAt` is the hash accessor of the old arena, which
rehashing reads for every existing identifier. -/
theorem IndexValid.insert {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) (hc : count + 1 < 4294967296)
    (key : UInt64) (hashAt : Nat → UInt64) (e : ∀ j < count, hashAt j = hash j)
    (hk : hash count = key) :
    IndexValid (index.insert count key hashAt) (count + 1) hash := by
  obtain ⟨g1, g2, g3⟩ := grownCapacity_spec h
  unfold MonomialIndex.insert
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize index.grownCapacity count = cap at g1 g2 g3 ⊢
  have e0 : ∀ c, (ByteArray.emptyWithCapacity c).size = 0 := fun _ => rfl
  split
  · obtain ⟨zs, zz⟩ := zeros_spec (List.range' 0 (cap * 4)) (ByteArray.emptyWithCapacity (cap * 4))
      (fun i => getElem!_neg _ _ (by rw [e0]; omega))
    obtain ⟨hr, hrs⟩ := rebuild_spec _ cap g1 (by rw [zs, e0, List.length_range']; omega)
      zz _ (e0 _) hashAt count (by omega)
    generalize List.foldl _ _ (List.range' 0 count) = r at hr hrs
    have hr := hr.congr e
    have p := Chains.push (heads := r.heads) (links := r.links) hr hc (by omega)
    rw [hk] at p
    have hcap : (MonomialIndex.setHead r.heads key count).size / 4 = cap := by
      rw [size_setHead]; omega
    change IndexValid ⟨_, _⟩ _ _
    exact { p with
      empty := fun h => by omega
      capacity := fun _ => by simp only [MonomialIndex.capacity, hcap]; exact ⟨g2, g3⟩ }
  · rename_i hne
    have eq : cap = index.capacity := by simpa using hne
    subst eq
    have p := Chains.push (heads := index.heads) (links := index.links) h.toChains hc
      (by simp only [MonomialIndex.capacity] at g1; omega)
    rw [hk] at p
    have hcap : (MonomialIndex.setHead index.heads key count).size / 4 = index.capacity := by
      rw [size_setHead]; rfl
    change IndexValid ⟨_, _⟩ _ _
    exact { p with
      empty := fun h => by omega
      capacity := fun _ => by simp only [MonomialIndex.capacity, hcap]; exact ⟨g2, g3⟩ }

end HexGroebnerTheory.Refines.Index
