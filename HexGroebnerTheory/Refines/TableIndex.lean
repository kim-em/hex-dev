/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.MonomialIndex
public import HexGroebnerTheory.Refines.TableBytes
public import Mathlib.Data.Finset.Card
import all HexGroebner.MonomialIndex
import all HexGroebner.Packed
import all HexGroebner.Native

public section

/-! Correctness of the packed open-addressed monomial hash index.

`IndexValid index count hash` says that the eight-byte buckets store every
identifier below `count` (plus one; zero marks an empty bucket) somewhere on
the linear probe sequence of its hash, with no empty bucket before it, beside
the low 32 bits of its hash. Entries are at most `count`, occupied buckets
hold pairwise distinct identifiers, and the capacity policy of
`MonomialIndex.shape` holds (an empty index for no identifiers, otherwise a
power-of-two bucket array at least twice the identifier count).
`MonomialIndex.insert` preserves this, including when it grows the bucket
array and rehashes every identifier. Consequently a probe walk from the home
bucket of a key visits every identifier of that key's hash before reaching an
empty bucket. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- The home bucket of a hash in a power-of-two bucket array. -/
def bucket (hash : UInt64) (capacity : Nat) : Nat :=
  (MonomialIndex.mix hash &&& (capacity - 1).toUInt64).toNat

theorem bucket_lt (hash : UInt64) {capacity : Nat} (h : 0 < capacity) :
    bucket hash capacity < capacity := by
  unfold bucket
  rw [UInt64.toNat_and]
  have := Nat.and_le_right (n := (MonomialIndex.mix hash).toNat) (m := (capacity - 1).toUInt64.toNat)
  have : (capacity - 1).toUInt64.toNat ≤ capacity - 1 := by
    simp only [Nat.toUInt64]; exact Nat.mod_le _ _
  omega

/-- The executable home-bucket computation matches `bucket`. -/
theorem slot_eq (index : MonomialIndex) (hash : UInt64) :
    index.slot hash = bucket hash index.capacity := by
  unfold MonomialIndex.slot bucket
  split
  · rename_i h
    have e : index.capacity = 0 := by simpa using h
    rw [e]
    simp [Nat.toUInt64]
  · rfl

/-- The `t`-th probe position of a hash. -/
def pos (hash : UInt64) (capacity t : Nat) : Nat := (bucket hash capacity + t) % capacity

theorem pos_lt (hash : UInt64) {capacity : Nat} (h : 0 < capacity) (t : Nat) :
    pos hash capacity t < capacity := Nat.mod_lt _ h

theorem pos_zero (hash : UInt64) {capacity : Nat} (h : 0 < capacity) :
    pos hash capacity 0 = bucket hash capacity := by
  unfold pos; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (bucket_lt hash h)

/-- Advancing the executable cursor steps along the probe sequence. -/
theorem pos_succ (hash : UInt64) {capacity : Nat} (h : ∃ k, capacity = 2 ^ k) (t : Nat) :
    (pos hash capacity t + 1) &&& (capacity - 1) = pos hash capacity (t + 1) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold pos
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Every bucket lies on every key's probe sequence within `capacity` steps. -/
theorem pos_surjective (hash : UInt64) {capacity : Nat} (h : 0 < capacity) {b : Nat}
    (hb : b < capacity) : ∃ t < capacity, pos hash capacity t = b := by
  have hs := bucket_lt hash h
  refine ⟨(capacity + b - bucket hash capacity) % capacity, Nat.mod_lt _ h, ?_⟩
  unfold pos
  rw [Nat.add_mod (bucket hash capacity), Nat.mod_mod_of_dvd _ (Nat.dvd_refl capacity),
    ← Nat.add_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hb]

theorem pos_congr {capacity : Nat} {h h' : UInt64}
    (e : bucket h capacity = bucket h' capacity) (t : Nat) :
    pos h capacity t = pos h' capacity t := by
  unfold pos; rw [e]

/-! Packed bucket reads. -/

theorem entry_eq_read (index : MonomialIndex) (b : Nat) :
    index.entry b = Native.read index 4 (b * 8) := by
  unfold MonomialIndex.entry
  rw [Raw.toNat_read]
  simp only [Width.bytes]
  rw [show 2 * b * 4 = b * 8 by omega]

theorem fingerprint_toNat (index : MonomialIndex) (b : Nat) :
    (index.fingerprint b).toNat = Native.read index 4 (b * 8 + 4) := by
  unfold MonomialIndex.fingerprint
  rw [Raw.toNat_read]
  simp only [Width.bytes]
  rw [show (2 * b + 1) * 4 = b * 8 + 4 by omega]

private theorem size_write (d : ByteArray) (k off v : Nat) :
    (Native.write d k off v).size = d.size := by
  induction k generalizing d off v with
  | zero => rfl
  | succ k ih => simp only [Native.write]; rw [ih, ByteArray.size_set!]

@[simp] private theorem size_store (buckets : ByteArray) (bk id : Nat) (h : UInt64) :
    (MonomialIndex.store buckets bk id h).size = buckets.size := by
  unfold MonomialIndex.store
  rw [size_write, size_write]

private theorem print_lt (h : UInt64) : (h &&& 4294967295).toNat < 4294967296 := by
  rw [UInt64.toNat_and]
  have h2 : (4294967295 : UInt64).toNat = 4294967295 := rfl
  have h3 := Nat.and_le_right (n := h.toNat) (m := (4294967295 : UInt64).toNat)
  rw [h2] at h3 ⊢
  omega

private theorem store_def (buckets : ByteArray) (bk id : Nat) (h : UInt64) :
    MonomialIndex.store buckets bk id h =
      Native.write (Native.write buckets 4 (bk * 8) (id + 1)) 4 (bk * 8 + 4)
        (h &&& 4294967295).toNat := by
  unfold MonomialIndex.store
  rw [show 8 * bk = bk * 8 by omega]

private theorem entry_store_self (buckets : ByteArray) (bk id : Nat) (h : UInt64)
    (hsz : bk * 8 + 8 ≤ buckets.size) (hid : id + 1 < 4294967296) :
    MonomialIndex.entry (MonomialIndex.store buckets bk id h) bk = id + 1 := by
  rw [entry_eq_read, store_def]
  rw [Raw.read_write_other _ _ _ _ _ _ (Or.inr (Nat.le_refl _)),
    Raw.read_write_same _ _ _ _ (by omega)]
  exact Nat.mod_eq_of_lt (by simpa using hid)

private theorem fingerprint_store_self (buckets : ByteArray) (bk id : Nat) (h : UInt64)
    (hsz : bk * 8 + 8 ≤ buckets.size) :
    (MonomialIndex.fingerprint (MonomialIndex.store buckets bk id h) bk).toNat =
      (h &&& 4294967295).toNat := by
  rw [fingerprint_toNat, store_def]
  rw [Raw.read_write_same _ _ _ _ (by rw [size_write]; omega)]
  exact Nat.mod_eq_of_lt (by simpa using print_lt h)

private theorem entry_store_other (buckets : ByteArray) (bk id : Nat) (h : UInt64)
    {b : Nat} (hne : b ≠ bk) :
    MonomialIndex.entry (MonomialIndex.store buckets bk id h) b =
      MonomialIndex.entry buckets b := by
  rw [entry_eq_read, entry_eq_read, store_def]
  rcases Nat.lt_or_ge b bk with hb | hb
  · rw [Raw.read_write_other _ _ _ _ _ _ (Or.inr (by omega)),
      Raw.read_write_other _ _ _ _ _ _ (Or.inr (by omega))]
  · rw [Raw.read_write_other _ _ _ _ _ _ (Or.inl (by omega)),
      Raw.read_write_other _ _ _ _ _ _ (Or.inl (by omega))]

private theorem fingerprint_store_other (buckets : ByteArray) (bk id : Nat) (h : UInt64)
    {b : Nat} (hne : b ≠ bk) :
    MonomialIndex.fingerprint (MonomialIndex.store buckets bk id h) b =
      MonomialIndex.fingerprint buckets b := by
  apply UInt64.toNat_inj.mp
  rw [fingerprint_toNat, fingerprint_toNat, store_def]
  apply Raw.read_congr
  intro i h1 h2
  rcases Nat.lt_or_ge b bk with hb | hb
  · rw [Raw.getElem!_write _ _ _ _ _ (by omega), Raw.getElem!_write _ _ _ _ _ (by omega)]
  · rw [Raw.getElem!_write _ _ _ _ _ (by omega), Raw.getElem!_write _ _ _ _ _ (by omega)]

/-! The index invariant. -/

/-- Bucket contents of `count` identifiers, without the capacity policy. Every
occupied bucket stores an identifier below `count` (plus one) beside the low
32 bits of its hash, occupied buckets are pairwise distinct, and every
identifier is reachable: it is stored on the probe sequence of its hash with
no empty bucket before it. -/
structure Stored (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop where
  aligned : index.size % 8 = 0
  entry_le : ∀ b < index.capacity, index.entry b ≤ count
  inj : ∀ b < index.capacity, ∀ b' < index.capacity,
    index.entry b ≠ 0 → index.entry b = index.entry b' → b = b'
  print : ∀ b < index.capacity, index.entry b ≠ 0 →
    index.fingerprint b = hash (index.entry b - 1) &&& 4294967295
  find : ∀ id < count, ∃ t < index.capacity,
    index.entry (pos (hash id) index.capacity t) = id + 1 ∧
    ∀ s < t, index.entry (pos (hash id) index.capacity s) ≠ 0

/-- The full index invariant: stored buckets plus the packed shape policy
checked by `MonomialIndex.shape` (an empty index for no identifiers, otherwise
a power-of-two bucket array at least twice the identifier count), and the
growth bound of `MonomialIndex.grownCapacity`, which keeps every bucket
position representable as a machine word. -/
structure IndexValid (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop
    extends Stored index count hash where
  empty : count = 0 → index.capacity = 0
  capacity : 0 < count → 2 * count ≤ index.capacity ∧ ∃ k, index.capacity = 2 ^ k
  bound : index.capacity ≤ max 16 (4 * count)

theorem Stored.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : Stored index count hash) (e : ∀ j < count, hash j = hash' j) :
    Stored index count hash' where
  aligned := h.aligned
  entry_le := h.entry_le
  inj := h.inj
  print b hb hz := by
    have hle := h.entry_le b hb
    rw [h.print b hb hz, e _ (by omega)]
  find id hid := by
    obtain ⟨t, ht, he, ho⟩ := h.find id hid
    exact ⟨t, ht, by rw [← e id hid]; exact ⟨he, ho⟩⟩

theorem IndexValid.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : IndexValid index count hash) (e : ∀ j < count, hash j = hash' j) :
    IndexValid index count hash' :=
  { h.toStored.congr e with empty := h.empty, capacity := h.capacity, bound := h.bound }

theorem IndexValid.shape {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) : index.shape count = true := by
  unfold MonomialIndex.shape
  have ha := h.aligned
  by_cases c : count = 0
  · have := h.empty c
    simp [c, this, ha]
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    obtain ⟨k, hk⟩ := h2
    have hz : index.capacity &&& (index.capacity - 1) = 0 := by
      rw [hk, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
    simp [c, ha, hz]
    omega

/-- The empty index is valid for no identifiers. -/
theorem IndexValid.empty' (hash : Nat → UInt64) : IndexValid {} 0 hash where
  aligned := rfl
  entry_le b hb := by simp [MonomialIndex.capacity] at hb
  inj b hb := by simp [MonomialIndex.capacity] at hb
  print b hb := by simp [MonomialIndex.capacity] at hb
  find id hid := by omega
  empty _ := rfl
  capacity h := by omega
  bound := by simp [MonomialIndex.capacity]

/-- Pigeonhole: nonzero values bounded by `k`, pairwise distinct across `cap`
positions, force `cap ≤ k`. -/
private theorem pigeonhole {cap k : Nat} (f : Nat → Nat)
    (hne : ∀ b < cap, f b ≠ 0) (hle : ∀ b < cap, f b ≤ k)
    (hinj : ∀ b < cap, ∀ b' < cap, f b ≠ 0 → f b = f b' → b = b') : cap ≤ k := by
  have := Finset.card_le_card_of_injOn (s := Finset.range cap) (t := Finset.range k)
    (fun b => f b - 1)
    (fun b hb => by
      simp only [Finset.coe_range, Set.mem_Iio] at hb ⊢
      show f b - 1 < k
      have := hne b hb; have := hle b hb; omega)
    (fun a ha b hb e => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have e' : f a - 1 = f b - 1 := e
      have h1 := hne a ha; have h2 := hne b hb
      have h3 : f a = f b := by omega
      exact hinj a ha b hb h1 h3)
  simpa using this

/-- A stored index with spare capacity has an empty bucket on every probe path. -/
theorem Stored.exists_empty {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Stored index count hash) (hlt : count < index.capacity) (key : UInt64) :
    ∃ t < index.capacity, index.entry (pos key index.capacity t) = 0 := by
  by_contra hc
  push Not at hc
  have hall : ∀ b < index.capacity, index.entry b ≠ 0 := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := pos_surjective key (by omega) hb
    exact hc t ht
  have := pigeonhole (fun b => index.entry b) hall h.entry_le h.inj
  omega

/-! The executable probe. -/

private theorem probeFrom_spec {buckets : ByteArray} (hpow : ∃ k, buckets.size / 8 = 2 ^ k)
    (key : UInt64) (fuel t : Nat)
    (hempty : ∃ u, t ≤ u ∧ u < t + fuel ∧
      MonomialIndex.entry buckets (pos key (buckets.size / 8) u) = 0) :
    ∃ u, t ≤ u ∧ u < t + fuel ∧
      MonomialIndex.probeFrom buckets (pos key (buckets.size / 8) t) fuel =
        pos key (buckets.size / 8) u ∧
      MonomialIndex.entry buckets (pos key (buckets.size / 8) u) = 0 ∧
      ∀ s, t ≤ s → s < u → MonomialIndex.entry buckets (pos key (buckets.size / 8) s) ≠ 0 := by
  induction fuel generalizing t with
  | zero =>
    obtain ⟨u, h1, h2, -⟩ := hempty
    omega
  | succ fuel ih =>
    unfold MonomialIndex.probeFrom
    by_cases hz : MonomialIndex.entry buckets (pos key (buckets.size / 8) t) = 0
    · have hr : Packed.read .u32 buckets (2 * pos key (buckets.size / 8) t) = 0 := by
        apply UInt64.toNat_inj.mp
        simpa [MonomialIndex.entry] using hz
      simp only [hr, beq_self_eq_true, ite_true]
      exact ⟨t, Nat.le_refl _, by omega, rfl, hz, fun s h1 h2 => by omega⟩
    · have hr : (Packed.read .u32 buckets (2 * pos key (buckets.size / 8) t) == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        exact hz (by simp [MonomialIndex.entry, e])
      simp only [hr, Bool.false_eq_true, ite_false]
      rw [pos_succ key hpow t]
      obtain ⟨u, h1, h2, h3⟩ := hempty
      have hu : t + 1 ≤ u := by
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact absurd (e ▸ h3) hz
        · omega
      obtain ⟨u', g1, g2, g3, g4, g5⟩ := ih (t + 1) ⟨u, hu, by omega, h3⟩
      refine ⟨u', by omega, by omega, g3, g4, fun s hs1 hs2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hs1 with e | e
      · exact e ▸ hz
      · exact g5 s (by omega) hs2

/-- The executable probe returns the first empty bucket of the probe sequence,
provided one exists. -/
private theorem probe_spec {buckets : ByteArray} (hpow : ∃ k, buckets.size / 8 = 2 ^ k)
    (hcap : 0 < buckets.size / 8) (key : UInt64)
    (hempty : ∃ u < buckets.size / 8,
      MonomialIndex.entry buckets (pos key (buckets.size / 8) u) = 0) :
    ∃ u < buckets.size / 8,
      MonomialIndex.probe buckets key = pos key (buckets.size / 8) u ∧
      MonomialIndex.entry buckets (pos key (buckets.size / 8) u) = 0 ∧
      ∀ s < u, MonomialIndex.entry buckets (pos key (buckets.size / 8) s) ≠ 0 := by
  obtain ⟨u, h1, h2⟩ := hempty
  unfold MonomialIndex.probe
  have hstart : (MonomialIndex.mix key &&& (buckets.size / 8 - 1).toUInt64).toNat =
      pos key (buckets.size / 8) 0 := by
    rw [pos_zero key hcap]
    rfl
  rw [hstart]
  obtain ⟨u', g1, g2, g3, g4, g5⟩ := probeFrom_spec hpow key (buckets.size / 8) 0
    ⟨u, Nat.zero_le _, by omega, h2⟩
  exact ⟨u', by omega, g3, g4, fun s hs => g5 s (Nat.zero_le _) hs⟩

/-- Storing the next identifier at the probed bucket preserves the stored
invariant. `key` is its hash. -/
private theorem Stored.store {buckets : ByteArray} {count : Nat} {hash : Nat → UInt64}
    (h : Stored buckets count hash) (hpow : ∃ k, buckets.size / 8 = 2 ^ k)
    (hlt : count < buckets.size / 8) (hc : count + 1 < 4294967296) {key : UInt64}
    (hk : hash count = key) :
    Stored (MonomialIndex.store buckets (MonomialIndex.probe buckets key) count key)
      (count + 1) hash := by
  have hcap : (0 : Nat) < buckets.size / 8 := by omega
  have hcb : MonomialIndex.capacity buckets = buckets.size / 8 := rfl
  have hemp := h.exists_empty (by rw [hcb]; exact hlt) key
  simp only [hcb] at hemp
  obtain ⟨u, hu, hpe, hze, hocc⟩ := probe_spec hpow hcap key hemp
  set bk := MonomialIndex.probe buckets key with hbk
  have hbklt : bk < buckets.size / 8 := by rw [hpe]; exact pos_lt key hcap u
  have hsz : bk * 8 + 8 ≤ buckets.size := by
    have ha := h.aligned
    omega
  have hcap' : MonomialIndex.capacity (MonomialIndex.store buckets bk count key) =
      buckets.size / 8 := by
    unfold MonomialIndex.capacity
    rw [size_store]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (MonomialIndex.store buckets bk count key).size % 8 = 0
    rw [size_store]; exact h.aligned
  · intro b hb
    rw [hcap'] at hb
    by_cases e : b = bk
    · subst e
      rw [entry_store_self _ _ _ _ hsz hc]
    · rw [entry_store_other _ _ _ _ e]
      have := h.entry_le b (by rw [hcb]; exact hb)
      omega
  · intro b hb b' hb' hz he
    rw [hcap'] at hb hb'
    by_cases e : b = bk <;> by_cases e' : b' = bk
    · subst e; subst e'; rfl
    · subst e
      rw [entry_store_self _ _ _ _ hsz hc, entry_store_other _ _ _ _ e'] at he
      have := h.entry_le b' (by rw [hcb]; exact hb')
      omega
    · subst e'
      rw [entry_store_other _ _ _ _ e, entry_store_self _ _ _ _ hsz hc] at he
      have := h.entry_le b (by rw [hcb]; exact hb)
      omega
    · rw [entry_store_other _ _ _ _ e] at hz he
      rw [entry_store_other _ _ _ _ e'] at he
      exact h.inj b (by rw [hcb]; exact hb) b' (by rw [hcb]; exact hb') hz he
  · intro b hb hz
    rw [hcap'] at hb
    by_cases e : b = bk
    · subst e
      rw [entry_store_self _ _ _ _ hsz hc]
      apply UInt64.toNat_inj.mp
      rw [fingerprint_store_self _ _ _ _ hsz, Nat.add_sub_cancel, hk]
    · rw [entry_store_other _ _ _ _ e] at hz ⊢
      rw [fingerprint_store_other _ _ _ _ e]
      exact h.print b (by rw [hcb]; exact hb) hz
  · intro id hid
    simp only [hcap']
    by_cases e : id = count
    · subst e
      refine ⟨u, hu, ?_, ?_⟩
      · rw [hk, ← hpe, entry_store_self _ _ _ _ hsz hc]
      · intro s hs
        rw [hk]
        have hne : pos key (buckets.size / 8) s ≠ bk := by
          intro e'
          exact hocc s hs (by rw [e', hpe]; exact hze)
        rw [entry_store_other _ _ _ _ hne]
        exact hocc s hs
    · obtain ⟨t, ht, he, ho⟩ := h.find id (by omega)
      rw [hcb] at ht he
      simp only [hcb] at ho
      refine ⟨t, ht, ?_, ?_⟩
      · have hne : pos (hash id) (buckets.size / 8) t ≠ bk := by
          intro e'
          rw [← hpe] at hze
          rw [e', hze] at he
          omega
        rw [entry_store_other _ _ _ _ hne]
        exact he
      · intro s hs
        have hne : pos (hash id) (buckets.size / 8) s ≠ bk := by
          intro e'
          rw [← hpe] at hze
          exact (ho s hs) (e' ▸ hze)
        rw [entry_store_other _ _ _ _ hne]
        exact ho s hs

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

/-- All-zero buckets store no identifiers. -/
private theorem Stored.zeros {buckets : ByteArray} (hz : ∀ i : Nat, buckets[i]! = 0)
    (ha : buckets.size % 8 = 0) (hash : Nat → UInt64) : Stored buckets 0 hash := by
  have read_zero : ∀ k off, Native.read buckets k off = 0 := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih => intro off; simp [Native.read, hz, ih]
  refine ⟨ha, ?_, ?_, ?_, fun id hid => by omega⟩
  · intro b hb
    rw [entry_eq_read, read_zero]
  · intro b hb b' hb' hz' he
    rw [entry_eq_read, read_zero] at hz'
    omega
  · intro b hb hz'
    rw [entry_eq_read, read_zero] at hz'
    omega

private theorem rebuild_spec (buckets : ByteArray) (cap : Nat) (_hcap : 0 < cap)
    (hpow : ∃ k, cap = 2 ^ k) (hs : buckets.size = cap * 8) (hz : ∀ i : Nat, buckets[i]! = 0)
    (hashAt : Nat → UInt64) :
    ∀ count, count < 4294967295 → count ≤ cap / 2 →
      Stored ((List.range' 0 count).foldl (fun b id =>
        MonomialIndex.store b (MonomialIndex.probe b (hashAt id)) id (hashAt id)) buckets)
        count hashAt ∧
      ((List.range' 0 count).foldl (fun b id =>
        MonomialIndex.store b (MonomialIndex.probe b (hashAt id)) id (hashAt id)) buckets).size =
        cap * 8 := by
  intro count
  induction count with
  | zero =>
    intro _ _
    exact ⟨Stored.zeros hz (by omega) hashAt, hs⟩
  | succ k ih =>
    intro hc hlt
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl, Nat.zero_add]
    obtain ⟨ihs1, ihs2⟩ := ih (by omega) (by omega)
    generalize List.foldl _ _ (List.range' 0 k) = r' at ihs1 ihs2 ⊢
    have hdiv : r'.size / 8 = cap := by omega
    have hdl : cap / 2 ≤ cap := Nat.div_le_self cap 2
    have hp := Stored.store ihs1 (by rw [hdiv]; exact hpow)
      (by rw [hdiv]; omega) (by omega) rfl
    exact ⟨hp, by rw [size_store]; exact ihs2⟩

private theorem grownCapacity_spec {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) :
    0 < index.grownCapacity count ∧ 2 * (count + 1) ≤ index.grownCapacity count ∧
      (∃ k, index.grownCapacity count = 2 ^ k) ∧
      index.grownCapacity count ≤ max 16 (4 * (count + 1)) := by
  have hb := h.bound
  unfold MonomialIndex.grownCapacity
  by_cases c : count = 0
  · subst c
    have := h.empty rfl
    rw [this]
    exact ⟨by decide, by decide, ⟨4, by decide⟩, by decide⟩
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    split
    · rename_i hg
      refine ⟨by omega, by omega, ?_, by omega⟩
      obtain ⟨k, hk⟩ := h2
      by_cases m : 16 ≤ index.capacity * 2
      · rw [Nat.max_eq_right m]
        exact ⟨k + 1, by rw [hk, Nat.pow_succ]⟩
      · rw [Nat.max_eq_left (by omega)]
        exact ⟨4, by decide⟩
    · exact ⟨by omega, by omega, h2, by omega⟩

/-- Inserting the next identifier keeps the index valid, whether or not the
bucket array grows. `hashAt` is the hash accessor of the old arena, which
rehashing reads for every existing identifier. -/
theorem IndexValid.insert {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) (hc : count + 1 < 4294967296)
    (key : UInt64) (hashAt : Nat → UInt64) (e : ∀ j < count, hashAt j = hash j)
    (hk : hash count = key) :
    IndexValid (index.insert count key hashAt) (count + 1) hash := by
  obtain ⟨g1, g2, g3, g4⟩ := grownCapacity_spec h
  unfold MonomialIndex.insert
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize hcap : index.grownCapacity count = cap at g1 g2 g3 g4 ⊢
  have e0 : ∀ c, (ByteArray.emptyWithCapacity c).size = 0 := fun _ => rfl
  split
  · obtain ⟨zs, zz⟩ := zeros_spec (List.range' 0 (cap * 8)) (ByteArray.emptyWithCapacity (cap * 8))
      (fun i => getElem!_neg _ _ (by rw [e0]; omega))
    have hzsize : ((List.range' 0 (cap * 8)).foldl (fun b _ => b.push 0)
        (ByteArray.emptyWithCapacity (cap * 8))).size = cap * 8 := by
      rw [zs, e0, List.length_range']
      omega
    obtain ⟨hr, hrs⟩ := rebuild_spec _ cap g1 g3 hzsize zz hashAt count (by omega) (by omega)
    generalize List.foldl _ _ (List.range' 0 count) = r at hr hrs
    have hr := hr.congr e
    have hdiv : r.size / 8 = cap := by omega
    have p := Stored.store hr (by rw [hdiv]; exact g3) (by rw [hdiv]; omega) hc hk
    have hcs : MonomialIndex.capacity
        (MonomialIndex.store r (MonomialIndex.probe r key) count key) = cap := by
      unfold MonomialIndex.capacity
      rw [size_store]
      exact hdiv
    show IndexValid (MonomialIndex.store r (MonomialIndex.probe r key) count key)
      (count + 1) hash
    refine { toStored := p, empty := ?_, capacity := ?_, bound := ?_ }
    · intro hz
      omega
    · intro _
      rw [hcs]
      exact ⟨g2, g3⟩
    · rw [hcs]
      exact g4
  · rename_i hne
    have eq : cap = index.capacity := by
      simpa using hne
    have hdiv : index.size / 8 = cap := by rw [eq]; rfl
    have p := Stored.store h.toStored (by rw [hdiv]; exact g3) (by rw [hdiv]; omega) hc hk
    have hcs : MonomialIndex.capacity
        (MonomialIndex.store index (MonomialIndex.probe index key) count key) = cap := by
      unfold MonomialIndex.capacity
      rw [size_store]
      exact hdiv
    show IndexValid (MonomialIndex.store index (MonomialIndex.probe index key) count key)
      (count + 1) hash
    refine { toStored := p, empty := ?_, capacity := ?_, bound := ?_ }
    · intro hz
      omega
    · intro _
      rw [hcs]
      exact ⟨g2, g3⟩
    · rw [hcs]
      exact g4

end HexGroebnerTheory.Refines.Index
