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
import HexGroebnerTheory.Refines.Packed
import Mathlib.Data.Finset.Card

public section

/-! Correctness of the open-addressed monomial hash index.

`IndexValid index count hash` says that the slots store every identifier below
`count` exactly once, each beside the tag of its hash, and that linear probing
from the home slot of an identifier's hash passes only occupied slots before
reaching it. `MonomialIndex.insert` preserves this, including when it grows the
slot array and reinserts every identifier. Consequently a probe for a hash that
reaches an empty slot has passed every identifier with that hash (`absent`),
and a probe passes at most `count` occupied slots (`steps_le`). -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- The home slot of a hash in a power-of-two slot array. -/
def bucket (hash : UInt64) (capacity : Nat) : Nat := MonomialIndex.slot hash capacity

theorem bucket_lt (hash : UInt64) {capacity : Nat} (h : 0 < capacity) :
    bucket hash capacity < capacity := by
  unfold bucket MonomialIndex.slot
  rw [UInt64.toNat_and]
  have := Nat.and_le_right (n := (MonomialIndex.mix hash).toNat) (m := (capacity - 1).toUInt64.toNat)
  have : (capacity - 1).toUInt64.toNat ≤ capacity - 1 := by
    simp only [Nat.toUInt64]; exact Nat.mod_le _ _
  omega

theorem bucket_zero (hash : UInt64) : bucket hash 0 = 0 := by
  simp [bucket, MonomialIndex.slot]

/-- The slot `d` steps along the probe sequence that starts at `start`. -/
def probe (capacity start d : Nat) : Nat := (start + d) % capacity

theorem probe_lt {capacity : Nat} (start d : Nat) (h : 0 < capacity) : probe capacity start d < capacity :=
  Nat.mod_lt _ h

theorem probe_succ (capacity start d : Nat) :
    (probe capacity start d + 1) % capacity = probe capacity start (d + 1) := by
  unfold probe; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem probe_empty (start d : Nat) : probe 0 start d = start + d := Nat.mod_zero _

theorem probe_zero {capacity start : Nat} (h : start < capacity) : probe capacity start 0 = start :=
  Nat.mod_eq_of_lt h

/-- Distinct steps below the capacity reach distinct slots. -/
theorem probe_inj {capacity start d e : Nat} (hd : d < capacity) (he : e < capacity)
    (h : probe capacity start d = probe capacity start e) : d = e := by
  unfold probe at h
  rcases Nat.lt_trichotomy d e with l | l | l
  · have := (Nat.ModEq.add_left_cancel' start h.symm)
    have := Nat.ModEq.eq_of_lt_of_lt this he hd
    omega
  · exact l
  · have := (Nat.ModEq.add_left_cancel' start h)
    have := Nat.ModEq.eq_of_lt_of_lt this hd he
    omega

/-- Every slot lies on every probe sequence of the array. -/
theorem probe_surj {capacity start s : Nat} (hs : s < capacity) (hst : start < capacity) :
    ∃ d < capacity, probe capacity start d = s := by
  refine ⟨(s + capacity - start) % capacity, Nat.mod_lt _ (by omega), ?_⟩
  unfold probe
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show start + (s + capacity - start) = s + capacity by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- The raw identifier word of a slot. -/
abbrev word (slots : ByteArray) (pos : Nat) : Nat := (Packed.read .u32 slots (2 * pos)).toNat

theorem entry_eq (index : MonomialIndex) {pos : Nat} (h : pos < index.capacity) :
    index.entry pos = word index.slots pos := by
  simp [MonomialIndex.entry, h]

theorem entry_ge (index : MonomialIndex) {pos : Nat} (h : ¬ pos < index.capacity) :
    index.entry pos = 0 := by
  simp [MonomialIndex.entry, h]

theorem tag_lt (hash : UInt64) : (MonomialIndex.tag hash).toNat < 2 ^ 32 := by
  unfold MonomialIndex.tag
  rw [UInt64.toNat_shiftRight]
  have := (MonomialIndex.mix hash).toNat_lt
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  omega

/-- Slot contents of `count` identifiers, without capacity policy. -/
structure Probing (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop where
  size : index.slots.size = 8 * index.capacity
  stored : ∀ s < index.capacity, index.entry s ≠ 0 →
    index.entry s ≤ count ∧ index.tagAt s = MonomialIndex.tag (hash (index.entry s - 1))
  unique : ∀ s < index.capacity, ∀ t < index.capacity, index.entry s ≠ 0 →
    index.entry s = index.entry t → s = t
  placed : ∀ j < count, ∃ d < index.capacity,
    index.entry (probe index.capacity (bucket (hash j) index.capacity) d) = j + 1 ∧
      ∀ e < d, index.entry (probe index.capacity (bucket (hash j) index.capacity) e) ≠ 0

/-- The full index invariant: slot contents plus the packed shape policy checked
by `MonomialIndex.shape` (an empty index for no identifiers, otherwise a
power-of-two slot array at least four times the identifier count), and the
growth bound of `MonomialIndex.grownCapacity`. -/
structure IndexValid (index : MonomialIndex) (count : Nat) (hash : Nat → UInt64) : Prop
    extends Probing index count hash where
  empty : count = 0 → index.capacity = 0
  capacity : 0 < count → 4 * count ≤ index.capacity ∧ index.capacity.isPowerOfTwo
  bounded : index.capacity ≤ 16 * count + 16

theorem Probing.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : Probing index count hash) (e : ∀ j < count, hash j = hash' j) : Probing index count hash' where
  size := h.size
  stored s hs h0 := by
    obtain ⟨a, b⟩ := h.stored s hs h0
    exact ⟨a, by rw [b, e _ (by omega)]⟩
  unique := h.unique
  placed j hj := by rw [← e j hj]; exact h.placed j hj

theorem IndexValid.congr {index : MonomialIndex} {count : Nat} {hash hash' : Nat → UInt64}
    (h : IndexValid index count hash) (e : ∀ j < count, hash j = hash' j) :
    IndexValid index count hash' :=
  { h.toProbing.congr e with empty := h.empty, capacity := h.capacity, bounded := h.bounded }

theorem IndexValid.shape {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) : index.shape count = true := by
  unfold MonomialIndex.shape
  have hs := h.size
  simp only [MonomialIndex.capacity] at *
  by_cases c : count = 0
  · have := h.empty c
    simp [c, MonomialIndex.capacity] at *
    omega
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    have := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr h2
    simp [c, MonomialIndex.capacity] at *
    omega

/-- The empty index is valid for no identifiers. -/
theorem IndexValid.empty' (hash : Nat → UInt64) : IndexValid {} 0 hash where
  size := rfl
  stored s hs := by simp [MonomialIndex.capacity] at hs
  unique s hs := by simp [MonomialIndex.capacity] at hs
  placed j hj := by omega
  empty _ := rfl
  capacity h := by omega
  bounded := by simp [MonomialIndex.capacity]

/-- Probing starts at the home slot. -/
theorem home_eq (index : MonomialIndex) (key : UInt64) :
    index.home key = probe index.capacity (bucket key index.capacity) 0 := by
  by_cases c : index.capacity = 0
  · have : index.home key = 0 := by
      unfold MonomialIndex.home; rw [c]; exact bucket_zero key
    rw [this, c]; simp [probe, bucket_zero]
  · rw [probe_zero (bucket_lt key (by omega))]; rfl

/-- One probe step. -/
theorem succ_probe (index : MonomialIndex) (start d : Nat) :
    index.succ (probe index.capacity start d) = probe index.capacity start (d + 1) :=
  probe_succ _ _ _

theorem Probing.lt {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Probing index count hash) {s : Nat} (h0 : index.entry s ≠ 0) : index.entry s - 1 < count := by
  by_cases hs : s < index.capacity
  · have := (h.stored s hs h0).1; omega
  · exact absurd (entry_ge index hs) h0

theorem Probing.tag_eq {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Probing index count hash) {s : Nat} (h0 : index.entry s ≠ 0) :
    index.tagAt s = MonomialIndex.tag (hash (index.entry s - 1)) := by
  by_cases hs : s < index.capacity
  · exact (h.stored s hs h0).2
  · exact absurd (entry_ge index hs) h0

/-- A probe for `key` that reaches an empty slot after `i` steps has passed
every identifier whose hash is `key`. -/
theorem Probing.absent {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Probing index count hash) {key : UInt64} {i : Nat}
    (h0 : index.entry (probe index.capacity (bucket key index.capacity) i) = 0) :
    ∀ j < count, hash j = key →
      ∃ d < i, index.entry (probe index.capacity (bucket key index.capacity) d) = j + 1 := by
  intro j hj e
  obtain ⟨d, -, hd, hb⟩ := h.placed j hj
  rw [e] at hd hb
  refine ⟨d, ?_, hd⟩
  rcases Nat.lt_or_ge d i with l | l
  · exact l
  · rcases Nat.eq_or_lt_of_le l with l | l
    · subst l; rw [hd] at h0; omega
    · exact absurd h0 (hb i l)

/-- Distinct occupied slots hold distinct identifiers, so a probe passes at most
`count` occupied slots before the array wraps around. -/
theorem Probing.steps_le {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : Probing index count hash) {start i : Nat} (hi : i ≤ index.capacity)
    (hz : ∀ d < i, index.entry (probe index.capacity start d) ≠ 0) : i ≤ count := by
  classical
  have := Finset.card_le_card_of_injOn (s := Finset.range i) (t := Finset.range count)
    (fun d => index.entry (probe index.capacity start d) - 1)
    (fun d hd => by
      simp only [Finset.coe_range, Set.mem_Iio] at hd ⊢
      exact h.lt (hz d hd))
    (fun d hd e he heq => by
      simp only [Finset.coe_range, Set.mem_Iio] at hd he
      have cap : 0 < index.capacity := by omega
      have := hz d hd
      have := hz e he
      have := h.unique _ (probe_lt start d cap) _ (probe_lt start e cap) (hz d hd)
        (by simp only at heq; omega)
      exact probe_inj (by omega) (by omega) this)
  simpa using this

/-- On a valid index a probe from the home slot reaches an empty slot within
`count + 1` steps. -/
theorem IndexValid.steps_le {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) {start i : Nat} (hi : i ≤ count + 1)
    (hz : ∀ d < i, index.entry (probe index.capacity start d) ≠ 0) : i ≤ count := by
  by_cases c : count = 0
  · subst c
    have := h.empty rfl
    by_cases i0 : i = 0
    · omega
    · exact absurd (entry_ge index (by omega)) (hz 0 (by omega))
  · have := (h.capacity (by omega)).1
    exact h.toProbing.steps_le (by omega) hz

private theorem read_zero (w : Width) {d : ByteArray} (hz : ∀ i : Nat, d[i]! = 0) (j : Nat) :
    Packed.read w d j = 0 := by
  cases w <;> simp [Packed.read, hz]

private theorem zeros_spec (d : ByteArray) (hd : ∀ i : Nat, d[i]! = 0) (n : Nat) :
    (MonomialIndex.zeros d n).size = d.size + n ∧ ∀ i : Nat, (MonomialIndex.zeros d n)[i]! = 0 := by
  induction n generalizing d with
  | zero => exact ⟨rfl, hd⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (d.push 0) (fun i => by rw [ByteArray.getElem!_push]; split <;> simp [hd])
    refine ⟨?_, h2⟩
    simp only [MonomialIndex.zeros]
    rw [h1, ByteArray.size_push]; omega

/-- The slot array of `zeros` holds no identifier. -/
private theorem probing_zeros (capacity : Nat) (hash : Nat → UInt64) :
    Probing ⟨MonomialIndex.zeros (ByteArray.emptyWithCapacity (capacity * 8)) (capacity * 8)⟩ 0 hash := by
  have e0 : (ByteArray.emptyWithCapacity (capacity * 8)).size = 0 := rfl
  obtain ⟨zs, zz⟩ := zeros_spec _ (fun i => getElem!_neg _ _ (by rw [e0]; omega)) (capacity * 8)
  have hcap : MonomialIndex.capacity ⟨MonomialIndex.zeros (ByteArray.emptyWithCapacity (capacity * 8))
      (capacity * 8)⟩ = capacity := by
    simp only [MonomialIndex.capacity, zs, e0]; omega
  have hent : ∀ s, MonomialIndex.entry ⟨MonomialIndex.zeros (ByteArray.emptyWithCapacity (capacity * 8))
      (capacity * 8)⟩ s = 0 := fun s => by
    unfold MonomialIndex.entry; split
    · rw [read_zero _ zz]; rfl
    · rfl
  refine ⟨?_, fun s _ h0 => absurd (hent s) h0, fun s _ _ _ h0 => absurd (hent s) h0, fun j hj => by omega⟩
  rw [hcap]; simp only [zs, e0]; omega

/-- Probing from a slot finds the first empty slot along its sequence. -/
private theorem vacant_spec (slots : ByteArray) (capacity start e : Nat)
    (he : word slots (probe capacity start e) = 0)
    (hmin : ∀ d < e, word slots (probe capacity start d) ≠ 0) :
    ∀ fuel i, i ≤ e → e - i ≤ fuel →
      MonomialIndex.vacant slots capacity (probe capacity start i) fuel = probe capacity start e := by
  intro fuel
  induction fuel with
  | zero =>
    intro i h1 h2
    obtain rfl : i = e := by omega
    rfl
  | succ fuel ih =>
    intro i h1 h2
    unfold MonomialIndex.vacant
    split
    · rename_i hz
      have hz' : word slots (probe capacity start i) = 0 := by
        simp only [word]; rw [beq_iff_eq.mp hz]; rfl
      rcases Nat.eq_or_lt_of_le h1 with l | l
      · rw [l]
      · exact absurd hz' (hmin i l)
    · rename_i hz
      have hne : i ≠ e := by
        rintro rfl
        have h' : Packed.read Width.u32 slots (2 * probe capacity start i) = 0 :=
          UInt64.toNat_inj.mp (by simpa [word] using he)
        exact hz (by simp [h'])
      rw [probe_succ]
      exact ih (i + 1) (by omega) (by omega)

private theorem word_set_tag (slots : ByteArray) (p s : Nat) (a b : UInt64) :
    word (Packed.set .u32 (Packed.set .u32 slots (2 * p) a) (2 * p + 1) b) s =
      word (Packed.set .u32 slots (2 * p) a) s := by
  simp only [word]; rw [Bytes.read_set_ne _ _ _ (by omega)]

private theorem word_put (slots : ByteArray) {p s : Nat} {a : UInt64} (hp : p < slots.size / 8)
    (ha : a.toNat < 2 ^ 32) :
    word (Packed.set .u32 slots (2 * p) a) s = if s = p then a.toNat else word slots s := by
  simp only [word]
  split
  · rename_i e; subst e
    rw [Bytes.read_set_self _ (by simp only [Width.bytes]; omega)
      (by rw [show 2 ^ (8 * Width.u32.bytes) = 2 ^ 32 from rfl]; exact ha)]
  · rw [Bytes.read_set_ne _ _ _ (by omega)]

private theorem tag_put (slots : ByteArray) {p s : Nat} {a b : UInt64} (hp : p < slots.size / 8)
    (hb : b.toNat < 2 ^ 32) :
    Packed.read .u32 (Packed.set .u32 (Packed.set .u32 slots (2 * p) a) (2 * p + 1) b) (2 * s + 1) =
      if s = p then b else Packed.read .u32 slots (2 * s + 1) := by
  split
  · rename_i e; subst e
    rw [Bytes.read_set_self _ (by simp only [Width.bytes, Packed.size_set]; omega)
      (by rw [show 2 ^ (8 * Width.u32.bytes) = 2 ^ 32 from rfl]; exact hb)]
  · rw [Bytes.read_set_ne _ _ _ (by omega), Bytes.read_set_ne _ _ _ (by omega)]

/-- Inserting the next identifier into a slot array with room for it. -/
theorem Probing.put {index : MonomialIndex} {k : Nat} {hash : Nat → UInt64}
    (h : Probing index k hash) (hk : k + 1 < 4294967296) (room : k < index.capacity) (key : UInt64)
    (hkey : hash k = key) :
    Probing ⟨MonomialIndex.put index.slots key k⟩ (k + 1) hash ∧
      (MonomialIndex.put index.slots key k).size = index.slots.size := by
  classical
  have hsz := h.size
  have hc : index.slots.size / 8 = index.capacity := rfl
  have cap0 : 0 < index.capacity := by omega
  have hb := bucket_lt key cap0
  have went0 : ∀ s < index.capacity, index.entry s = word index.slots s := fun s hs => entry_eq _ hs
  -- An empty slot exists, so the probe from the home slot finds one.
  have hex : ∃ e < index.capacity, word index.slots (probe index.capacity (bucket key index.capacity) e) = 0 := by
    by_contra hall
    simp only [not_exists, not_and] at hall
    have := h.steps_le (start := bucket key index.capacity) (i := index.capacity) (Nat.le_refl _)
      fun d hd => by rw [went0 _ (probe_lt _ _ cap0)]; exact hall d hd
    omega
  let e := Nat.find hex
  obtain ⟨he1, he2⟩ := Nat.find_spec hex
  have hmin : ∀ d < e, word index.slots (probe index.capacity (bucket key index.capacity) d) ≠ 0 :=
    fun d hd h0 => Nat.find_min hex hd ⟨by omega, h0⟩
  have hv := vacant_spec index.slots index.capacity (bucket key index.capacity) e he2 hmin
    index.capacity 0 (Nat.zero_le _) (by omega)
  rw [probe_zero hb] at hv
  have hput : MonomialIndex.put index.slots key k = Packed.set .u32 (Packed.set .u32 index.slots
      (2 * probe index.capacity (bucket key index.capacity) e) (k + 1).toUInt64)
      (2 * probe index.capacity (bucket key index.capacity) e + 1) (MonomialIndex.tag key) := by
    unfold MonomialIndex.put; simp only [hc]; rw [← hv]; rfl
  generalize hpd : probe index.capacity (bucket key index.capacity) e = p at hput he2 hmin
  have hp : p < index.capacity := by rw [← hpd]; exact probe_lt _ _ cap0
  have hsize : (MonomialIndex.put index.slots key k).size = index.slots.size := by
    rw [hput]; simp only [Packed.size_set]
  refine ⟨?_, hsize⟩
  have hcap' : MonomialIndex.capacity ⟨MonomialIndex.put index.slots key k⟩ = index.capacity := by
    simp only [MonomialIndex.capacity, hsize]
  have hk32 : ((k + 1).toUInt64).toNat < 2 ^ 32 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hk' : ((k + 1).toUInt64).toNat = k + 1 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have went : ∀ s, MonomialIndex.entry ⟨MonomialIndex.put index.slots key k⟩ s =
      if s = p then k + 1 else index.entry s := by
    intro s
    by_cases hs : s < index.capacity
    · rw [entry_eq _ (by rw [hcap']; exact hs), hput, word_set_tag, word_put _ (by omega) hk32, hk']
      split
      · rfl
      · rw [went0 _ hs]
    · rw [entry_ge _ (by rw [hcap']; exact hs), entry_ge _ hs]
      split
      · omega
      · rfl
  have wtag : ∀ s, MonomialIndex.tagAt ⟨MonomialIndex.put index.slots key k⟩ s =
      if s = p then MonomialIndex.tag key else index.tagAt s := by
    intro s
    simp only [MonomialIndex.tagAt]
    rw [hput, tag_put _ (by omega) (tag_lt key)]
  have hp0 : index.entry p = 0 := by rw [went0 _ hp]; exact he2
  refine ⟨by rw [hcap', hsize, hsz], ?_, ?_, ?_⟩
  · intro s hs h0
    rw [hcap'] at hs
    rw [went] at h0 ⊢
    rw [wtag]
    by_cases es : s = p
    · subst es; simp [hkey]
    · simp only [es, ite_false] at h0 ⊢
      obtain ⟨a, b⟩ := h.stored s hs h0
      exact ⟨by omega, b⟩
  · intro s hs t ht h0 heq
    rw [hcap'] at hs ht
    rw [went, went] at heq
    rw [went] at h0
    by_cases es : s = p <;> by_cases et : t = p
    · rw [es, et]
    · simp only [es, et, ite_true, ite_false] at heq
      have := (h.stored t ht (by omega)).1; omega
    · simp only [es, et, ite_true, ite_false] at heq h0
      have := (h.stored s hs h0).1; omega
    · simp only [es, et, ite_false] at heq h0
      exact h.unique s hs t ht h0 heq
  · intro j hj
    rw [hcap']
    have avoid : ∀ s, index.entry s ≠ 0 → MonomialIndex.entry ⟨MonomialIndex.put index.slots key k⟩ s =
        index.entry s := fun s hs => by
      rw [went]
      by_cases es : s = p
      · subst es; exact absurd hp0 hs
      · simp [es]
    rcases Nat.lt_or_ge j k with l | l
    · obtain ⟨d, hd, h1, h2⟩ := h.placed j l
      refine ⟨d, hd, ?_, fun e' he' => ?_⟩
      · rw [avoid _ (by omega), h1]
      · rw [avoid _ (h2 e' he')]; exact h2 e' he'
    · obtain rfl : j = k := by omega
      rw [hkey]
      refine ⟨e, he1, ?_, fun e' he' => ?_⟩
      · rw [hpd, went]; simp
      · have hne' : index.entry (probe index.capacity (bucket key index.capacity) e') ≠ 0 := by
          rw [went0 _ (probe_lt _ _ cap0)]; exact hmin e' he'
        rw [avoid _ hne']; exact hne'

private theorem refill_spec (hashAt : Nat → UInt64) (capacity : Nat) :
    ∀ n (slots : ByteArray) (k : Nat), Probing ⟨slots⟩ k hashAt → slots.size = 8 * capacity →
      k + n < capacity → k + n < 4294967296 →
      Probing ⟨MonomialIndex.refill hashAt slots k n⟩ (k + n) hashAt ∧
        (MonomialIndex.refill hashAt slots k n).size = 8 * capacity := by
  intro n
  induction n with
  | zero => intro slots k h hs _ _; exact ⟨h, hs⟩
  | succ n ih =>
    intro slots k h hs h1 h2
    simp only [MonomialIndex.refill]
    have hcap : MonomialIndex.capacity ⟨slots⟩ = capacity := by
      simp only [MonomialIndex.capacity, hs]; omega
    obtain ⟨p, ps⟩ := h.put (key := hashAt k) (by omega) (by rw [hcap]; omega) rfl
    have := ih _ (k + 1) p (by rw [ps]; exact hs) (by omega) (by omega)
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

private theorem grownCapacity_spec {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) :
    0 < index.grownCapacity count ∧ 4 * (count + 1) ≤ index.grownCapacity count ∧
      (index.grownCapacity count).isPowerOfTwo ∧ index.grownCapacity count ≤ 16 * (count + 1) + 16 := by
  unfold MonomialIndex.grownCapacity
  have hb := h.bounded
  by_cases c : count = 0
  · subst c
    have := h.empty rfl
    rw [this]
    decide
  · obtain ⟨h1, h2⟩ := h.capacity (by omega)
    split
    · rename_i hg
      refine ⟨by omega, by omega, ?_, by omega⟩
      by_cases m : 16 ≤ index.capacity * 2
      · rw [Nat.max_eq_right m]; exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo h2
      · rw [Nat.max_eq_left (by omega)]; decide
    · exact ⟨by omega, by omega, h2, by omega⟩

/-- Inserting the next identifier keeps the index valid, whether or not the
slot array grows. `hashAt` is the hash accessor of the old arena, which
reinsertion reads for every existing identifier. -/
theorem IndexValid.insert {index : MonomialIndex} {count : Nat} {hash : Nat → UInt64}
    (h : IndexValid index count hash) (hc : count + 1 < 4294967296)
    (key : UInt64) (hashAt : Nat → UInt64) (e : ∀ j < count, hashAt j = hash j)
    (hk : hash count = key) :
    IndexValid (index.insert count key hashAt) (count + 1) hash := by
  obtain ⟨g1, g2, g3, g4⟩ := grownCapacity_spec h
  unfold MonomialIndex.insert
  simp only [MonomialIndex.zeroBytes]
  generalize index.grownCapacity count = cap at g1 g2 g3 g4 ⊢
  split
  · obtain ⟨r, rs⟩ := refill_spec hashAt cap count _ 0 (probing_zeros cap hashAt)
      (by have := (zeros_spec (ByteArray.emptyWithCapacity (cap * 8))
            (fun i => getElem!_neg _ _ (by simp [ByteArray.size, ByteArray.emptyWithCapacity]; exact Nat.zero_le _)) (cap * 8)).1
          simp only [this, show (ByteArray.emptyWithCapacity (cap * 8)).size = 0 from rfl]; omega)
      (by omega) (by omega)
    rw [Nat.zero_add] at r
    generalize MonomialIndex.refill hashAt _ 0 count = slots at r rs
    have r := r.congr e
    have hcap : MonomialIndex.capacity ⟨slots⟩ = cap := by
      simp only [MonomialIndex.capacity, rs]; omega
    obtain ⟨p, ps⟩ := r.put hc (by rw [hcap]; omega) key hk
    have hcap' : MonomialIndex.capacity ⟨MonomialIndex.put slots key count⟩ = cap := by
      simp only [MonomialIndex.capacity, ps, rs]; omega
    exact { p with
      empty := fun h => by omega
      capacity := fun _ => by rw [hcap']; exact ⟨g2, g3⟩
      bounded := by rw [hcap']; omega }
  · rename_i hne
    have eq : cap = index.capacity := by simpa using hne
    subst eq
    obtain ⟨p, ps⟩ := h.toProbing.put hc (by omega) key hk
    have hcap' : MonomialIndex.capacity ⟨MonomialIndex.put index.slots key count⟩ = index.capacity := by
      simp only [MonomialIndex.capacity, ps]
    exact { p with
      empty := fun h => by omega
      capacity := fun _ => by rw [hcap']; exact ⟨g2, g3⟩
      bounded := by rw [hcap']; omega }

end HexGroebnerTheory.Refines.Index
