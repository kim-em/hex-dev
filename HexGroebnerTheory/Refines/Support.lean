/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Sort
import all HexGroebner.Runtime
import all HexGroebner.Native
import all HexGroebnerTheory.Refines.Sort

/-! The symbolic support scratch: a membership bitmap and a visited queue.

`SupportValid` is the scratch invariant: every queued identifier has its bit set, every set
bit belongs to a queued identifier, the queue is duplicate-free and holds u32 identifiers.
`SupportWorkspace.empty` is valid (`valid_empty`). On valid scratch:

* `resetSupport` either succeeds, leaving an empty queue and a bitmap with every bit clear
  (`resetSupport_ok`), or exhausts the work allowance and changes nothing
  (`resetSupport_error`).
* A successful `queueSupport limits support` appends exactly the identifiers of the support
  not already queued, in first-occurrence order (`enqueue`), keeps the scratch valid, checks
  every support identifier against the arena count, leaves the table unchanged and charges
  only work and allocation, both by the bitmap growth (`queueSupport_ok`). Its rejection
  `.representation .index` arises when the support size is not a multiple of 4 or a native
  slice is rejected (an identifier outside the arena, or an arena of more than `2^32`
  identifiers); when the size is a multiple of 4, every support identifier is below the arena
  count and the count is at most `2^32`, the only possible failures are exhausted work or
  packed-byte allowances (`queueSupport_error`).
* `sortSupport` returns the distinct queued identifiers in strictly decreasing term order,
  given a coherent table and queued identifiers in the arena (`sortSupport_columns`).

The native slice operations are proved through their Lean bodies, which are the portable
operations, so both settings of `limits.nativeMonomials` are covered. -/

namespace HexGroebnerTheory.Refines.Support
open Hex Hex.Groebner

@[expose] public section

/-- Bit `id % 8` of byte `id / 8`: the symbolic membership bit of an arena identifier.
Bits past the bitmap are clear. -/
def bit (bits : ByteArray) (id : Nat) : Bool := (bits[id / 8]!).toBitVec.getLsbD (id % 8)

/-- The support scratch invariant: the bitmap marks exactly the queued identifiers, which are
distinct u32 identifiers. -/
structure SupportValid (s : SupportWorkspace) : Prop where
  queued : ∀ id ∈ s.queue, bit s.bits id
  marked : ∀ id, bit s.bits id → id ∈ s.queue
  nodup : s.queue.toList.Nodup
  bound : ∀ id ∈ s.queue, id < 4294967296

/-- Append each identifier not yet present, in first-occurrence order. -/
def enqueue (queue ids : List Nat) : List Nat :=
  ids.foldl (fun q x => if x ∈ q then q else q ++ [x]) queue

@[simp] theorem enqueue_nil (q : List Nat) : enqueue q [] = q := rfl

theorem enqueue_cons (q : List Nat) (x : Nat) (L : List Nat) :
    enqueue q (x :: L) = enqueue (if x ∈ q then q else q ++ [x]) L := rfl

theorem enqueue_append (q L L' : List Nat) : enqueue q (L ++ L') = enqueue (enqueue q L) L' := by
  simp [enqueue, List.foldl_append]

theorem mem_enqueue {q L : List Nat} {x : Nat} : x ∈ enqueue q L ↔ x ∈ q ∨ x ∈ L := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih =>
    rw [enqueue_cons, ih]
    split <;> simp_all <;> grind

theorem nodup_enqueue {q : List Nat} (L : List Nat) (h : q.Nodup) : (enqueue q L).Nodup := by
  induction L generalizing q with
  | nil => exact h
  | cons a L ih =>
    rw [enqueue_cons]
    split
    · exact ih h
    · exact ih (List.nodup_append.mpr ⟨h, List.nodup_singleton a, by
      rename_i ha; simp only [List.mem_singleton]; intro b hb c hc; subst hc; exact fun e => ha (e ▸ hb)⟩)

theorem prefix_enqueue (q L : List Nat) : q <+: enqueue q L := by
  induction L generalizing q with
  | nil => exact List.prefix_refl q
  | cons a L ih =>
    rw [enqueue_cons]
    split
    · exact ih q
    · exact (List.prefix_append q [a]).trans (ih _)

/-- The arena identifiers of a packed support, in term order. -/
def ids (support : ByteArray) : List Nat :=
  (List.range (support.size / 4)).map fun i => (Packed.read .u32 support i).toNat

/-- Bitmap bytes reserved by `queueSupport`: the growth to cover the arena, for a nonempty support. -/
def growth (s : Workspace) (support : ByteArray) : Nat :=
  if support.size = 0 then 0 else (s.table.count + 7) / 8 - s.support.bits.size

end

theorem mask_eq (k : Nat) (hk : k < 8) : ((1 : UInt8) <<< k.toUInt8).toBitVec = BitVec.twoPow 8 k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem test_eq (v : UInt8) (k : Nat) (hk : k < 8) :
    (v &&& (1 <<< k.toUInt8) == 0) = !v.toBitVec.getLsbD k := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.not_eq_true']
  rw [← UInt8.toBitVec_inj, UInt8.toBitVec_and, mask_eq k hk, BitVec.and_twoPow]
  split
  · simp_all only [UInt8.toBitVec_zero, Bool.true_eq_false, iff_false]
    intro h
    have := congrArg (·.getLsbD k) h
    simp [hk] at this
  · simp_all

theorem lsb_or (v : UInt8) (k j : Nat) (hk : k < 8) :
    (v ||| (1 <<< k.toUInt8)).toBitVec.getLsbD j = (v.toBitVec.getLsbD j || decide (j = k)) := by
  rw [UInt8.toBitVec_or, mask_eq k hk]
  simp [BitVec.getLsbD_twoPow, hk, eq_comm]

theorem lsb_clear (v : UInt8) (k j : Nat) (hk : k < 8) :
    (v &&& ~~~(1 <<< k.toUInt8)).toBitVec.getLsbD j = (v.toBitVec.getLsbD j && !decide (j = k)) := by
  rw [UInt8.toBitVec_and, UInt8.toBitVec_not, mask_eq k hk]
  by_cases hj : j < 8
  · simp [hj, eq_comm]
  · simp [BitVec.getLsbD_of_ge v.toBitVec j (by omega)]

theorem id_eq {a b : Nat} (h1 : a / 8 = b / 8) (h2 : a % 8 = b % 8) : a = b := by omega

theorem bit_set (bits : ByteArray) (id : Nat) (h : id / 8 < bits.size) (x : Nat) :
    bit (bits.set! (id / 8) (bits[id / 8]! ||| 1 <<< (id % 8).toUInt8)) x = (bit bits x || decide (x = id)) := by
  unfold bit
  rw [ByteArray.getElem!_set! _ _ _ _ h]
  split
  · rename_i he
    rw [he, lsb_or _ _ _ (Nat.mod_lt _ (by omega))]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h2 => id_eq he.symm h2, fun h2 => h2 ▸ rfl⟩
  · rename_i he
    have : x ≠ id := fun h => he (h ▸ rfl)
    simp [this]

theorem bit_clear (bits : ByteArray) (id : Nat) (h : id / 8 < bits.size) (x : Nat) :
    bit (bits.set! (id / 8) (bits[id / 8]! &&& ~~~(1 <<< (id % 8).toUInt8))) x =
      (bit bits x && !decide (x = id)) := by
  unfold bit
  rw [ByteArray.getElem!_set! _ _ _ _ h]
  split
  · rename_i he
    rw [he, lsb_clear _ _ _ (Nat.mod_lt _ (by omega))]
    congr 2
    exact decide_eq_decide.mpr ⟨fun h2 => id_eq he.symm h2, fun h2 => h2 ▸ rfl⟩
  · rename_i he
    have : x ≠ id := fun h => he (h ▸ rfl)
    simp [this]

theorem bit_push (bits : ByteArray) : bit (bits.push 0) = bit bits := by
  funext x
  unfold bit
  rw [ByteArray.getElem!_push]
  split
  · rename_i he
    rw [he, getElem!_neg bits bits.size (Nat.lt_irrefl _)]
    rfl
  · rfl

theorem bit_lt {bits : ByteArray} {id : Nat} (h : bit bits id) : id / 8 < bits.size := by
  unfold bit at h
  by_contra hc
  rw [getElem!_neg bits _ hc] at h
  revert h
  simp only [show (default : UInt8) = 0 from rfl, UInt8.toBitVec_zero, BitVec.getLsbD_zero]
  decide
  
theorem test_bit (bits : ByteArray) (id : Nat) :
    (bits[id / 8]! &&& 1 <<< (id % 8).toUInt8 == 0) = !bit bits id :=
  test_eq _ _ (Nat.mod_lt _ (by omega))

/-- Marking a fresh identifier keeps the scratch valid. -/
theorem valid_mark {bits : ByteArray} {q : Array Nat} (hv : SupportValid ⟨bits, q⟩) {id : Nat}
    (hpos : id / 8 < bits.size) (hid : id < 4294967296) (hfresh : bit bits id = false) :
    SupportValid ⟨bits.set! (id / 8) (bits[id / 8]! ||| 1 <<< (id % 8).toUInt8), q.push id⟩ := by
  have hq : id ∉ q := fun h => by simpa [hfresh] using hv.queued id h
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · simp only [bit_set _ _ hpos]
    rcases Array.mem_push.mp hx with hx | rfl
    · simp [hv.queued x hx]
    · simp
  · simp only [bit_set _ _ hpos, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | rfl
    · exact Array.mem_push_of_mem _ (hv.marked x hx)
    · exact Array.mem_push_self
  · rw [Array.toList_push]
    exact List.nodup_append.mpr ⟨hv.nodup, List.nodup_singleton _, by
      intro a ha b hb; simp at hb; subst hb; exact fun h => hq (h ▸ Array.mem_def.mpr ha)⟩
  · rcases Array.mem_push.mp hx with hx | rfl
    · exact hv.bound x hx
    · exact hid

/-- Loop state of `Native.Support.queuePortable`. -/
abbrev QueueState := Option (Option (ByteArray × Array Nat)) × ByteArray × Array Nat

theorem queue_loop (count : Nat) (ids : ByteArray) (L : List Nat) (bits : ByteArray) (q : Array Nat)
    (f : Nat → QueueState → Id (ForInStep QueueState)) {R : QueueState}
    (hR : Id.run (forIn L ((none, bits, q) : QueueState) f) = R)
    (hf : ∀ i s, f i s =
      if Native.read ids 4 (4 * i) ≥ count then pure (ForInStep.done (some none, s.2.1, s.2.2))
      else if (s.2.1[Native.read ids 4 (4 * i) / 8]! &&& 1 <<< (Native.read ids 4 (4 * i) % 8).toUInt8 == 0) = true then
        pure (ForInStep.yield (none, s.2.1.set! (Native.read ids 4 (4 * i) / 8)
          (s.2.1[Native.read ids 4 (4 * i) / 8]! ||| 1 <<< (Native.read ids 4 (4 * i) % 8).toUInt8),
          s.2.2.push (Native.read ids 4 (4 * i))))
      else pure (ForInStep.yield (none, s.2.1, s.2.2)))
    (hc : count ≤ 4294967296) (hv : SupportValid ⟨bits, q⟩) (hs : (count + 7) / 8 ≤ bits.size) :
    (R.1 = none ∧ SupportValid ⟨R.2.1, R.2.2⟩ ∧ R.2.1.size = bits.size ∧
        R.2.2.toList = enqueue q.toList (L.map fun i => Native.read ids 4 (4 * i)) ∧
        ∀ i ∈ L, Native.read ids 4 (4 * i) < count) ∨
      (R.1 = some none ∧ ∃ i ∈ L, count ≤ Native.read ids 4 (4 * i)) := by
  subst hR
  induction L generalizing bits q with
  | nil => exact .inl ⟨rfl, hv, rfl, rfl, by simp⟩
  | cons a L ih =>
    simp only [List.forIn_cons, hf]
    split
    · rename_i hge
      exact .inr ⟨rfl, a, List.mem_cons_self, hge⟩
    · rename_i hlt
      have hid : Native.read ids 4 (4 * a) < count := Nat.lt_of_not_ge hlt
      have hpos : Native.read ids 4 (4 * a) / 8 < bits.size := by omega
      split
      · rename_i hz
        simp only [pure_bind]
        rw [test_bit] at hz
        have hfresh : bit bits (Native.read ids 4 (4 * a)) = false := by simpa using hz
        have hq : Native.read ids 4 (4 * a) ∉ q.toList := fun h => by
          simpa [hfresh] using hv.queued _ (Array.mem_def.mpr h)
        rcases ih _ _ (valid_mark hv hpos (by omega) hfresh) (by simp; exact hs) with
          ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, i, hi, h2⟩
        · refine .inl ⟨h1, h2, by simpa using h3, ?_, List.forall_mem_cons.mpr ⟨hid, h5⟩⟩
          rw [h4, List.map_cons, enqueue_cons, Array.toList_push]; simp [hq]
        · exact .inr ⟨h1, i, List.mem_cons_of_mem _ hi, h2⟩
      · rename_i hz
        simp only [pure_bind]
        rw [test_bit] at hz
        have hmark : bit bits (Native.read ids 4 (4 * a)) = true := by simpa using hz
        have hq : Native.read ids 4 (4 * a) ∈ q.toList := Array.mem_def.mp (hv.marked _ hmark)
        rcases ih _ _ hv hs with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, i, hi, h2⟩
        · refine .inl ⟨h1, h2, h3, ?_, List.forall_mem_cons.mpr ⟨hid, h5⟩⟩
          rw [h4, List.map_cons, enqueue_cons]; simp [hq]
        · exact .inr ⟨h1, i, List.mem_cons_of_mem _ hi, h2⟩


theorem queuePortable_some {count : UInt64} {ids : ByteArray} {start terms : Nat} {bits : ByteArray}
    {q : Array Nat} (hv : SupportValid ⟨bits, q⟩) {bits' : ByteArray} {q' : Array Nat}
    (h : Native.Support.queuePortable count ids start terms bits q = some (bits', q')) :
    SupportValid ⟨bits', q'⟩ ∧ bits'.size = bits.size ∧
        q'.toList = enqueue q.toList ((List.range' start terms).map fun i => Native.read ids 4 (4 * i)) ∧
        ∀ i ∈ List.range' start terms, Native.read ids 4 (4 * i) < count.toNat := by
  unfold Native.Support.queuePortable at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · cases h
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
    have hsz : [start:start + terms].size = terms := by simp [Std.Legacy.Range.size]
    rw [hsz] at h
    generalize hR : (forIn (List.range' start terms) ((none, bits, q) : QueueState) _ : Id QueueState) = R at h
    rcases queue_loop count.toNat ids _ bits q _ hR (fun _ _ => rfl) (by omega) hv (by omega) with
      ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, -⟩
    · have h1' : R.run.1 = none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h
      exact ⟨h2, h3, h4, h5⟩
    · have h1' : R.run.1 = some none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h


theorem queuePortable_none {count : UInt64} {ids : ByteArray} {start terms : Nat} {bits : ByteArray}
    {q : Array Nat} (hv : SupportValid ⟨bits, q⟩)
    (h : Native.Support.queuePortable count ids start terms bits q = none) :
    count.toNat > 4294967296 ∨ bits.size < (count.toNat + 7) / 8 ∨ ids.size % 4 ≠ 0 ∨
      terms > 4096 ∨ start > ids.size / 4 ∨ terms > ids.size / 4 - start ∨
      ∃ i ∈ List.range' start terms, count.toNat ≤ Native.read ids 4 (4 * i) := by
  unfold Native.Support.queuePortable at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
    omega
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
    have hsz : [start:start + terms].size = terms := by simp [Std.Legacy.Range.size]
    rw [hsz] at h
    generalize hR : (forIn (List.range' start terms) ((none, bits, q) : QueueState) _ : Id QueueState) = R at h
    rcases queue_loop count.toNat ids _ bits q _ hR (fun _ _ => rfl) (by omega) hv (by omega) with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · have h1' : R.run.1 = none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h
    · exact .inr (.inr (.inr (.inr (.inr (.inr h2)))))


/-- Loop state of `Native.Support.clearPortable`. -/
abbrev ClearState := Option (Option ByteArray) × ByteArray

theorem clear_loop (queue : Array Nat) (L : List Nat) (bits : ByteArray)
    (f : Nat → ClearState → Id (ForInStep ClearState)) {R : ClearState}
    (hR : Id.run (forIn L ((none, bits) : ClearState) f) = R)
    (hf : ∀ i s, f i s =
      if (decide (queue[i]! ≥ 4294967296) || decide (queue[i]! / 8 ≥ s.2.size)) = true then
        pure (ForInStep.done (some none, s.2))
      else pure (ForInStep.yield (none, s.2.set! (queue[i]! / 8)
        (s.2[queue[i]! / 8]! &&& ~~~(1 <<< (queue[i]! % 8).toUInt8))))) :
    (R.1 = none ∧ R.2.size = bits.size ∧
        ∀ x, bit R.2 x = (bit bits x && !decide (x ∈ L.map (queue[·]!)))) ∨
      (R.1 = some none ∧ ∃ i ∈ L, queue[i]! ≥ 4294967296 ∨ queue[i]! / 8 ≥ bits.size) := by
  subst hR
  induction L generalizing bits with
  | nil => exact .inl ⟨rfl, rfl, fun x => by simp⟩
  | cons a L ih =>
    simp only [List.forIn_cons, hf]
    split
    · rename_i hge
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hge
      exact .inr ⟨rfl, a, List.mem_cons_self, hge⟩
    · rename_i hlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hlt
      simp only [pure_bind]
      rcases ih (bits.set! (queue[a]! / 8) (bits[queue[a]! / 8]! &&& ~~~(1 <<< (queue[a]! % 8).toUInt8)))
        with ⟨h1, h2, h3⟩ | ⟨h1, i, hi, h2⟩
      · refine .inl ⟨h1, by simpa using h2, fun x => ?_⟩
        rw [h3, bit_clear _ _ hlt.2]
        simp only [List.map_cons, List.mem_cons]
        by_cases hx : x = queue[a]! <;> simp [hx]
      · exact .inr ⟨h1, i, List.mem_cons_of_mem _ hi, by simpa using h2⟩

theorem clearPortable_some {bits : ByteArray} {queue : Array Nat} {start terms : Nat}
    {bits' : ByteArray} (h : Native.Support.clearPortable bits queue start terms = some bits') :
    bits'.size = bits.size ∧
      ∀ x, bit bits' x = (bit bits x && !decide (x ∈ (List.range' start terms).map (queue[·]!))) := by
  unfold Native.Support.clearPortable at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · cases h
  · have hsz : [start:start + terms].size = terms := by simp [Std.Legacy.Range.size]
    rw [hsz] at h
    generalize hR : (forIn (List.range' start terms) ((none, bits) : ClearState) _ : Id ClearState) = R at h
    rcases clear_loop queue _ bits _ hR (fun _ _ => rfl) with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
    · have h1' : R.run.1 = none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h
      exact ⟨h2, h3⟩
    · have h1' : R.run.1 = some none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h

theorem clearPortable_none {bits : ByteArray} {queue : Array Nat} {start terms : Nat}
    (h : Native.Support.clearPortable bits queue start terms = none) :
    terms > 4096 ∨ start > queue.size ∨ terms > queue.size - start ∨
      ∃ i ∈ List.range' start terms, queue[i]! ≥ 4294967296 ∨ queue[i]! / 8 ≥ bits.size := by
  unfold Native.Support.clearPortable at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    omega
  · have hsz : [start:start + terms].size = terms := by simp [Std.Legacy.Range.size]
    rw [hsz] at h
    generalize hR : (forIn (List.range' start terms) ((none, bits) : ClearState) _ : Id ClearState) = R at h
    rcases clear_loop queue _ bits _ hR (fun _ _ => rfl) with ⟨h1, -⟩ | ⟨-, h2⟩
    · have h1' : R.run.1 = none := h1
      simp only [Id.run_bind, h1', Id.run_pure] at h
      cases h
    · exact .inr (.inr (.inr h2))

theorem zerosPortable_some {out : ByteArray} {count : Nat} {out' : ByteArray}
    (h : Native.Columns.zerosPortable out count = some out') :
    out'.size = out.size + count ∧ bit out' = bit out := by
  unfold Native.Columns.zerosPortable at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · cases h
  · have hsz : [:count].size = count := by simp [Std.Legacy.Range.size]
    rw [hsz, List.forIn_pure_yield_eq_foldl] at h
    simp only [Id.run_bind, Id.run_pure, Option.some.injEq] at h
    subst h
    suffices ∀ (L : List Nat) (b : ByteArray),
        (L.foldl (fun b _ => b.push 0) b).size = b.size + L.length ∧
          bit (L.foldl (fun b _ => b.push 0) b) = bit b by
      simpa using this (List.range' 0 count) out
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro b
      simp only [List.foldl_cons, (ih _).1, (ih _).2, ByteArray.size_push, bit_push, List.length_cons]
      exact ⟨by omega, trivial⟩


theorem zerosPortable_isSome {out : ByteArray} {count : Nat} (h1 : count ≤ 4096)
    (h2 : out.size + count < USize.size) : ∃ out', Native.Columns.zerosPortable out count = some out' := by
  unfold Native.Columns.zerosPortable
  simp only [show ¬ count > 4096 by omega, show ¬ out.size + count ≥ USize.size by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

theorem supportStep_run (op : ByteArray → Array Nat → Option (ByteArray × Array Nat)) (s : Workspace) :
    (Computation.supportStep op).run.run s =
      match op s.support.bits s.support.queue with
      | some (b, q) => (.ok (), { s with support := ⟨b, q⟩ })
      | none => (.error (.representation .index), { s with support := .empty }) := by
  unfold Computation.supportStep
  cases h : op s.support.bits s.support.queue <;> simp [StateT.run, ExceptT.run, ExceptT.mk, h]

theorem allocate_run (limits : Limits) (amount : Nat) (s : Workspace) :
    (Computation.allocate limits amount).run.run s =
      if s.statistics.allocatedBytes + amount + s.table.bytes > limits.packedBytes then
        (.error (.exhausted .packedBytes), s)
      else if amount ≥ USize.size then (.error (.representation .address), s)
      else (.ok (), { s with statistics.allocatedBytes := s.statistics.allocatedBytes + amount }) := by
  simp only [Computation.allocate, run_bind, run_get, run_ite', run_throw, run_set]

/-- A loop of scratch operations runs their `Option` composition; a rejection
empties the scratch and leaves every other field unchanged. -/
theorem steps_run (L : List Nat) (g : Nat → ByteArray → Array Nat → Option (ByteArray × Array Nat))
    (s : Workspace) :
    (forIn L PUnit.unit (fun x _ => do
        Computation.supportStep (g x)
        pure (ForInStep.yield PUnit.unit)) : Computation PUnit).run.run s =
      match L.foldlM (fun p x => g x p.1 p.2) (s.support.bits, s.support.queue) with
      | some (b, q) => (.ok (), { s with support := ⟨b, q⟩ })
      | none => (.error (.representation .index), { s with support := .empty }) := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    rw [List.forIn_cons, run_bind, run_bind, supportStep_run, List.foldlM_cons]
    rcases g a s.support.bits s.support.queue with _ | ⟨b, q⟩
    · rfl
    · simp only [run_pure, Option.bind_eq_bind, Option.bind_some]
      exact ih _

/-- Chunked `Option` loops: an invariant carried by every successful chunk holds at the end. -/
theorem chunks_some {α : Type} (F : α → Nat → Option α) (P : Nat → α → Prop) (C : Nat) (init : α)
    (h0 : P 0 init) (hstep : ∀ k < C, ∀ p p', P k p → F p k = some p' → P (k + 1) p')
    {r : α} (h : (List.range' 0 C).foldlM F init = some r) : P C r := by
  induction C generalizing r with
  | zero => cases h; exact h0
  | succ C ih =>
    rw [List.range'_concat, List.foldlM_append] at h
    simp only [Option.bind_eq_bind] at h
    cases hC : (List.range' 0 C).foldlM F init with
    | none => rw [hC] at h; cases h
    | some p =>
      rw [hC] at h
      simp only [Option.bind_some, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind] at h
      cases hF : F p (0 + 1 * C) with
      | none => rw [hF] at h; cases h
      | some p' =>
        rw [hF] at h
        cases h
        exact hstep C (by omega) p _ (ih (fun k hk => hstep k (by omega)) hC) (by simpa using hF)

/-- Chunked `Option` loops succeed when every chunk succeeds from the invariant. -/
theorem chunks_isSome {α : Type} (F : α → Nat → Option α) (P : Nat → α → Prop) (C : Nat) (init : α)
    (h0 : P 0 init) (hstep : ∀ k < C, ∀ p, P k p → ∃ p', F p k = some p' ∧ P (k + 1) p') :
    ∃ r, (List.range' 0 C).foldlM F init = some r ∧ P C r := by
  induction C with
  | zero => exact ⟨init, rfl, h0⟩
  | succ C ih =>
    obtain ⟨p, hp, hP⟩ := ih (fun k hk => hstep k (by omega))
    obtain ⟨p', hp', hP'⟩ := hstep C (by omega) p hP
    refine ⟨p', ?_, hP'⟩
    rw [List.range'_concat, List.foldlM_append, hp]
    simpa using hp'


/-- Growing the bitmap by `extra` zero bytes in chunks of 4096. -/
theorem zeros_chunks (extra : Nat) (F : ByteArray × Array Nat → Nat → Option (ByteArray × Array Nat))
    (b : ByteArray) (q : Array Nat) {Z : Option (ByteArray × Array Nat)}
    (hZ : (List.range' 0 ((extra + 4095) / 4096)).foldlM F (b, q) = Z)
    (hF : ∀ p x, F p x = (Native.Columns.zerosPortable p.1 (min 4096 (extra - x * 4096))).bind
      fun b => some (b, p.2))
    (hb : b.size + extra < USize.size) :
    ∃ b', Z = some (b', q) ∧ b'.size = b.size + extra ∧ bit b' = bit b := by
  subst hZ
  obtain ⟨r, hr, h1, h2, h3⟩ := chunks_isSome F
    (fun k p => p.2 = q ∧ p.1.size = b.size + min (k * 4096) extra ∧ bit p.1 = bit b)
    ((extra + 4095) / 4096) (b, q) ⟨rfl, by simp, rfl⟩ (by
      rintro k hk ⟨pb, pq⟩ ⟨rfl, hs, hbit⟩
      obtain ⟨out, hout⟩ := zerosPortable_isSome (out := pb) (count := min 4096 (extra - k * 4096))
        (by omega) (by simp only at hs; omega)
      obtain ⟨hsz, hbit'⟩ := zerosPortable_some hout
      refine ⟨(out, pq), by simp [hF, hout], rfl, ?_, hbit'.trans hbit⟩
      simp only at hs ⊢
      omega)
  obtain ⟨rb, rq⟩ := r
  simp only at h1 h2 h3
  subst h1
  exact ⟨rb, hr, by rw [h2]; congr 1; omega, h3⟩

/-- Identifier read by the native queue at a term index. -/
abbrev idAt (support : ByteArray) (i : Nat) : Nat := Native.read support 4 (4 * i)

theorem range_chunk (n k : Nat) (hk : k < (n + 4095) / 4096) :
    List.range' 0 (min (k * 4096) n) ++ List.range' (k * 4096) (min 4096 (n - k * 4096)) =
      List.range' 0 (min ((k + 1) * 4096) n) := by
  have h1 : min (k * 4096) n = k * 4096 := by omega
  have := List.range'_append (s := 0) (m := k * 4096) (n := min 4096 (n - k * 4096)) (step := 1)
  simp only [Nat.zero_add, Nat.one_mul] at this
  rw [h1, this]
  congr 1
  omega

/-- Queueing a support in chunks of 4096 terms. -/
theorem queue_chunks (count : UInt64) (support : ByteArray)
    (F : ByteArray × Array Nat → Nat → Option (ByteArray × Array Nat))
    (b : ByteArray) (q : Array Nat) {Z : Option (ByteArray × Array Nat)}
    (hZ : (List.range' 0 ((support.size / 4 + 4095) / 4096)).foldlM F (b, q) = Z)
    (hF : ∀ p x, F p x = Native.Support.queuePortable count support (x * 4096)
      (min 4096 (support.size / 4 - x * 4096)) p.1 p.2)
    (hv : SupportValid ⟨b, q⟩) {r : ByteArray × Array Nat} (h : Z = some r) :
    SupportValid ⟨r.1, r.2⟩ ∧ r.1.size = b.size ∧
      r.2.toList = enqueue q.toList ((List.range' 0 (support.size / 4)).map (idAt support)) ∧
      ∀ i < support.size / 4, idAt support i < count.toNat := by
  subst hZ
  have := chunks_some F
    (fun k p => SupportValid ⟨p.1, p.2⟩ ∧ p.1.size = b.size ∧
      p.2.toList = enqueue q.toList ((List.range' 0 (min (k * 4096) (support.size / 4))).map (idAt support)) ∧
      ∀ i < min (k * 4096) (support.size / 4), idAt support i < count.toNat)
    _ (b, q) ⟨hv, rfl, by simp, by simp⟩ (by
      rintro k hk ⟨pb, pq⟩ ⟨rb, rq⟩ ⟨hv', hs, hq, hlt⟩ hk'
      simp only [hF] at hk'
      obtain ⟨h1, h2, h3, h4⟩ := queuePortable_some hv' hk'
      refine ⟨h1, h2.trans hs, ?_, fun i hi => ?_⟩
      · simp only at hq ⊢
        rw [h3, hq, ← enqueue_append, ← List.map_append, range_chunk _ _ hk]
      · by_cases hi' : i < min (k * 4096) (support.size / 4)
        · exact hlt i hi'
        · exact h4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)) h
  obtain ⟨h1, h2, h3, h4⟩ := this
  have hmin : min ((support.size / 4 + 4095) / 4096 * 4096) (support.size / 4) = support.size / 4 := by
    omega
  refine ⟨h1, h2, ?_, fun i hi => h4 i (by omega)⟩
  rw [h3, hmin]

/-- Queueing succeeds when the bitmap covers the arena and every identifier is in the arena. -/
theorem queue_chunks_isSome (count : UInt64) (support : ByteArray)
    (F : ByteArray × Array Nat → Nat → Option (ByteArray × Array Nat))
    (b : ByteArray) (q : Array Nat) {Z : Option (ByteArray × Array Nat)}
    (hZ : (List.range' 0 ((support.size / 4 + 4095) / 4096)).foldlM F (b, q) = Z)
    (hF : ∀ p x, F p x = Native.Support.queuePortable count support (x * 4096)
      (min 4096 (support.size / 4 - x * 4096)) p.1 p.2)
    (hv : SupportValid ⟨b, q⟩)
    (hc : count.toNat ≤ 4294967296) (hs : (count.toNat + 7) / 8 ≤ b.size) (h4 : support.size % 4 = 0)
    (hids : ∀ i < support.size / 4, idAt support i < count.toNat) : ∃ r, Z = some r := by
  subst hZ
  obtain ⟨r, hr, -⟩ := chunks_isSome F
    (fun _ p => SupportValid ⟨p.1, p.2⟩ ∧ p.1.size = b.size) ((support.size / 4 + 4095) / 4096)
    (b, q) ⟨hv, rfl⟩ (by
      rintro k hk ⟨pb, pq⟩ ⟨hv', hsz⟩
      simp only at hv' hsz ⊢
      simp only [hF]
      cases hF : Native.Support.queuePortable count support (k * 4096)
          (min 4096 (support.size / 4 - k * 4096)) pb pq with
      | none =>
        exfalso
        rcases queuePortable_none hv' hF with h | h | h | h | h | h | ⟨i, hi, h⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · rw [List.mem_range'_1] at hi
          exact absurd (hids i (by omega)) (Nat.not_lt.mpr h)
      | some p' =>
        obtain ⟨h1, h2, -⟩ := queuePortable_some hv' hF
        exact ⟨p', rfl, h1, h2.trans hsz⟩)
  exact ⟨r, hr⟩

/-- Clearing the queued bits in chunks of 4096 entries clears the whole valid bitmap. -/
theorem clear_chunks (F : ByteArray × Array Nat → Nat → Option (ByteArray × Array Nat))
    (b : ByteArray) (q : Array Nat) {Z : Option (ByteArray × Array Nat)}
    (hZ : (List.range' 0 ((q.size + 4095) / 4096)).foldlM F (b, q) = Z)
    (hF : ∀ p x, F p x =
      (Native.Support.clearPortable p.1 p.2 (x * 4096) (min 4096 (q.size - x * 4096))).bind
        fun b => some (b, p.2))
    (hv : SupportValid ⟨b, q⟩) :
    ∃ b', Z = some (b', q) ∧ b'.size = b.size ∧ ∀ x, bit b' x = false := by
  subst hZ
  obtain ⟨r, hr, h1, h2, h3⟩ := chunks_isSome F
    (fun k p => p.2 = q ∧ p.1.size = b.size ∧
      ∀ x, bit p.1 x = (bit b x && !decide (x ∈ (List.range' 0 (min (k * 4096) q.size)).map (q[·]!))))
    ((q.size + 4095) / 4096) (b, q) ⟨rfl, rfl, fun x => by simp⟩ (by
      rintro k hk ⟨pb, pq⟩ ⟨hq, hsz, hbit⟩
      simp only at hq hsz hbit ⊢
      subst pq
      simp only [hF]
      cases hF : Native.Support.clearPortable pb q (k * 4096) (min 4096 (q.size - k * 4096)) with
      | none =>
        exfalso
        rcases clearPortable_none hF with h | h | h | ⟨i, hi, h⟩
        · omega
        · omega
        · omega
        rw [List.mem_range'_1] at hi
        have hmem : q[i]! ∈ q := by
          rw [getElem!_pos q i (by omega)]; exact Array.getElem_mem _
        rcases h with h | h
        · exact absurd (hv.bound _ hmem) (Nat.not_lt.mpr h)
        · have := bit_lt (hv.queued _ hmem)
          simp only at this
          omega
      | some b' =>
        obtain ⟨h1, h2⟩ := clearPortable_some hF
        refine ⟨(b', q), rfl, rfl, h1.trans hsz, fun x => ?_⟩
        simp only
        rw [h2, hbit, ← range_chunk _ _ hk, List.map_append]
        simp only [List.mem_append, Bool.decide_or, Bool.not_or, Bool.and_assoc])
  obtain ⟨rb, rq⟩ := r
  simp only at h1 h2 h3
  subst rq
  refine ⟨rb, hr, h2, fun x => ?_⟩
  rw [h3, show min ((q.size + 4095) / 4096 * 4096) q.size = q.size by omega]
  cases hx : bit b x
  · rfl
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (hv.marked x hx)
    simp only at hi
    simp only [Bool.true_and, Bool.not_eq_false', decide_eq_true_eq, List.mem_map, List.mem_range'_1]
    exact ⟨i, by omega, getElem!_pos q i hi⟩


theorem valid_of_bit {b b' : ByteArray} {q : Array Nat} (hv : SupportValid ⟨b, q⟩)
    (h : bit b' = bit b) : SupportValid ⟨b', q⟩ :=
  ⟨fun id hid => h ▸ hv.queued id hid, fun id hid => hv.marked id (h ▸ hid), hv.nodup, hv.bound⟩

@[simp] theorem range_size (n : Nat) : [:n].size = n := by simp [Std.Legacy.Range.size]

theorem ids_eq (support : ByteArray) :
    ids support = (List.range' 0 (support.size / 4)).map (idAt support) := by
  rw [ids, List.range_eq_range']
  congr 1
  funext i
  rw [read_toNat]
  simp [Width.bytes, idAt, Nat.mul_comm]

theorem ids_lt {support : ByteArray} {count : Nat}
    (h : ∀ i < support.size / 4, idAt support i < count.toUInt64.toNat) :
    ∀ id ∈ ids support, id < count := by
  intro id hid
  rw [ids_eq, List.mem_map] at hid
  obtain ⟨i, hi, rfl⟩ := hid
  have := h i (by have := (List.mem_range'_1.mp hi).2; omega)
  have : count.toUInt64.toNat ≤ count := by simp [Nat.toUInt64, Nat.mod_le]
  omega

public section

/-- A successful `queueSupport` on valid scratch appends the support's identifiers that are not
yet queued, in first-occurrence order, keeps the scratch valid, has checked every support
identifier against the arena, leaves the table unchanged and charges only the bitmap growth,
to work and to allocation. -/
theorem queueSupport_ok {limits : Limits} {support : ByteArray} {s s' : Workspace}
    (hv : SupportValid s.support)
    (h : (Computation.queueSupport limits support).run.run s = (.ok (), s')) :
    SupportValid s'.support ∧
      s'.support.queue.toList = enqueue s.support.queue.toList (ids support) ∧
      (∀ id ∈ ids support, id < s.table.count) ∧
      s'.table = s.table ∧
      s'.statistics = { s.statistics with
        work := s.statistics.work + growth s support
        allocatedBytes := s.statistics.allocatedBytes + growth s support } := by
  unfold Computation.queueSupport at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', run_ite', run_bind, run_get, run_throw, run_pure,
    spend_run, allocate_run, steps_run, range_size] at h
  by_cases h4 : support.size % 4 = 0
  swap
  · simp only [h4, bne_iff_ne, ne_eq, not_false_eq_true, ite_true] at h; cases h
  have h4' : (support.size % 4 != 0) = false := by simp [h4]
  simp only [h4', Bool.false_eq_true, ite_false] at h
  by_cases he : support.size = 0
  · have : support.isEmpty = true := by simp [ByteArray.isEmpty, he]
    simp only [this, ite_true] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨hv, by simp [ids, he], by simp [ids, he], rfl, by simp [growth, he]⟩
  have he' : support.isEmpty = false := by simp [ByteArray.isEmpty, he]
  simp only [he', Bool.false_eq_true, ite_false] at h
  by_cases hu : (s.table.count + 7) / 8 ≥ USize.size
  · simp only [hu, ite_true] at h; cases h
  simp only [hu, ite_false] at h
  by_cases hg : s.support.bits.size < (s.table.count + 7) / 8
  · simp only [hg, ite_true] at h
    by_cases hw : s.statistics.work + ((s.table.count + 7) / 8 - s.support.bits.size) > limits.work
    · simp only [hw, ite_true] at h; cases h
    simp only [hw, ite_false] at h
    by_cases hp : s.statistics.allocatedBytes + ((s.table.count + 7) / 8 - s.support.bits.size) +
        s.table.bytes > limits.packedBytes
    · simp only [hp, ite_true] at h; cases h
    have hx : ¬ ((s.table.count + 7) / 8 - s.support.bits.size ≥ USize.size) := by omega
    simp only [hp, hx, ite_false] at h
    generalize hZ : List.foldlM (m := Option) _ (s.support.bits, s.support.queue)
      (List.range' 0 (((s.table.count + 7) / 8 - s.support.bits.size + 4095) / 4096)) = Z at h
    obtain ⟨b', rfl, hsz, hbit⟩ := zeros_chunks _ _ _ _ hZ (fun p x => by split <;> rfl) (by omega)
    simp only at h
    generalize hQ : List.foldlM (m := Option) _ (b', s.support.queue)
      (List.range' 0 ((support.size / 4 + 4095) / 4096)) = Q at h
    rcases Q with _ | ⟨b2, q2⟩
    · cases h
    simp only at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨h1, -, h3, h4⟩ := queue_chunks _ _ _ _ _ hQ (fun p x => by split <;> rfl)
      (valid_of_bit hv hbit) rfl
    exact ⟨h1, by rw [h3, ids_eq], ids_lt h4, rfl, by simp [growth, he]⟩
  · simp only [hg, ite_false] at h
    generalize hQ : List.foldlM (m := Option) _ (s.support.bits, s.support.queue)
      (List.range' 0 ((support.size / 4 + 4095) / 4096)) = Q at h
    rcases Q with _ | ⟨b2, q2⟩
    · cases h
    simp only at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨h1, -, h3, h4⟩ := queue_chunks _ _ _ _ _ hQ (fun p x => by split <;> rfl) hv rfl
    refine ⟨h1, by rw [h3, ids_eq], ids_lt h4, rfl, ?_⟩
    simp only [growth, he, ite_false, show (s.table.count + 7) / 8 - s.support.bits.size = 0 by omega,
      Nat.add_zero]


/-- On valid scratch, a support of whole u32 words whose identifiers are in an arena of at
most `2^32` identifiers can only fail `queueSupport` by exhausting an allowance. -/
theorem queueSupport_error {limits : Limits} {support : ByteArray} {s s' : Workspace} {e : ComputeError}
    (hv : SupportValid s.support) (h4 : support.size % 4 = 0)
    (hids : ∀ id ∈ ids support, id < s.table.count) (hc : s.table.count ≤ 4294967296)
    (h : (Computation.queueSupport limits support).run.run s = (.error e, s')) :
    e = .exhausted .work ∨ e = .exhausted .packedBytes := by
  have hu : (s.table.count + 7) / 8 < USize.size := by have := USize.le_size; omega
  have hcount : s.table.count.toUInt64.toNat = s.table.count := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  have hids' : ∀ i < support.size / 4, idAt support i < s.table.count.toUInt64.toNat := fun i hi => by
    rw [hcount]
    exact hids _ (by rw [ids_eq]; exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  unfold Computation.queueSupport at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', run_ite', run_bind, run_get, run_throw, run_pure,
    spend_run, allocate_run, steps_run, range_size] at h
  have h4' : (support.size % 4 != 0) = false := by simp [h4]
  simp only [h4', Bool.false_eq_true, ite_false] at h
  by_cases he : support.size = 0
  · have : support.isEmpty = true := by simp [ByteArray.isEmpty, he]
    simp only [this, ite_true] at h
    cases h
  have he' : support.isEmpty = false := by simp [ByteArray.isEmpty, he]
  have hu' : ¬ (s.table.count + 7) / 8 ≥ USize.size := by omega
  simp only [he', Bool.false_eq_true, ite_false, hu'] at h
  by_cases hg : s.support.bits.size < (s.table.count + 7) / 8
  · simp only [hg, ite_true] at h
    by_cases hw : s.statistics.work + ((s.table.count + 7) / 8 - s.support.bits.size) > limits.work
    · simp only [hw, ite_true] at h; cases h; exact .inl rfl
    simp only [hw, ite_false] at h
    by_cases hp : s.statistics.allocatedBytes + ((s.table.count + 7) / 8 - s.support.bits.size) +
        s.table.bytes > limits.packedBytes
    · simp only [hp, ite_true] at h; cases h; exact .inr rfl
    have hx : ¬ ((s.table.count + 7) / 8 - s.support.bits.size ≥ USize.size) := by omega
    simp only [hp, hx, ite_false] at h
    generalize hZ : List.foldlM (m := Option) _ (s.support.bits, s.support.queue)
      (List.range' 0 (((s.table.count + 7) / 8 - s.support.bits.size + 4095) / 4096)) = Z at h
    obtain ⟨b', rfl, hsz, hbit⟩ := zeros_chunks _ _ _ _ hZ (fun p x => by split <;> rfl) (by omega)
    simp only at h
    generalize hQ : List.foldlM (m := Option) _ (b', s.support.queue)
      (List.range' 0 ((support.size / 4 + 4095) / 4096)) = Q at h
    obtain ⟨r, rfl⟩ := queue_chunks_isSome _ _ _ _ _ hQ (fun p x => by split <;> rfl)
      (valid_of_bit hv hbit) (by omega) (by omega) h4 hids'
    cases h
  · simp only [hg, ite_false] at h
    generalize hQ : List.foldlM (m := Option) _ (s.support.bits, s.support.queue)
      (List.range' 0 ((support.size / 4 + 4095) / 4096)) = Q at h
    obtain ⟨r, rfl⟩ := queue_chunks_isSome _ _ _ _ _ hQ (fun p x => by split <;> rfl) hv
      (by omega) (by omega) h4 hids'
    cases h


theorem run_modify (f : Workspace → Workspace) (s : Workspace) :
    (modify f : Computation PUnit).run.run s = (.ok (), f s) := rfl

/-- The outcome of `resetSupport` on valid scratch. -/
theorem resetSupport_run {limits : Limits} {s s' : Workspace} {r : Except ComputeError Unit}
    (hv : SupportValid s.support)
    (h : (Computation.resetSupport limits).run.run s = (r, s')) :
    (r = .ok () ∧ s'.support.queue = #[] ∧ (∀ x, bit s'.support.bits x = false) ∧
      s'.support.bits.size = s.support.bits.size ∧ s'.table = s.table ∧
      s'.statistics = { s.statistics with work := s.statistics.work + s.support.queue.size }) ∨
    (r = .error (.exhausted .work) ∧ s' = s) := by
  unfold Computation.resetSupport at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', run_bind, run_get,
    spend_run, steps_run, range_size, run_modify] at h
  by_cases hw : s.statistics.work + s.support.queue.size > limits.work
  · simp only [hw, ite_true] at h
    cases h
    exact .inr ⟨rfl, rfl⟩
  simp only [hw, ite_false] at h
  generalize hZ : List.foldlM (m := Option) _ (s.support.bits, s.support.queue)
    (List.range' 0 ((s.support.queue.size + 4095) / 4096)) = Z at h
  obtain ⟨b', rfl, hsz, hbit⟩ := clear_chunks _ _ _ hZ (fun p x => by split <;> rfl) hv
  simp only at h
  obtain ⟨rfl, rfl⟩ := h
  exact .inl ⟨rfl, rfl, hbit, hsz, rfl, rfl⟩

/-- After a successful reset the scratch is valid, empty and every bit is clear. -/
theorem resetSupport_ok {limits : Limits} {s s' : Workspace} (hv : SupportValid s.support)
    (h : (Computation.resetSupport limits).run.run s = (.ok (), s')) :
    SupportValid s'.support ∧ s'.support.queue = #[] ∧ (∀ x, bit s'.support.bits x = false) ∧
      s'.support.bits.size = s.support.bits.size ∧ s'.table = s.table ∧
      s'.statistics = { s.statistics with work := s.statistics.work + s.support.queue.size } := by
  rcases resetSupport_run hv h with ⟨-, hq, hb, hsz, ht, hs⟩ | ⟨h1, -⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, hq, hb, hsz, ht, hs⟩
    · intro id hid; rw [hq] at hid; simp at hid
    · intro id hid; rw [hb] at hid; cases hid
    · rw [hq]; simp
    · intro id hid; rw [hq] at hid; simp at hid
  · cases h1

/-- On valid scratch, a reset fails only by exhausting the work allowance, and then
changes nothing. -/
theorem resetSupport_error {limits : Limits} {s s' : Workspace} {e : ComputeError}
    (hv : SupportValid s.support)
    (h : (Computation.resetSupport limits).run.run s = (.error e, s')) :
    e = .exhausted .work ∧ s' = s := by
  rcases resetSupport_run hv h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · cases h1
  · cases h1; exact ⟨rfl, h2⟩


/-- The empty scratch is valid. -/
theorem valid_empty : SupportValid SupportWorkspace.empty := by
  refine ⟨fun id h => by simp [SupportWorkspace.empty] at h, fun id h => ?_, by simp [SupportWorkspace.empty],
    fun id h => by simp [SupportWorkspace.empty] at h⟩
  exfalso
  have := bit_lt h
  simp [SupportWorkspace.empty] at this

/-- After queueing, every queued identifier is in the arena if every previously queued one was. -/
theorem queueSupport_lt {limits : Limits} {support : ByteArray} {s s' : Workspace}
    (hv : SupportValid s.support) (hlt : ∀ id ∈ s.support.queue, id < s.table.count)
    (h : (Computation.queueSupport limits support).run.run s = (.ok (), s')) :
    ∀ id ∈ s'.support.queue, id < s'.table.count := by
  obtain ⟨-, hq, hids, ht, -⟩ := queueSupport_ok hv h
  intro id hid
  rw [ht]
  rw [Array.mem_def, hq, mem_enqueue] at hid
  rcases hid with hid | hid
  · exact hlt id (Array.mem_def.mpr hid)
  · exact hids id hid

/-- Sorting the queued identifiers of valid scratch yields the distinct queued identifiers in
strictly decreasing term order, and leaves valid scratch holding them. -/
theorem sortSupport_columns {context : Context} {limits : Limits} {s s' : Workspace}
    {out : Array Nat} (hT : Coherent s.table context.variables) (hv : SupportValid s.support)
    (hlt : ∀ id ∈ s.support.queue, id < s.table.count)
    (h : (Computation.sortSupport context limits).run.run s = (.ok out, s')) :
    (∀ id, id ∈ out ↔ id ∈ s.support.queue) ∧ out.toList.Nodup ∧
      (∀ i j (hij : i < j) (hj : j < out.size),
        (order context).toSyn (mono s.table context.variables out[j]) <
          (order context).toSyn (mono s.table context.variables (out[i]'(by omega)))) ∧
      SupportValid s'.support ∧ s'.support.queue = out ∧ s'.table = s.table := by
  have hp := sortSupport_perm hT h
  obtain ⟨ht, -, hb, hq⟩ := sortSupport_state h
  have hmem : ∀ id, id ∈ out ↔ id ∈ s.support.queue := fun id => by
    rw [Array.mem_def, Array.mem_def]; exact hp.mem_iff
  have hnd : out.toList.Nodup := hp.nodup_iff.mpr hv.nodup
  refine ⟨hmem, hnd, fun i j hij hj => sortSupport_decreasing hT h
    (nodup_vec hT (fun id hid => hlt id (Array.mem_def.mpr hid)) hv.nodup) hij hj, ?_, hq, ht⟩
  rw [show s'.support = ⟨s.support.bits, out⟩ by rw [← hb, ← hq]]
  exact ⟨fun id hid => hv.queued id ((hmem id).mp hid), fun id hid => (hmem id).mpr (hv.marked id hid),
    hnd, fun id hid => hv.bound id ((hmem id).mp hid)⟩

/-- info: 'HexGroebnerTheory.Refines.Support.queueSupport_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queueSupport_ok

/-- info: 'HexGroebnerTheory.Refines.Support.queueSupport_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queueSupport_error

/-- info: 'HexGroebnerTheory.Refines.Support.resetSupport_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resetSupport_ok

/-- info: 'HexGroebnerTheory.Refines.Support.resetSupport_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resetSupport_error

/-- info: 'HexGroebnerTheory.Refines.Support.valid_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_empty

/-- info: 'HexGroebnerTheory.Refines.Support.sortSupport_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortSupport_columns

end

end HexGroebnerTheory.Refines.Support
