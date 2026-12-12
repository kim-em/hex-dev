/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Sort
public import HexGroebner.ColumnMap
import all HexGroebner.ColumnMap
import all HexGroebner.Runtime
import all HexGroebner.Native
import all HexGroebner.Packed
import all HexGroebnerTheory.Refines.Sort
import all Init.Data.Nat.Power2.Basic

/-! Column maps built by the hash-map and open-addressed routes represent their columns.

For distinct columns, a successful `ColumnMap.buildHash` (`buildHash_ok`) and a successful
`ColumnMap.index` (`index_ok`) return a map whose `get?` sends each identifier exactly to its
position in the column array (`Represents`), changing only the work and allocation counters
(`Charges`). The open-addressed route is linear probing: `Table` is the slot invariant after
each insertion, and `table_represents` shows that `Native.Columns.lookup`, bounded by the
recorded probe count, finds every inserted column and rejects every other identifier. An
index build that hits a chain longer than 64 probes falls back to `buildHash`. The private
zero initializer `ColumnMap.zeros` returns all-zero bytes of the requested size without
changing the state (`zeros_ok`) and succeeds below the address bound (`zeros_succeeds`).
The theorems about private builders are reached with `import all`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Columns
open Hex Hex.Groebner

/-- A column map represents a column array: each identifier maps to its position. -/
def Represents (m : ColumnMap) (columns : Array Nat) : Prop :=
  ∀ id k, m.get? id = some k ↔ ∃ h : k < columns.size, columns[k] = id

/-- Geometry of a column map that translation relies on: packed positions are whole u32
words. -/
def Aligned : ColumnMap → Prop
  | .packed positions => positions.size % 4 = 0
  | _ => True

/-- A step changes only the work and allocation counters. -/
def Charges (s s' : Workspace) : Prop :=
  s'.table = s.table ∧ s'.support = s.support ∧
    s'.statistics = { s.statistics with
      work := s'.statistics.work
      allocatedBytes := s'.statistics.allocatedBytes }

theorem Charges.refl (s : Workspace) : Charges s s := ⟨rfl, rfl, rfl⟩

theorem Charges.trans {s s' s'' : Workspace} (h : Charges s s') (h' : Charges s' s'') :
    Charges s s'' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨h1'.trans h1, h2'.trans h2, ?_⟩
  rw [h3', h3]

/-- A successful `spend` only charges work. -/
theorem spend_charges {limits : Limits} {amount : Nat} {s s' : Workspace} {u : Unit}
    (h : (Computation.spend limits amount).run.run s = (.ok u, s')) : Charges s s' := by
  rw [spend_run] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- A successful `allocate` only charges allocation. -/
theorem allocate_charges {limits : Limits} {amount : Nat} {s s' : Workspace} {u : Unit}
    (h : (Computation.allocate limits amount).run.run s = (.ok u, s')) : Charges s s' := by
  unfold Computation.allocate at h
  simp only [run_bind, run_get, run_ite', run_throw, run_set] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩

end HexGroebnerTheory.Refines.Columns

end

namespace HexGroebnerTheory.Refines.Columns
open Hex Hex.Groebner

/-- Ok-only invariant rule for a `forIn` over `List.range' a t` in `Computation`. -/
theorem loop_ok {β : Type} (N : Nat) (f : Nat → β → Computation (ForInStep β))
    (I : Nat → β → Workspace → Prop) (D : β → Workspace → Prop)
    (yield : ∀ j b s b' s', j < N → I j b s → (f j b).run.run s = (.ok (.yield b'), s') →
      I (j + 1) b' s')
    (done : ∀ j b s b' s', j < N → I j b s → (f j b).run.run s = (.ok (.done b'), s') → D b' s') :
    ∀ (t a : Nat) (b : β) (s : Workspace) (r : β) (s' : Workspace), a + t ≤ N → I a b s →
      (forIn (List.range' a t) b f).run.run s = (.ok r, s') → I (a + t) r s' ∨ D r s' := by
  intro t
  induction t with
  | zero => intro a b s r s' _ hI h; cases h; exact .inl hI
  | succ t ih =>
    intro a b s r s' hN hI h
    rw [List.range'_succ, List.forIn_cons, run_bind] at h
    revert h
    rcases hf : (f a b).run.run s with ⟨_ | ⟨b' | b'⟩, s₁⟩
    · intro h; cases h
    · intro h; cases h; exact .inr (done _ _ _ _ _ (by omega) hI hf)
    · intro h
      rcases ih (a + 1) b' s₁ r s' (by omega) (yield _ _ _ _ _ (by omega) hI hf) h with h | h
      · exact .inl (by rwa [show a + 1 + t = a + (t + 1) by omega] at h)
      · exact .inr h

/-- Postcondition of one loop step: a continuing step re-establishes the invariant at
the next index, an early exit establishes the exit condition. -/
def After {β : Type} (I : Nat → β → Workspace → Prop) (D : β → Workspace → Prop) (j : Nat) :
    ForInStep β → Workspace → Prop
  | .yield b, s => I (j + 1) b s
  | .done b, s => D b s

/-- `loop_ok` with a single step obligation. -/
theorem loop_step {β : Type} (N : Nat) (f : Nat → β → Computation (ForInStep β))
    (I : Nat → β → Workspace → Prop) (D : β → Workspace → Prop)
    (step : ∀ j b s x s', j < N → I j b s → (f j b).run.run s = (.ok x, s') → After I D j x s')
    (t a : Nat) (b : β) (s : Workspace) (r : β) (s' : Workspace) (ht : a + t ≤ N) (hI : I a b s)
    (h : (forIn (List.range' a t) b f).run.run s = (.ok r, s')) : I (a + t) r s' ∨ D r s' :=
  loop_ok N f I D (fun j b s _ s' hj hI hf => step j b s _ s' hj hI hf)
    (fun j b s _ s' hj hI hf => step j b s _ s' hj hI hf) t a b s r s' ht hI h

theorem pushZeros (out : ByteArray) (l : List Nat) :
    (l.foldl (fun o _ => o.push 0) out).size = out.size + l.length ∧
      ((∀ i : Nat, out[i]! = 0) → ∀ i : Nat, (l.foldl (fun o _ => o.push 0) out)[i]! = 0) := by
  induction l generalizing out with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [(ih _).1, ByteArray.size_push]; omega, fun h => (ih _).2 fun i => ?_⟩
    rw [ByteArray.getElem!_push]; split <;> simp [h]

theorem zerosPortable_eq (out : ByteArray) (count : Nat) :
    Native.Columns.zerosPortable out count =
      if count > 4096 ∨ out.size + count ≥ USize.size then none
      else some ((List.range' 0 count).foldl (fun o _ => o.push 0) out) := by
  unfold Native.Columns.zerosPortable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, Bool.or_eq_true, decide_eq_true_eq]
  split
  · rfl
  · simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
    rfl

theorem zerosPortable_some {out : ByteArray} {count : Nat} {next : ByteArray}
    (h : Native.Columns.zerosPortable out count = some next) :
    next.size = out.size + count ∧ ((∀ i : Nat, out[i]! = 0) → ∀ i : Nat, next[i]! = 0) := by
  rw [zerosPortable_eq] at h
  split at h
  · cases h
  · cases h
    have := pushZeros out (List.range' 0 count)
    simpa using this

theorem zeros_eq (size : Nat) (native : Bool) :
    ColumnMap.zeros size native = ColumnMap.zeros size false := by
  unfold ColumnMap.zeros
  simp only [Native.Columns.zeros, ite_self]

/-- A successful zero initializer leaves the state unchanged and returns `size` zero bytes. -/
theorem zeros_ok {size : Nat} {native : Bool} {s s' : Workspace} {out : ByteArray}
    (h : (ColumnMap.zeros size native).run.run s = (.ok out, s')) :
    s' = s ∧ out.size = size ∧ ∀ i : Nat, out[i]! = 0 := by
  rw [zeros_eq] at h
  unfold ColumnMap.zeros at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Bool.false_eq_true, ite_false] at h
  rw [run_bind] at h
  split at h
  · rename_i r s₁ hl
    simp only [run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    have key := loop_ok ((size + 4095) / 4096) _
      (fun j (b : ByteArray) s₁ => s₁ = s ∧ b.size = min (j * 4096) size ∧ ∀ i : Nat, b[i]! = 0)
      (fun _ _ => False)
      (fun j b s₁ b' s₂ hj hI hf => by
        obtain ⟨rfl, hsz, hz⟩ := hI
        revert hf
        split
        · rename_i next hn
          intro hf
          simp only [run_pure] at hf
          obtain ⟨rfl, rfl⟩ := hf
          obtain ⟨h1, h2⟩ := zerosPortable_some hn
          refine ⟨rfl, ?_, h2 hz⟩
          rw [h1, hsz]
          have : j * 4096 < size := by omega
          rw [Nat.min_eq_left (by omega : j * 4096 ≤ size)]
          omega
        · intro hf
          simp only [run_bind, run_throw] at hf
          cases hf)
      (fun j b s₁ b' s₂ hj hI hf => by
        revert hf
        split
        · intro hf; simp only [run_pure] at hf; cases hf
        · intro hf; simp only [run_bind, run_throw] at hf; cases hf)
      ((size + 4095) / 4096) 0 _ s _ _ (by omega)
      ⟨rfl, by simp only [Nat.zero_mul, Nat.zero_min]; rfl,
        fun i => getElem!_neg _ _ (by show ¬ i < 0; omega)⟩ hl
    rcases key with ⟨rfl, hsz, hz⟩ | h
    · refine ⟨rfl, ?_, hz⟩
      rw [hsz]; omega
    · exact h.elim
  · cases h

theorem zeros_loop (size : Nat) (s : Workspace) (f : Nat → ByteArray → Computation (ForInStep ByteArray))
    (hf : ∀ j acc n, Native.Columns.zerosPortable acc (min 4096 (size - j * 4096)) = some n →
      (f j acc).run.run s = (.ok (.yield n), s)) (h : size < USize.size) :
    ∀ t a (b : ByteArray), a + t ≤ (size + 4095) / 4096 → b.size = min (a * 4096) size →
      ∃ r, (forIn (List.range' a t) b f).run.run s = (.ok r, s) := by
  intro t
  induction t with
  | zero => intro a b _ _; exact ⟨b, rfl⟩
  | succ t ih =>
    intro a b ht hb
    rw [List.range'_succ, List.forIn_cons, run_bind]
    have ha : a * 4096 < size := by omega
    have hc : ¬ (min 4096 (size - a * 4096) > 4096 ∨
        b.size + min 4096 (size - a * 4096) ≥ USize.size) := by omega
    have hz := zerosPortable_eq b (min 4096 (size - a * 4096))
    simp only [hc, ite_false] at hz
    rw [hf a b _ hz]
    exact ih (a + 1) _ (by omega) (by rw [(pushZeros b _).1, hb, List.length_range']; omega)

theorem bind_pure_ok {α : Type} (x : Computation α) (s : Workspace)
    (h : ∃ r, x.run.run s = (.ok r, s)) : ∃ r, (x >>= fun r => pure r).run.run s = (.ok r, s) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [run_bind, hr]; rfl⟩

/-- The zero initializer succeeds below the address bound. -/
theorem zeros_succeeds (size : Nat) (native : Bool) (s : Workspace) (h : size < USize.size) :
    ∃ out, (ColumnMap.zeros size native).run.run s = (.ok out, s) := by
  rw [zeros_eq]
  unfold ColumnMap.zeros
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Bool.false_eq_true, ite_false]
  refine bind_pure_ok _ s ?_
  refine zeros_loop size s _ ?_ h _ 0 _ (by omega) ?_
  · intro j acc n hn
    simp only [hn]
    rfl
  · simp only [Nat.zero_mul, Nat.zero_min]; rfl

theorem hash_fold (columns : Array Nat) (hnd : columns.toList.Nodup) (n : Nat)
    (hn : n ≤ columns.size) (id k : Nat) :
    ((List.range' 0 n).foldl (fun (acc : Std.HashMap Nat Nat) i => acc.insert columns[i]! i) ∅)[id]? =
        some k ↔ k < n ∧ columns[k]! = id := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.HashMap.getElem?_insert, Nat.zero_add, Nat.one_mul]
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, heq⟩
      · rintro ⟨hk, hkid⟩
        by_contra hne
        have hk' : k < n := by omega
        rw [getElem!_pos columns k (by omega)] at hkid
        rw [getElem!_pos columns n (by omega)] at heq
        have := (List.Nodup.getElem_inj_iff hnd (i := k) (j := n) (hi := by simp; omega)
          (hj := by simp; omega)).mp (by simp [hkid, heq])
        omega
    · rename_i hne
      rw [ih (by omega)]
      constructor
      · rintro ⟨hk, h⟩; exact ⟨by omega, h⟩
      · rintro ⟨hk, h⟩
        refine ⟨?_, h⟩
        by_contra hk'
        have : k = n := by omega
        subst this
        simp_all

/-- A successful hash-map build on distinct columns represents them, charging only work. -/
theorem buildHash_ok {limits : Limits} {columns : Array Nat} {s s' : Workspace} {m : ColumnMap}
    (h : (ColumnMap.buildHash limits columns).run.run s = (.ok m, s'))
    (hnd : columns.toList.Nodup) : Represents m columns ∧ Aligned m ∧ Charges s s' := by
  unfold ColumnMap.buildHash at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, run_bind] at h
  revert h
  rcases hs : (Computation.spend limits columns.size).run.run s with ⟨_ | u, s₁⟩
  · intro h; cases h
  · intro h
    simp only [run_pure] at h
    cases h
    refine ⟨fun id k => ?_, trivial, spend_charges hs⟩
    simp only [ColumnMap.get?]
    rw [hash_fold columns hnd _ (Nat.le_refl _)]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨hk, by rwa [getElem!_pos columns k hk] at h⟩
    · rintro ⟨hk, h⟩; exact ⟨hk, by rwa [getElem!_pos columns k hk]⟩

/-- The u32 word at a word index. -/
def word (S : ByteArray) (w : Nat) : Nat := Native.read S 4 (w * 4)

theorem read_word (S : ByteArray) (w : Nat) : (Packed.read .u32 S w).toNat = word S w :=
  read_toNat .u32 S w

theorem word_set (S : ByteArray) (i j : Nat) (v : UInt64) (h : i * 4 + 4 ≤ S.size) :
    word (Packed.set .u32 S i v) j = if i = j then v.toNat % 2 ^ 32 else word S j := by
  unfold word Packed.set
  simp only [Native.read, Width.bytes, Nat.mul_zero, Nat.add_zero]
  have h0 : i * 4 < S.size := by omega
  simp only [ByteArray.getElem!_set!, ByteArray.size_set!, h0, show i * 4 + 1 < S.size by omega,
    show i * 4 + 2 < S.size by omega, show i * 4 + 3 < S.size by omega]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, show ¬(i * 4 + 3 = i * 4) by omega, show ¬(i * 4 + 2 = i * 4) by omega,
      show ¬(i * 4 + 1 = i * 4) by omega, show ¬(i * 4 + 3 = i * 4 + 1) by omega,
      show ¬(i * 4 + 2 = i * 4 + 1) by omega, show ¬(i * 4 + 3 = i * 4 + 1 + 1) by omega,
      ite_false, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
    omega
  · simp only [hij, ite_false, show ¬(i * 4 = j * 4) by omega, show ¬(i * 4 = j * 4 + 1) by omega, show ¬(i * 4 = j * 4 + 1 + 1) by omega, show ¬(i * 4 = j * 4 + 1 + 1 + 1) by omega, show ¬(i * 4 + 1 = j * 4) by omega, show ¬(i * 4 + 1 = j * 4 + 1) by omega, show ¬(i * 4 + 1 = j * 4 + 1 + 1) by omega, show ¬(i * 4 + 1 = j * 4 + 1 + 1 + 1) by omega, show ¬(i * 4 + 2 = j * 4) by omega, show ¬(i * 4 + 2 = j * 4 + 1) by omega, show ¬(i * 4 + 2 = j * 4 + 1 + 1) by omega, show ¬(i * 4 + 2 = j * 4 + 1 + 1 + 1) by omega, show ¬(i * 4 + 3 = j * 4) by omega, show ¬(i * 4 + 3 = j * 4 + 1) by omega, show ¬(i * 4 + 3 = j * 4 + 1 + 1) by omega, show ¬(i * 4 + 3 = j * 4 + 1 + 1 + 1) by omega]

theorem col_inj {columns : Array Nat} (hnd : columns.toList.Nodup) {k k' : Nat}
    (hk : k < columns.size) (hk' : k' < columns.size) (h : columns[k]! = columns[k']!) : k = k' := by
  rw [getElem!_pos columns k hk, getElem!_pos columns k' hk'] at h
  exact (List.Nodup.getElem_inj_iff hnd (i := k) (j := k') (hi := by simp; omega)
    (hj := by simp; omega)).mp (by simpa using h)

theorem mod_succ (x c : Nat) : (x % c + 1) % c = (x + 1) % c := by
  rw [Nat.add_mod x 1 c, Nat.add_mod (x % c) 1 c, Nat.mod_mod]

/-- Linear-probing slot invariant after inserting the first `n` columns: every bucket
is empty (value word zero) or holds an inserted column and its position plus one, and
each inserted column sits within `P` probes of its hash slot behind occupied buckets. -/
structure Table (columns : Array Nat) (cap n : Nat) (S : ByteArray) (P : Nat) : Prop where
  size : S.size = cap * 8
  probes : P ≤ 64
  bucket : ∀ b < cap, word S (b * 2 + 1) = 0 ∨
    ∃ k < n, word S (b * 2 + 1) = k + 1 ∧ word S (b * 2) = columns[k]!
  placed : ∀ k < n, ∃ d < P,
    word S ((Native.Columns.slot columns[k]!.toUInt64 cap + d) % cap * 2 + 1) = k + 1 ∧
      ∀ e < d, word S ((Native.Columns.slot columns[k]!.toUInt64 cap + e) % cap * 2 + 1) ≠ 0

/-- First probe outcome of `lookup` along `t` buckets from `b`. -/
def hit (S : ByteArray) (cap id : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | t + 1, b => if word S (b * 2 + 1) = 0 then none
    else if word S (b * 2) = id then some (word S (b * 2 + 1) - 1)
    else hit S cap id t ((b + 1) % cap)

theorem hit_absent (S : ByteArray) (cap id s0 : Nat) :
    ∀ t a, (∀ e < t, word S ((s0 + (a + e)) % cap * 2 + 1) ≠ 0 →
      word S ((s0 + (a + e)) % cap * 2) ≠ id) → hit S cap id t ((s0 + a) % cap) = none := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro a h
    simp only [hit]
    split
    · rfl
    · rename_i hv
      have := h 0 (by omega) (by simpa using hv)
      simp only [Nat.add_zero] at this
      simp only [this, ite_false]
      rw [mod_succ, show s0 + a + 1 = s0 + (a + 1) by omega]
      exact ih (a + 1) fun e he => by
        have := h (e + 1) (by omega); rwa [show a + (e + 1) = a + 1 + e by omega] at this

theorem hit_present (S : ByteArray) (cap id s0 k : Nat) :
    ∀ t a d, d < t → word S ((s0 + (a + d)) % cap * 2 + 1) = k + 1 →
      word S ((s0 + (a + d)) % cap * 2) = id →
      (∀ e < d, word S ((s0 + (a + e)) % cap * 2 + 1) ≠ 0 ∧
        (word S ((s0 + (a + e)) % cap * 2) = id → word S ((s0 + (a + e)) % cap * 2 + 1) = k + 1)) →
      hit S cap id t ((s0 + a) % cap) = some k := by
  intro t
  induction t with
  | zero => intro _ _ h; omega
  | succ t ih =>
    intro a d hd hv hk hpath
    simp only [hit]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp only [Nat.add_zero] at hv hk
      simp [hv, hk]
    · obtain ⟨h1, h2⟩ := hpath 0 hd0
      simp only [Nat.add_zero] at h1 h2
      simp only [h1, ite_false]
      split
      · rename_i heq
        simp [h2 heq]
      · rw [mod_succ, show s0 + a + 1 = s0 + (a + 1) by omega]
        refine ih (a + 1) (d - 1) (by omega) ?_ ?_ fun e he => ?_
        · rwa [show a + 1 + (d - 1) = a + d by omega]
        · rwa [show a + 1 + (d - 1) = a + d by omega]
        · have := hpath (e + 1) (by omega); rwa [show a + (e + 1) = a + 1 + e by omega] at this

theorem pow_and (m : Nat) : 2 ^ m &&& 2 ^ m - 1 = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem lookup_loop (S : ByteArray) (cap id : Nat) (hcap : ∃ m, cap = 2 ^ m)
    (f : Nat → Option (Option Nat) × Nat → Id (ForInStep (Option (Option Nat) × Nat)))
    (hf : ∀ x r b, f x (r, b) =
      if (Native.read S 4 (b * 8 + 4) == 0) = true then pure (ForInStep.done (some none, b))
      else if (Native.read S 4 (b * 8) == id) = true then
        pure (ForInStep.done (some (some (Native.read S 4 (b * 8 + 4) - 1)), b))
      else pure (ForInStep.yield (none, b + 1 &&& cap - 1))) :
    ∀ t a b, ((forIn (List.range' a t) (none, b) f : Id _).1).join = hit S cap id t b := by
  obtain ⟨m, rfl⟩ := hcap
  intro t
  induction t with
  | zero => intro a b; rfl
  | succ t ih =>
    intro a b
    rw [List.range'_succ, List.forIn_cons, hf]
    have hv : Native.read S 4 (b * 8 + 4) = word S (b * 2 + 1) := by
      unfold word; rw [show (b * 2 + 1) * 4 = b * 8 + 4 by omega]
    have hk : Native.read S 4 (b * 8) = word S (b * 2) := by
      unfold word; rw [show b * 2 * 4 = b * 8 by omega]
    simp only [hit, hv, hk, beq_iff_eq]
    by_cases h1 : word S (b * 2 + 1) = 0
    · simp only [h1, ite_true]; rfl
    · by_cases h2 : word S (b * 2) = id
      · simp only [h1, h2, ite_true, ite_false]; rfl
      · simp only [h1, h2, ite_false, Nat.and_two_pow_sub_one_eq_mod]
        exact ih (a + 1) _

theorem lookup_eq (S : ByteArray) (cap P id : Nat) (hcap : ∃ m, cap = 2 ^ m)
    (hsize : S.size = cap * 8) (hP : P ≤ 64) (hid : id < 4294967296) :
    Native.Columns.lookup S P id = hit S cap id P (Native.Columns.slot id.toUInt64 cap) := by
  unfold Native.Columns.lookup
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨m, hm⟩ := hcap
  have h8 : S.size / 8 = cap := by omega
  have hc : ¬ ((S.size % 8 != 0 || S.size / 8 == 0 || S.size / 8 &&& S.size / 8 - 1 != 0 ||
      decide (P > 64) || decide (id ≥ 4294967296)) = true) := by
    rw [h8, hm, pow_and]
    simp only [bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨⟨⟨⟨by omega, Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m)⟩, by simp⟩, by omega⟩, by omega⟩
  split
  · contradiction
  rw [h8]
  generalize hX : forIn (m := Id) (List.range' 0 P) ((none, Native.Columns.slot id.toUInt64 cap) :
    Option (Option Nat) × Nat) _ = X
  have key := congrArg (fun X : Option (Option Nat) × Nat => X.1.join) hX
  rw [lookup_loop S cap id ⟨m, hm⟩ _ ?hf] at key
  · rw [key]
    obtain ⟨_ | r, b⟩ := X <;> rfl
  · intro _ _ _; rfl

theorem slot_lt (id : UInt64) (cap : Nat) (h : 0 < cap) : Native.Columns.slot id cap < cap := by
  unfold Native.Columns.slot
  simp only [UInt64.toNat_and]
  refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
  simp only [Nat.toUInt64]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- A complete linear-probing table represents its columns through `lookup`. -/
theorem table_represents {columns : Array Nat} (hnd : columns.toList.Nodup)
    (hids : ∀ id ∈ columns.toList, id < 4294967296) {cap : Nat} (hcap : ∃ m, cap = 2 ^ m)
    {S : ByteArray} {P : Nat} (hT : Table columns cap columns.size S P) :
    Represents (.indexed S P) columns := by
  have hpos : 0 < cap := by obtain ⟨m, rfl⟩ := hcap; exact Nat.two_pow_pos m
  have hcol : ∀ k < columns.size, columns[k]! < 4294967296 := fun k hk => by
    rw [getElem!_pos columns k hk]; exact hids _ (by simp)
  intro id k
  simp only [ColumnMap.get?]
  by_cases hid : id < 4294967296
  · rw [lookup_eq S cap P id hcap hT.size hT.probes hid]
    have hs := slot_lt id.toUInt64 cap hpos
    have h0 : Native.Columns.slot id.toUInt64 cap = (Native.Columns.slot id.toUInt64 cap + 0) % cap := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hs]
    by_cases hmem : ∃ k0 < columns.size, columns[k0]! = id
    · obtain ⟨k0, hk0, hk0id⟩ := hmem
      obtain ⟨d, hd, hv, hpath⟩ := hT.placed k0 hk0
      rw [hk0id] at hv hpath
      have hkey : ∀ b < cap, word S (b * 2 + 1) ≠ 0 → word S (b * 2) = id → word S (b * 2 + 1) = k0 + 1 := by
        intro b hb hne hkb
        rcases hT.bucket b hb with h | ⟨k', hk', hv', hk''⟩
        · exact absurd h hne
        · rw [hv', col_inj hnd hk' hk0 (by rw [← hk'', hkb, hk0id])]
      have hbd := Nat.mod_lt (Native.Columns.slot id.toUInt64 cap + d) hpos
      have hit0 := hit_present S cap id (Native.Columns.slot id.toUInt64 cap) k0 P 0 d hd
        (by rwa [Nat.zero_add]) (by
          rcases hT.bucket _ hbd with h | ⟨k', hk', hv', hk''⟩
          · rw [h] at hv; omega
          · rw [Nat.zero_add, hk'', ← hk0id]
            rw [hv] at hv'
            rw [show k' = k0 by omega])
        (fun e he => by
          rw [Nat.zero_add]
          exact ⟨hpath e he, hkey _ (Nat.mod_lt _ hpos) (hpath e he)⟩)
      rw [← h0] at hit0
      rw [hit0]
      constructor
      · rintro ⟨⟩; exact ⟨hk0, by rwa [getElem!_pos columns _ hk0] at hk0id⟩
      · rintro ⟨hk, hkid⟩
        rw [col_inj hnd hk hk0 (by rw [getElem!_pos columns k hk, hkid, hk0id])]
    · have hit0 := hit_absent S cap id (Native.Columns.slot id.toUInt64 cap) P 0 (fun e he hne heq => by
        rw [Nat.zero_add] at hne heq
        rcases hT.bucket _ (Nat.mod_lt _ hpos) with h | ⟨k', hk', hv', hk''⟩
        · exact hne h
        · exact hmem ⟨k', hk', by rw [← hk'', heq]⟩)
      rw [← h0] at hit0
      rw [hit0]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hk, hkid⟩
      exact hmem ⟨k, hk, by rw [getElem!_pos columns k hk, hkid]⟩
  · have : Native.Columns.lookup S P id = none := by
      unfold Native.Columns.lookup
      simp [show id ≥ 4294967296 by omega]
    rw [this]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hk, hkid⟩
    exact hid (hkid ▸ hids _ (by simp))

theorem insert_table {columns : Array Nat} {cap i : Nat} {S : ByteArray} {P : Nat}
    (hT : Table columns cap i S P) (hpos : 0 < cap) (hi : i < columns.size)
    (hsize : columns.size < 4294967296) (hx : columns[i]! < 4294967296) {j : Nat} (hj : j < 64)
    (hpath : ∀ e < j,
      word S ((Native.Columns.slot columns[i]!.toUInt64 cap + e) % cap * 2 + 1) ≠ 0)
    (hempty : word S ((Native.Columns.slot columns[i]!.toUInt64 cap + j) % cap * 2 + 1) = 0) :
    Table columns cap (i + 1)
      (Packed.set .u32 (Packed.set .u32 S
        ((Native.Columns.slot columns[i]!.toUInt64 cap + j) % cap * 2) columns[i]!.toUInt64)
        ((Native.Columns.slot columns[i]!.toUInt64 cap + j) % cap * 2 + 1) (i + 1).toUInt64)
      (max P (j + 1)) := by
  generalize hb : (Native.Columns.slot columns[i]!.toUInt64 cap + j) % cap = b
  rw [hb] at hempty
  have hbc : b < cap := hb ▸ Nat.mod_lt _ hpos
  have hw : ∀ w, word (Packed.set .u32 (Packed.set .u32 S (b * 2) columns[i]!.toUInt64)
      (b * 2 + 1) (i + 1).toUInt64) w =
      if b * 2 + 1 = w then i + 1 else if b * 2 = w then columns[i]! else word S w := by
    intro w
    rw [word_set _ _ _ _ (by rw [Packed.size_set, hT.size]; omega),
      word_set _ _ _ _ (by rw [hT.size]; omega)]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : columns[i]! < 2 ^ 32)]
  have hpres : ∀ b', word S (b' * 2 + 1) ≠ 0 → word (Packed.set .u32 (Packed.set .u32 S (b * 2)
      columns[i]!.toUInt64) (b * 2 + 1) (i + 1).toUInt64) (b' * 2 + 1) = word S (b' * 2 + 1) := by
    intro b' hne
    rw [hw]
    have : b ≠ b' := fun h => hne (h ▸ hempty)
    simp only [show ¬ b * 2 + 1 = b' * 2 + 1 by omega, show ¬ b * 2 = b' * 2 + 1 by omega, ite_false]
  refine ⟨by rw [Packed.size_set, Packed.size_set, hT.size], by have := hT.probes; omega,
    fun b' hb' => ?_, fun k hk => ?_⟩
  · by_cases hbb : b = b'
    · subst hbb
      refine .inr ⟨i, by omega, ?_, ?_⟩
      · rw [hw]; simp
      · rw [hw]; simp
    · rcases hT.bucket b' hb' with h | ⟨k, hk, hv, hkey⟩
      · left; rw [hw]; simp only [show ¬ b * 2 + 1 = b' * 2 + 1 by omega,
          show ¬ b * 2 = b' * 2 + 1 by omega, ite_false, h]
      · right
        refine ⟨k, by omega, ?_, ?_⟩
        · rw [hw]; simp only [show ¬ b * 2 + 1 = b' * 2 + 1 by omega,
            show ¬ b * 2 = b' * 2 + 1 by omega, ite_false, hv]
        · rw [hw]; simp only [show ¬ b * 2 + 1 = b' * 2 by omega,
            show ¬ b * 2 = b' * 2 by omega, ite_false, hkey]
  · by_cases hki : k = i
    · subst hki
      refine ⟨j, by omega, ?_, fun e he => ?_⟩
      · rw [hb, hw]; simp
      · rw [hpres _ (hpath e he)]; exact hpath e he
    · obtain ⟨d, hd, hv, hp⟩ := hT.placed k (by omega)
      refine ⟨d, by omega, ?_, fun e he => ?_⟩
      · rw [hpres _ (by rw [hv]; omega), hv]
      · rw [hpres _ (hp e he)]; exact hp e he

theorem cond_iff (S : ByteArray) (a c x : Nat) (hx : x < 4294967296) :
    ((Packed.read .u32 S a == 0 || Packed.read .u32 S c == x.toUInt64) = true) ↔
      (word S a = 0 ∨ word S c = x) := by
  simp only [Bool.or_eq_true, beq_iff_eq, ← UInt64.toNat_inj, read_word, UInt64.toNat_zero,
    Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]

theorem read_zeros (S : ByteArray) (hS : ∀ i : Nat, S[i]! = 0) (w off : Nat) :
    Native.read S w off = 0 := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih => simp only [Native.read, hS, ih]; rfl

theorem cap_pow (n : Nat) : ∃ m, max 16 n.nextPowerOfTwo = 2 ^ m := by
  obtain ⟨m, hm⟩ : ∃ k, n.nextPowerOfTwo = 2 ^ k := Nat.isPowerOfTwo_nextPowerOfTwo n
  by_cases h : 16 ≤ n.nextPowerOfTwo
  · exact ⟨m, by rw [Nat.max_eq_right h, hm]⟩
  · exact ⟨4, by rw [Nat.max_eq_left (by omega)]; rfl⟩

/-- A successful open-addressed build on distinct u32 columns, fewer than `2^32` of them,
represents them, changing only the work and allocation counters. -/
theorem index_ok {limits : Limits} {columns : Array Nat} {s s' : Workspace} {m : ColumnMap}
    (h : (ColumnMap.index limits columns).run.run s = (.ok m, s'))
    (hnd : columns.toList.Nodup) (hids : ∀ id ∈ columns.toList, id < 4294967296)
    (hsize : columns.size < 4294967296) : Represents m columns ∧ Aligned m ∧ Charges s s' := by
  unfold ColumnMap.index at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  generalize hcap : max 16 (2 * columns.size).nextPowerOfTwo = cap at h
  have hpow : ∃ m, cap = 2 ^ m := hcap ▸ cap_pow _
  have hpos : 0 < cap := by omega
  rw [run_ite'] at h
  split at h
  · exact buildHash_ok h hnd
  rename_i hbig
  rw [run_bind] at h
  rcases hs1 : (Computation.spend limits cap).run.run s with ⟨_ | u, s₁⟩ <;> rw [hs1] at h
  · cases h
  dsimp only at h
  rw [run_bind] at h
  rcases hs2 : (Computation.allocate limits (cap * 8)).run.run s₁ with ⟨_ | u, s₂⟩ <;> rw [hs2] at h
  · cases h
  dsimp only at h
  rw [run_bind] at h
  rcases hs3 : (ColumnMap.zeros (cap * 8) limits.nativeRows).run.run s₂ with ⟨_ | S0, s₃⟩ <;>
    rw [hs3] at h
  · cases h
  dsimp only at h
  obtain ⟨rfl, hS0, hz⟩ := zeros_ok hs3
  have hc12 := (spend_charges hs1).trans (allocate_charges hs2)
  rw [run_bind] at h
  split at h
  · rename_i r s₄ hl
    have hcol : ∀ k < columns.size, columns[k]! < 4294967296 := fun k hk => by
      rw [getElem!_pos columns k hk]; exact hids _ (by simp)
    have key := loop_step columns.size _
      (fun j (b : Option ColumnMap × ByteArray × Nat) s =>
        b.1 = none ∧ Table columns cap j b.2.1 b.2.2 ∧ Charges s₃ s)
      (fun b s => ∃ m, b.1 = some m ∧ Represents m columns ∧ Aligned m ∧ Charges s₃ s)
      (fun j b s x s' hj hI hf => by
        obtain ⟨_, hT, hch⟩ := hI
        rw [run_bind] at hf
        split at hf
        · rename_i r' s₅ heq
          have inner := loop_step 64 _
            (fun p (st : ByteArray × Nat × Nat × Bool) s => st.2.2.2 = false ∧ st.1 = b.2.1 ∧
              st.2.1 = b.2.2 ∧ st.2.2.1 = (Native.Columns.slot columns[j]!.toUInt64 cap + p) % cap ∧
              (∀ e < p, word b.2.1 ((Native.Columns.slot columns[j]!.toUInt64 cap + e) % cap * 2 + 1) ≠ 0) ∧
              Charges s₃ s)
            (fun st s => st.2.2.2 = true ∧ Table columns cap (j + 1) st.1 st.2.1 ∧ Charges s₃ s)
            (fun p st s y s' hp hI hg => by
              obtain ⟨S, P, bk, ins⟩ := st
              obtain ⟨rfl, rfl, rfl, rfl, hpath, hch'⟩ := hI
              rw [run_bind] at hg
              rcases hsp : (Computation.spend limits 1).run.run s with ⟨_ | u, s₆⟩ <;> rw [hsp] at hg
              · cases hg
              dsimp only at hg
              have hch6 := hch'.trans (spend_charges hsp)
              rw [run_ite'] at hg
              split at hg
              · rename_i hc
                cases hg
                rw [cond_iff _ _ _ _ (hcol j hj)] at hc
                have hempty : word b.2.1
                    ((Native.Columns.slot columns[j]!.toUInt64 cap + p) % cap * 2 + 1) = 0 := by
                  rcases hc with hc | hc
                  · exact hc
                  · rcases hT.bucket _ (Nat.mod_lt _ hpos) with h0 | ⟨k, hk, _, hkey⟩
                    · exact h0
                    · have := col_inj hnd (by omega) hj (hkey.symm.trans hc)
                      omega
                exact ⟨rfl, insert_table hT hpos hj hsize (hcol j hj) hp hpath hempty, hch6⟩
              · rename_i hc
                cases hg
                rw [cond_iff _ _ _ _ (hcol j hj)] at hc
                obtain ⟨m', hm'⟩ := hpow
                refine ⟨rfl, rfl, rfl, ?_, fun e he => ?_, hch6⟩
                · show _ &&& cap - 1 = _
                  rw [hm', Nat.and_two_pow_sub_one_eq_mod, ← hm', mod_succ, Nat.add_assoc]
                · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
                  · exact hpath e he
                  · exact fun h0 => hc (.inl h0))
            64 0 _ s r' s₅ (by omega) ⟨rfl, rfl, rfl, by
              rw [Nat.add_zero, Nat.mod_eq_of_lt (slot_lt _ _ hpos)], fun e he => absurd he (Nat.not_lt_zero _),
              hch⟩ heq
          rcases inner with ⟨hins, -, -, -, -, hch5⟩ | ⟨hins, hT', hch5⟩
          · simp only [hins, Bool.not_false, ite_true, run_bind] at hf
            revert hf
            rcases hbh : (ColumnMap.buildHash limits columns).run.run s₅ with ⟨_ | m', s₆⟩
            · intro hf; cases hf
            · intro hf
              cases hf
              obtain ⟨hrep, hal, hch6⟩ := buildHash_ok hbh hnd
              exact ⟨m', rfl, hrep, hal, hch5.trans hch6⟩
          · simp only [hins, Bool.not_true, Bool.false_eq_true, ite_false] at hf
            cases hf
            exact ⟨rfl, hT', hch5⟩
        · cases hf)
      columns.size 0 (none, S0, 0) s₃ r s₄ (by omega) ⟨rfl, ⟨hS0, Nat.zero_le _, fun b _ => .inl
        (read_zeros _ hz 4 _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩, Charges.refl _⟩ hl
    obtain ⟨_ | m', S, P⟩ := r
    · rcases key with ⟨-, hT, hch⟩ | ⟨_, hsome, _⟩
      · cases h
        rw [Nat.zero_add] at hT
        exact ⟨table_represents hnd hids hpow hT, trivial, hc12.trans hch⟩
      · cases hsome
    · rcases key with ⟨hnone, _⟩ | ⟨m'', hsome, hrep, hal, hch⟩
      · cases hnone
      · cases hsome
        cases h
        exact ⟨hrep, hal, hc12.trans hch⟩
  · cases h

/--
info: '_private.HexGroebnerTheory.Refines.ColumnIndex.0.HexGroebnerTheory.Refines.Columns.zeros_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zeros_ok

/--
info: '_private.HexGroebnerTheory.Refines.ColumnIndex.0.HexGroebnerTheory.Refines.Columns.zeros_succeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zeros_succeeds

/--
info: '_private.HexGroebnerTheory.Refines.ColumnIndex.0.HexGroebnerTheory.Refines.Columns.buildHash_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms buildHash_ok

/--
info: '_private.HexGroebnerTheory.Refines.ColumnIndex.0.HexGroebnerTheory.Refines.Columns.index_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms index_ok

end HexGroebnerTheory.Refines.Columns