/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.ColumnIndex
public import HexGroebnerTheory.Refines.Support
import all HexGroebner.ColumnMap
import all HexGroebner.Runtime
import all HexGroebner.Native
import all HexGroebnerTheory.Refines.Sort
import all HexGroebnerTheory.Refines.ColumnIndex
import all HexGroebnerTheory.Refines.Support

/-! The matrix column map and support translation.

A successful `ColumnMap.build limits columns` on distinct columns represents them
(`build_ok`): `m.get? id = some k ↔ k < columns.size ∧ columns[k] = id`, for the packed,
open-addressed and hash-map layouts; only the work and allocation counters change.

`encode_eq` identifies `m.encode support native`, for every layout and both the native and
portable translations, with the u32 packing of the support's column lookups. Hence, for a map
built from at most `2^32` distinct columns and an addressable support (the `row` caller has
reserved its bytes), encoding succeeds whenever every support identifier is a column, and word
`i` of the result is the column of support term `i` (`encode_some`); conversely a failed
encoding exhibits a support identifier that is not a column (`encode_none`), so the
`.representation .index` rejection of `Symbolic.row` cannot fire on a closed support. When the
columns and the support are strictly decreasing in the term order, the column indices are
strictly increasing (`encode_increasing`, `encode_canonical`). The native translations are
proved through their Lean bodies, the portable translations. -/

namespace HexGroebnerTheory.Refines.Columns
open Hex Hex.Groebner

/-- Loop state of the early-exit translation loops. -/
abbrev OptState := Option (Option ByteArray) × ByteArray

theorem opt_loop (T : Nat → ByteArray → Option ByteArray) (L : List Nat) (out : ByteArray)
    (f : Nat → OptState → Id (ForInStep OptState)) {R : OptState}
    (hR : Id.run (forIn L ((none, out) : OptState) f) = R)
    (hf : ∀ i s, f i s = match T i s.2 with
      | some n => pure (.yield (none, n))
      | none => pure (.done (some none, s.2))) :
    (match R.1 with | some r => r | none => some R.2) = L.foldlM (fun b i => T i b) out := by
  subst hR
  induction L generalizing out with
  | nil => rfl
  | cons a L ih =>
    simp only [List.forIn_cons, hf, List.foldlM_cons]
    cases T a out with
    | none => rfl
    | some n => simpa using ih n

/-- Append one u32 column. -/
abbrev push32 (b : ByteArray) (c : Nat) : ByteArray := Packed.push .u32 b c.toUInt64

theorem foldlM_push (g : Nat → Option Nat) (L : List Nat) (out : ByteArray) :
    L.foldlM (fun b i => (g i).map (push32 b)) out = (L.mapM g).map (·.foldl push32 out) := by
  induction L generalizing out with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldlM_cons, List.mapM_cons]
    cases g a with
    | none => rfl
    | some c =>
      simp only [Option.map_some, ih]
      cases List.mapM g L <;> rfl

theorem read_lt (b : ByteArray) (w off : Nat) : Native.read b w off < 256 ^ w := by
  induction w generalizing off with
  | zero => simp [Native.read]
  | succ w ih =>
    simp only [Native.read]
    have := (b[off]!).toNat_lt
    have := ih (off + 1)
    rw [Nat.pow_succ]
    omega


/-- Identifier of support term `i`. -/
abbrev idAt (support : ByteArray) (i : Nat) : Nat := (Packed.read .u32 support i).toNat

theorem idAt_eq (support : ByteArray) (i : Nat) : idAt support i = Native.read support 4 (i * 4) :=
  read_toNat .u32 support i

theorem remap_eq (positions support : ByteArray) (start count : Nat) (output : ByteArray)
    (h4 : positions.size % 4 = 0) (hc : count ≤ 4096) (hs : start + count ≤ support.size / 4)
    (ho : output.size + count * 4 < USize.size) :
    Native.Columns.remapPortable positions support start count output =
      (List.range' 0 count).foldlM
        (fun b i => ((ColumnMap.packed positions).get? (idAt support (start + i))).map (push32 b)) output := by
  unfold Native.Columns.remapPortable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hchk : (positions.size % 4 != 0 || decide (count > 4096) || decide (start > support.size / 4) ||
      decide (count > support.size / 4 - start) || decide (output.size + count * 4 ≥ USize.size)) = false := by
    simp only [h4, bne_self_eq_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, true_and]; omega
  rw [hchk]
  simp only [Bool.false_eq_true, ite_false, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  generalize hR : (forIn (List.range' 0 count) ((none, output) : OptState) _ : Id OptState) = R
  have := opt_loop (fun i b => ((ColumnMap.packed positions).get? (idAt support (start + i))).map
    (push32 b)) _ _ _ hR (fun i s => by
    simp only [ColumnMap.get?, read_toNat, Width.bytes]
    by_cases h1 : Native.read support 4 ((start + i) * 4) ≥ positions.size / 4
    · simp only [h1, ite_true, Option.map_none]
    · simp only [h1, ite_false]
      by_cases h2 : Native.read positions 4 (Native.read support 4 ((start + i) * 4) * 4) = 0
      · simp only [h2, beq_self_eq_true, ite_true, Option.map_none]
      · simp only [h2, beq_iff_eq, ite_false, Option.map_some]
        rfl)
  rw [← this]
  obtain ⟨_ | r, b⟩ := R <;> rfl


theorem lookup_none (slots : ByteArray) (probes id : Nat)
    (h : (slots.size % 8 != 0 || slots.size / 8 == 0 || slots.size / 8 &&& slots.size / 8 - 1 != 0 ||
      decide (probes > 64)) = true) :
    Native.Columns.lookup slots probes id = none := by
  unfold Native.Columns.lookup
  simp only [Bool.or_eq_true] at h ⊢
  rw [ite_eq_left (by simp only [decide_eq_true_eq] at h ⊢; tauto)]
  rfl

theorem remapIndex_eq (slots support : ByteArray) (start count probes : Nat) (output : ByteArray)
    (hpos : 0 < count) (hc : count ≤ 4096) (hs : start + count ≤ support.size / 4)
    (ho : output.size + count * 4 < USize.size) :
    Native.Columns.remapIndexPortable slots support start count probes output =
      (List.range' 0 count).foldlM
        (fun b i => ((ColumnMap.indexed slots probes).get? (idAt support (start + i))).map (push32 b))
        output := by
  unfold Native.Columns.remapIndexPortable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  by_cases hg : (slots.size % 8 != 0 || slots.size / 8 == 0 || slots.size / 8 &&& slots.size / 8 - 1 != 0 ||
      decide (probes > 64)) = true
  · have hl := lookup_none slots probes (idAt support (start + 0)) hg
    obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
    rw [ite_eq_left (by simp only [Bool.or_eq_true] at hg ⊢; tauto)]
    simp only [List.range'_succ, List.foldlM_cons, ColumnMap.get?, hl, Option.map_none]
    rfl
  have hchk : (slots.size % 8 != 0 || slots.size / 8 == 0 || slots.size / 8 &&& slots.size / 8 - 1 != 0 ||
      decide (probes > 64) || decide (count > 4096) || decide (start > support.size / 4) ||
      decide (count > support.size / 4 - start) || decide (output.size + count * 4 ≥ USize.size)) = false := by
    simp only [Bool.not_eq_true] at hg
    simp only [hg, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hchk]
  simp only [Bool.false_eq_true, ite_false, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  generalize hR : (forIn (List.range' 0 count) ((none, output) : OptState) _ : Id OptState) = R
  have := opt_loop (fun i b => ((ColumnMap.indexed slots probes).get? (idAt support (start + i))).map
    (push32 b)) _ _ _ hR (fun i s => by
    simp only [ColumnMap.get?, idAt_eq]
    cases Native.Columns.lookup slots probes (Native.read support 4 ((start + i) * 4)) <;> rfl)
  rw [← this]
  obtain ⟨_ | r, b⟩ := R <;> rfl


theorem foldlM_size (G : ByteArray → Nat → Option ByteArray)
    (hG : ∀ b i b', G b i = some b' → b'.size = b.size + 4) :
    ∀ (L : List Nat) (b b' : ByteArray), L.foldlM G b = some b' → b'.size = b.size + 4 * L.length := by
  intro L
  induction L with
  | nil => intro b b' h; cases h; simp
  | cons a L ih =>
    intro b b' h
    simp only [List.foldlM_cons] at h
    cases hb : G b a with
    | none => rw [hb] at h; cases h
    | some c =>
      rw [hb] at h
      have := ih c b' h
      have := hG b a c hb
      simp only [List.length_cons]
      omega

theorem foldlM_shift (G : ByteArray → Nat → Option ByteArray) (s t : Nat) (b : ByteArray) :
    (List.range' 0 t).foldlM (fun b i => G b (s + i)) b = (List.range' s t).foldlM G b := by
  rw [show List.range' s t = (List.range' 0 t).map (s + ·) by simp [List.map_add_range'],
    List.foldlM_map]

/-- Chunked translation is the translation of the whole support. -/
theorem chunk_fold (G : ByteArray → Nat → Option ByteArray)
    (hG : ∀ b i b', G b i = some b' → b'.size = b.size + 4) (n : Nat) (out : ByteArray)
    (T : ByteArray → Nat → Option ByteArray)
    (hT : ∀ k < (n + 4095) / 4096, ∀ b : ByteArray, b.size = out.size + 4 * (k * 4096) →
      T b k = (List.range' 0 (min 4096 (n - k * 4096))).foldlM (fun b i => G b (k * 4096 + i)) b) :
    (List.range' 0 ((n + 4095) / 4096)).foldlM T out = (List.range' 0 n).foldlM G out := by
  suffices ∀ k ≤ (n + 4095) / 4096,
      (List.range' 0 k).foldlM T out = (List.range' 0 (min (k * 4096) n)).foldlM G out by
    rw [this _ (Nat.le_refl _)]
    congr 2
    omega
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range'_concat, List.foldlM_append, ih (by omega)]
    have hrange := Support.range_chunk n k (by omega)
    rw [← hrange, List.foldlM_append]
    simp only [Nat.zero_add, Nat.one_mul, List.foldlM_cons, List.foldlM_nil]
    cases hb : (List.range' 0 (min (k * 4096) n)).foldlM G out with
    | none => rfl
    | some b =>
      have hsz := foldlM_size G hG _ out b hb
      simp only [List.length_range', Nat.min_eq_left (by omega : k * 4096 ≤ n)] at hsz
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hT k (by omega) b hsz, foldlM_shift]
      cases (List.range' (k * 4096) (min 4096 (n - k * 4096))).foldlM G b <;> rfl


theorem push_size (b : ByteArray) (o : Option Nat) (b' : ByteArray)
    (h : o.map (push32 b) = some b') : b'.size = b.size + 4 := by
  cases hg : o with
  | none => rw [hg] at h; cases h
  | some c =>
    rw [hg] at h; cases h
    simp [push32, Packed.push]

/-- `encode` is the u32 packing of the support's column lookups, for every layout and for the
native and portable translations. -/
theorem encode_eq (m : ColumnMap) (support : ByteArray) (native : Bool) (hal : Aligned m)
    (hlt : ∀ id k, m.get? id = some k → k < 4294967296) (hsz : support.size < USize.size) :
    m.encode support native =
      ((List.range' 0 (support.size / 4)).mapM fun i => m.get? (idAt support i)).map
        (·.foldl push32 (ByteArray.emptyWithCapacity support.size)) := by
  rw [← foldlM_push]
  unfold ColumnMap.encode
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  have hempty : (ByteArray.emptyWithCapacity support.size).size = 0 := rfl
  cases m with
  | packed positions =>
    simp only [Aligned] at hal
    dsimp only
    generalize hR : (forIn (List.range' 0 ((support.size / 4 + 4095) / 4096))
      ((none, ByteArray.emptyWithCapacity support.size) : OptState) _ : Id OptState) = R
    have := opt_loop (fun k b => Native.Columns.remapPortable positions support (k * 4096)
      (min 4096 (support.size / 4 - k * 4096)) b) _ _ _ hR (fun i s => by
        cases native <;> (try simp only [Bool.false_eq_true, ite_true, ite_false, Native.Columns.remap]) <;>
          cases Native.Columns.remapPortable positions support (i * 4096)
            (min 4096 (support.size / 4 - i * 4096)) s.2 <;> rfl)
    rw [chunk_fold (fun b i => ((ColumnMap.packed positions).get? (idAt support i)).map (push32 b))
      (fun b _ b' h => push_size b _ b' h) _ _ _ (fun k hk b hb => by
      rw [remap_eq _ _ _ _ _ hal (by omega) (by omega) (by rw [hb, hempty]; omega)])] at this
    rw [← this]
    obtain ⟨_ | r, b⟩ := R <;> rfl
  | indexed slots probes =>
    dsimp only
    generalize hR : (forIn (List.range' 0 ((support.size / 4 + 4095) / 4096))
      ((none, ByteArray.emptyWithCapacity support.size) : OptState) _ : Id OptState) = R
    have := opt_loop (fun k b => Native.Columns.remapIndexPortable slots support (k * 4096)
      (min 4096 (support.size / 4 - k * 4096)) probes b) _ _ _ hR (fun i s => by
        cases native <;> (try simp only [Bool.false_eq_true, ite_true, ite_false, Native.Columns.remapIndex]) <;>
          cases Native.Columns.remapIndexPortable slots support (i * 4096)
            (min 4096 (support.size / 4 - i * 4096)) probes s.2 <;> rfl)
    rw [chunk_fold (fun b i => ((ColumnMap.indexed slots probes).get? (idAt support i)).map (push32 b))
      (fun b _ b' h => push_size b _ b' h) _ _ _ (fun k hk b hb => by
      rw [remapIndex_eq _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hb, hempty]; omega)])] at this
    rw [← this]
    obtain ⟨_ | r, b⟩ := R <;> rfl
  | hashed positions =>
    dsimp only
    generalize hR : (forIn (List.range' 0 (support.size / 4))
      ((none, ByteArray.emptyWithCapacity support.size) : OptState) _ : Id OptState) = R
    have := opt_loop (fun i b => ((ColumnMap.hashed positions).get? (idAt support i)).map (push32 b))
      _ _ _ hR (fun i s => by
        simp only [ColumnMap.get?, idAt]
        cases hp : positions[(Packed.read .u32 support i).toNat]? with
        | none => rfl
        | some c =>
          have := hlt _ _ hp
          simp only [show ¬ c ≥ 4294967296 by omega, ite_false, Option.map_some])
    rw [← this]
    obtain ⟨_ | r, b⟩ := R <;> rfl


theorem foldl_max (L : List Nat) (init : Nat) :
    init ≤ L.foldl (fun c id => max c (id + 1)) init ∧
      ∀ id ∈ L, id < L.foldl (fun c id => max c (id + 1)) init := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (a + 1))
    refine ⟨by omega, fun id hid => ?_⟩
    rcases hid with rfl | hid
    · omega
    · exact h2 id hid

/-- The packed position words after recording the first `k` columns. -/
theorem packed_fold (columns : Array Nat) (hnd : columns.toList.Nodup) (count : Nat)
    (hcol : ∀ i < columns.size, columns[i]! < count) (hsize : columns.size < 4294967296)
    (P : ByteArray) (hP : P.size = count * 4) (hz : ∀ id, word P id = 0) :
    ∀ k ≤ columns.size,
      let Q := (List.range' 0 k).foldl (fun S i => Packed.set .u32 S columns[i]! (i + 1).toUInt64) P
      Q.size = count * 4 ∧ (∀ i < k, word Q columns[i]! = i + 1) ∧
        ∀ id, (∀ i < k, columns[i]! ≠ id) → word Q id = 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hP, fun i hi => absurd hi (Nat.not_lt_zero _), fun id _ => hz id⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    generalize hQ : (List.range' 0 k).foldl (fun S i => Packed.set .u32 S columns[i]! (i + 1).toUInt64) P = Q
      at h1 h2 h3
    have hb : columns[k]! * 4 + 4 ≤ Q.size := by have := hcol k (by omega); omega
    have hv : (k + 1).toUInt64.toNat % 2 ^ 32 = k + 1 := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by simp [h1], fun i hi => ?_, fun id hid => ?_⟩
    · rw [word_set _ _ _ _ hb]
      by_cases hik : i = k
      · subst hik; simp only [ite_true]; exact hv
      · have hne : columns[k]! ≠ columns[i]! := fun h => hik (col_inj hnd (by omega) (by omega) h).symm
        simp only [hne, ite_false]
        exact h2 i (by omega)
    · rw [word_set _ _ _ _ hb, ite_eq_right (hid k (by omega))]
      exact h3 id fun i hi => hid i (by omega)


/-- The direct positions: `count * 4` pushed zero bytes, then the column words in order. -/
theorem directPortable_eq (count : Nat) (columns : Array Nat) :
    Native.Columns.directPortable count columns =
      (List.range' 0 columns.size).foldl (fun S i => Packed.set .u32 S columns[i]! (i + 1).toUInt64)
        ((List.range' 0 (count * 4)).foldl (fun o _ => o.push 0)
          (ByteArray.emptyWithCapacity (count * 4))) := by
  unfold Native.Columns.directPortable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  rfl

theorem word_push (b : ByteArray) (c : Nat) (hb : b.size % 4 = 0) (j : Nat) (hj : j ≤ b.size / 4) :
    word (push32 b c) j = if j = b.size / 4 then c % 2 ^ 32 else word b j := by
  by_cases h : j = b.size / 4
  · rw [ite_eq_left h]
    subst h
    unfold word push32 Packed.push
    simp only [Native.read, Nat.mul_zero, Nat.add_zero, ByteArray.getElem!_push, ByteArray.size_push]
    have e : b.size / 4 * 4 = b.size := by omega
    simp only [e, show b.size + 1 + 1 = b.size + 2 by omega, show b.size + 2 + 1 = b.size + 3 by omega,
      show ¬ b.size + 1 = b.size by omega, show ¬ b.size + 2 = b.size by omega,
      show ¬ b.size + 3 = b.size by omega, show ¬ b.size + 2 = b.size + 1 by omega,
      show ¬ b.size + 3 = b.size + 1 by omega, show ¬ b.size + 3 = b.size + 2 by omega,
      show ¬ b.size = b.size + 1 by omega, show ¬ b.size = b.size + 2 by omega,
      show ¬ b.size = b.size + 3 by omega, show ¬ b.size + 1 = b.size + 2 by omega,
      show ¬ b.size + 1 = b.size + 3 by omega, show ¬ b.size + 2 = b.size + 3 by omega, ite_true,
      ite_false, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.toUInt64, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
    omega
  · rw [ite_eq_right h]
    have : j < b.size / 4 := by omega
    unfold word push32 Packed.push
    simp only [Native.read, Nat.mul_zero, Nat.add_zero, ByteArray.getElem!_push, ByteArray.size_push]
    simp only [show ¬ j * 4 = b.size by omega, show ¬ j * 4 + 1 = b.size by omega,
      show ¬ j * 4 + 1 + 1 = b.size by omega, show ¬ j * 4 + 1 + 1 + 1 = b.size by omega,
      show ¬ j * 4 = b.size + 1 by omega, show ¬ j * 4 + 1 = b.size + 1 by omega,
      show ¬ j * 4 + 1 + 1 = b.size + 1 by omega, show ¬ j * 4 + 1 + 1 + 1 = b.size + 1 by omega,
      show ¬ j * 4 = b.size + 1 + 1 by omega, show ¬ j * 4 + 1 = b.size + 1 + 1 by omega,
      show ¬ j * 4 + 1 + 1 = b.size + 1 + 1 by omega, show ¬ j * 4 + 1 + 1 + 1 = b.size + 1 + 1 by omega,
      show ¬ j * 4 = b.size + 1 + 1 + 1 by omega, show ¬ j * 4 + 1 = b.size + 1 + 1 + 1 by omega,
      show ¬ j * 4 + 1 + 1 = b.size + 1 + 1 + 1 by omega,
      show ¬ j * 4 + 1 + 1 + 1 = b.size + 1 + 1 + 1 by omega, ite_false]

/-- Packing u32 columns: the size is four bytes per column and word `i` is column `i`. -/
theorem pack_word (L : List Nat) (hL : ∀ c ∈ L, c < 2 ^ 32) :
    ∀ b : ByteArray, b.size % 4 = 0 →
      (L.foldl push32 b).size = b.size + 4 * L.length ∧
        (∀ j < b.size / 4, word (L.foldl push32 b) j = word b j) ∧
        ∀ i (hi : i < L.length), word (L.foldl push32 b) (b.size / 4 + i) = L[i] := by
  induction L with
  | nil => intro b _; simp
  | cons c L ih =>
    intro b hb
    have hc := hL c (by simp)
    have hsz : (push32 b c).size = b.size + 4 := by simp [push32, Packed.push]
    obtain ⟨h1, h2, h3⟩ := ih (fun c hc => hL c (by simp [hc])) (push32 b c) (by omega)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by omega, fun j hj => ?_, fun i hi => ?_⟩
    · rw [h2 j (by omega), word_push _ _ hb _ (by omega), ite_eq_right (by omega)]
    · rcases i with _ | i
      · rw [h2 _ (by omega), word_push _ _ hb _ (by omega), ite_eq_left (by omega)]
        simp only [List.getElem_cons_zero, Nat.mod_eq_of_lt hc]
      · have := h3 i (by omega)
        rw [hsz, show (b.size + 4) / 4 + i = b.size / 4 + (i + 1) by omega] at this
        simpa using this

theorem mapM_some {g : Nat → Option Nat} :
    ∀ {L : List Nat} {cs : List Nat}, L.mapM g = some cs →
      cs.length = L.length ∧ ∀ i (hi : i < L.length) (hc : i < cs.length), g L[i] = some cs[i]
  | [], cs, h => by cases h; simp
  | a :: L, cs, h => by
    simp only [List.mapM_cons] at h
    cases ha : g a with
    | none => rw [ha] at h; cases h
    | some c =>
      rw [ha] at h
      cases hL : L.mapM g with
      | none => rw [hL] at h; cases h
      | some cs' =>
        rw [hL] at h
        cases h
        obtain ⟨h1, h2⟩ := mapM_some hL
        refine ⟨by simp [h1], fun i hi hc => ?_⟩
        rcases i with _ | i
        · simpa using ha
        · simpa using h2 i (by simpa using hi) (by simpa using hc)

theorem mapM_none {g : Nat → Option Nat} :
    ∀ {L : List Nat}, L.mapM g = none → ∃ x ∈ L, g x = none
  | [], h => by cases h
  | a :: L, h => by
    simp only [List.mapM_cons] at h
    cases ha : g a with
    | none => exact ⟨a, by simp, ha⟩
    | some c =>
      rw [ha] at h
      cases hL : L.mapM g with
      | none =>
        obtain ⟨x, hx, hg⟩ := mapM_none hL
        exact ⟨x, by simp [hx], hg⟩
      | some cs' => rw [hL] at h; cases h

theorem mapM_isSome {g : Nat → Option Nat} :
    ∀ {L : List Nat}, (∀ x ∈ L, (g x).isSome) → ∃ cs, L.mapM g = some cs
  | [], _ => ⟨[], rfl⟩
  | a :: L, h => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨cs, hcs⟩ := mapM_isSome (L := L) fun x hx => h x (by simp [hx])
    exact ⟨c :: cs, by simp [List.mapM_cons, hc, hcs]⟩


theorem ids_idAt (support : ByteArray) :
    Support.ids support = (List.range' 0 (support.size / 4)).map (idAt support) := by
  rw [Support.ids, List.range_eq_range']

end HexGroebnerTheory.Refines.Columns

public section

namespace HexGroebnerTheory.Refines.Columns
open Hex Hex.Groebner

/-- A successful build on distinct columns represents them, has aligned geometry and changes
only the work and allocation counters, for every layout the build selects. -/
theorem build_ok {limits : Limits} {columns : Array Nat} {s s' : Workspace} {m : ColumnMap}
    (h : (ColumnMap.build limits columns).run.run s = (.ok m, s')) (hnd : columns.toList.Nodup) :
    Represents m columns ∧ Aligned m ∧ Charges s s' := by
  unfold ColumnMap.build at h
  rw [run_bind] at h
  rcases hs1 : (Computation.spend limits columns.size).run.run s with ⟨_ | u, s₁⟩ <;> rw [hs1] at h
  · cases h
  dsimp only at h
  have hc1 := spend_charges hs1
  generalize hcount : columns.foldl (fun count id => max count (id + 1)) 0 = count at h
  have hlt : ∀ id ∈ columns.toList, id < count := by
    rw [← hcount, ← Array.foldl_toList]; exact (foldl_max _ 0).2
  have hcol : ∀ i < columns.size, columns[i]! < count := fun i hi => by
    rw [getElem!_pos columns i hi]; exact hlt _ (by simp)
  rw [run_ite'] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hsize, -⟩, -⟩ := hc
    rw [run_bind] at h
    rcases hs2 : (Computation.spend limits (count + columns.size)).run.run s₁ with ⟨_ | u, s₂⟩ <;>
      rw [hs2] at h
    · cases h
    dsimp only at h
    rw [run_bind] at h
    rcases hs3 : (Computation.allocate limits (count * 4)).run.run s₂ with ⟨_ | u, s₃⟩ <;> rw [hs3] at h
    · cases h
    dsimp only at h
    rw [Native.Columns.direct_native, run_pure] at h
    cases h
    rw [directPortable_eq]
    obtain ⟨hP, hz⟩ := pushZeros (ByteArray.emptyWithCapacity (count * 4)) (List.range' 0 (count * 4))
    have he : (ByteArray.emptyWithCapacity (count * 4)).size = 0 := rfl
    obtain ⟨h1, h2, h3⟩ := packed_fold columns hnd count hcol hsize _
      (by rw [hP, he, List.length_range', Nat.zero_add])
      (fun id => read_zeros _ (hz fun i => getElem!_neg _ _ (by rw [he]; omega)) 4 _)
      columns.size (Nat.le_refl _)
    refine ⟨fun id k => ?_, by simp only [Aligned, h1]; omega,
      hc1.trans ((spend_charges hs2).trans (allocate_charges hs3))⟩
    simp only [ColumnMap.get?, h1, Nat.mul_div_cancel _ (by decide : 0 < 4), read_word]
    by_cases hid : ∃ i < columns.size, columns[i]! = id
    · obtain ⟨i, hi, rfl⟩ := hid
      rw [h2 i hi]
      simp only [show ¬ columns[i]! ≥ count from Nat.not_le.mpr (hcol i hi), ite_false,
        Nat.add_one_ne_zero, beq_iff_eq, Nat.add_sub_cancel, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hi, (getElem!_pos columns i hi).symm⟩
      · rintro ⟨hk, he⟩
        exact col_inj hnd hi hk (by rw [getElem!_pos columns k hk, he])
    · have hz' := h3 id fun i hi he => hid ⟨i, hi, he⟩
      rw [hz']
      simp only [beq_self_eq_true, ite_true, ite_self, reduceCtorEq, false_iff]
      rintro ⟨hk, he⟩
      exact hid ⟨k, hk, by rw [getElem!_pos columns k hk, he]⟩
  · rename_i hc
    rw [run_ite'] at h
    split at h
    · rename_i hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      obtain ⟨hr, ha, hch⟩ := index_ok h hnd (fun id hid => by have := hlt id hid; omega) hc'.1
      exact ⟨hr, ha, hc1.trans hch⟩
    · obtain ⟨hr, ha, hch⟩ := buildHash_ok h hnd
      exact ⟨hr, ha, hc1.trans hch⟩


/-- `bytes` encodes `support` in `columns`: four bytes per term, and word `i` is the column of
support term `i`. -/
@[expose] def Encodes (columns : Array Nat) (support bytes : ByteArray) : Prop :=
  bytes.size = 4 * (support.size / 4) ∧
    ∀ i (_ : i < support.size / 4), ∃ hk : (Packed.read .u32 bytes i).toNat < columns.size,
      columns[(Packed.read .u32 bytes i).toNat] = (Packed.read .u32 support i).toNat

/-- On a support whose identifiers are all columns, `encode` succeeds; word `i` of the
result is the column of support term `i`. -/
theorem encode_some {limits : Limits} {columns : Array Nat} {s s' : Workspace} {m : ColumnMap}
    (hb : (ColumnMap.build limits columns).run.run s = (.ok m, s')) (hnd : columns.toList.Nodup)
    (hcs : columns.size ≤ 4294967296) {support : ByteArray} (hsz : support.size < USize.size)
    (native : Bool) (hpres : ∀ id ∈ Support.ids support, id ∈ columns) :
    ∃ bytes, m.encode support native = some bytes ∧ Encodes columns support bytes := by
  obtain ⟨hrep, hal, -⟩ := build_ok hb hnd
  have hlt : ∀ id k, m.get? id = some k → k < 4294967296 := fun id k h => by
    obtain ⟨hk, -⟩ := (hrep id k).mp h; omega
  rw [encode_eq m support native hal hlt hsz]
  obtain ⟨cs, hcs'⟩ := mapM_isSome (g := fun i => m.get? (idAt support i))
    (L := List.range' 0 (support.size / 4)) fun i hi => by
      have hmem : idAt support i ∈ columns :=
        hpres _ (by rw [ids_idAt]; exact List.mem_map_of_mem hi)
      obtain ⟨k, hk, he⟩ := Array.mem_iff_getElem.mp hmem
      exact Option.isSome_iff_exists.mpr ⟨k, (hrep _ k).mpr ⟨hk, he⟩⟩
  obtain ⟨hlen, hget⟩ := mapM_some hcs'
  simp only [List.length_range'] at hlen
  have hcsl : ∀ c ∈ cs, c < 2 ^ 32 := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact hlt _ _ (hget i (by simp; omega) hi)
  obtain ⟨h1, -, h3⟩ := pack_word cs hcsl (ByteArray.emptyWithCapacity support.size) rfl
  refine ⟨_, by rw [hcs']; rfl, by rw [h1, hlen]; exact Nat.zero_add _, fun i hi => ?_⟩
  have hw := h3 i (by omega)
  rw [show (ByteArray.emptyWithCapacity support.size).size / 4 + i = i from by
    show 0 / 4 + i = i; omega] at hw
  rw [read_word, hw]
  have := hget i (by simp; omega) (by omega)
  simp only [List.getElem_range', Nat.zero_add, Nat.one_mul] at this
  exact (hrep _ _).mp this

/-- If `encode` fails, some identifier of the support is not a column. -/
theorem encode_none {limits : Limits} {columns : Array Nat} {s s' : Workspace} {m : ColumnMap}
    (hb : (ColumnMap.build limits columns).run.run s = (.ok m, s')) (hnd : columns.toList.Nodup)
    (hcs : columns.size ≤ 4294967296) {support : ByteArray} (hsz : support.size < USize.size)
    {native : Bool} (h : m.encode support native = none) :
    ∃ id ∈ Support.ids support, id ∉ columns := by
  obtain ⟨hrep, hal, -⟩ := build_ok hb hnd
  have hlt : ∀ id k, m.get? id = some k → k < 4294967296 := fun id k h => by
    obtain ⟨hk, -⟩ := (hrep id k).mp h; omega
  rw [encode_eq m support native hal hlt hsz] at h
  cases hm : (List.range' 0 (support.size / 4)).mapM (fun i => m.get? (idAt support i)) with
  | some cs => rw [hm] at h; cases h
  | none =>
    obtain ⟨i, hi, hg⟩ := mapM_none hm
    refine ⟨idAt support i, by rw [ids_idAt]; exact List.mem_map_of_mem hi, fun hmem => ?_⟩
    obtain ⟨k, hk, he⟩ := Array.mem_iff_getElem.mp hmem
    rw [(hrep _ k).mpr ⟨hk, he⟩] at hg
    cases hg

/-- Column indices of a support preserve its term order: if the columns and the support are
strictly decreasing for `key`, the encoded column indices are strictly increasing. -/
theorem encode_increasing {α : Type} [LinearOrder α] (key : Nat → α) {columns : Array Nat}
    (hcol : ∀ a b (_ : a < b) (hb : b < columns.size), key columns[b] < key (columns[a]'(by omega)))
    {support bytes : ByteArray}
    (hsup : ∀ i j, i < j → j < support.size / 4 →
      key (Packed.read .u32 support j).toNat < key (Packed.read .u32 support i).toNat)
    (henc : Encodes columns support bytes) {i j : Nat} (hij : i < j) (hj : j < support.size / 4) :
    (Packed.read .u32 bytes i).toNat < (Packed.read .u32 bytes j).toNat := by
  obtain ⟨hki, hei⟩ := henc.2 i (by omega)
  obtain ⟨hkj, hej⟩ := henc.2 j hj
  have hs := hsup i j hij hj
  rcases Nat.lt_trichotomy (Packed.read .u32 bytes i).toNat (Packed.read .u32 bytes j).toNat with
    h | h | h
  · exact h
  · exfalso
    have : (Packed.read .u32 support j).toNat = (Packed.read .u32 support i).toNat := by
      rw [← hei, ← hej]; simp only [h]
    rw [this] at hs
    exact lt_irrefl _ hs
  · exfalso
    have := hcol _ _ h hki
    rw [hei, hej] at this
    exact lt_asymm hs this

/-- The column indices of a canonical polynomial's support are strictly increasing when the
columns are strictly decreasing in the context order. -/
theorem encode_canonical {context : Context} {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {columns : Array Nat}
    (hcol : ∀ a b (_ : a < b) (hb : b < columns.size),
      (order context).toSyn (mono T context.variables columns[b]) <
        (order context).toSyn (mono T context.variables (columns[a]'(by omega))))
    {bytes : ByteArray}
    (henc : Encodes columns p.support bytes) {i j : Nat} (hij : i < j) (hj : j < p.size) :
    (Packed.read .u32 bytes i).toNat < (Packed.read .u32 bytes j).toNat :=
  encode_increasing (fun id => (order context).toSyn (mono T context.variables id)) hcol
    (fun i j hij hj => hp.decreasing i j hij hj) henc hij hj

/-- info: 'HexGroebnerTheory.Refines.Columns.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_ok

/-- info: 'HexGroebnerTheory.Refines.Columns.encode_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encode_some

/-- info: 'HexGroebnerTheory.Refines.Columns.encode_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encode_none

/-- info: 'HexGroebnerTheory.Refines.Columns.encode_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encode_increasing

/-- info: 'HexGroebnerTheory.Refines.Columns.encode_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encode_canonical

end HexGroebnerTheory.Refines.Columns
