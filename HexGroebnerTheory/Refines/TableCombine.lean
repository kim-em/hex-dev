/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Table
import all HexGroebnerTheory.Refines.Table
public import Std.Do
meta import Std.Tactic.Do
import all HexGroebner.Monomial
import all HexGroebner.MonomialIndex
import all HexGroebner.Packed
import all HexGroebner.PackedWord

@[expose] public section

/-!
# Soundness of monomial-arena LCMs, products, quotients and product slices

`MonomialTable.combineOwned` takes the coordinatewise LCM, product or
quotient of two identifiers through either the packed route
(`Native.Monomial.prepare` and the bounded probe search
`Native.Monomial.search`) or the portable route (`internOwned` on the
computed coordinates). `Table.combine_spec` shows that on a valid table every
outcome is a valid extension, and a success returns the identifier of
`combineVec op` of the operands, reusing an existing identifier, with every
coordinate admitted (no product overflow, exact quotient).
`Table.products_spec` lifts this to `MonomialTable.productsWith`.
-/

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- Coordinatewise result of an LCM, product or truncated quotient. -/
def combineNat : MonomialTable.Operation → Nat → Nat → Nat
  | .lcm, x, y => max x y
  | .product, x, y => x + y
  | .quotient, x, y => x - y

/-- The native operation code of an operation. -/
def opCode : MonomialTable.Operation → Nat
  | .lcm => 0
  | .product => 1
  | .quotient => 2

/-- Coordinates admitted by an operation: a product does not overflow 32 bits
and a quotient is exact. -/
def Admits (op : MonomialTable.Operation) (x y : Nat) : Prop :=
  (op = .product → x + y ≤ 4294967295) ∧ (op = .quotient → y ≤ x)

/-- Coordinatewise LCM, product or truncated quotient of exponent vectors. -/
def combineVec (op : MonomialTable.Operation) {n : Nat} (u v : Hex.Mono n) : Hex.Mono n :=
  Hex.Vector.ofFn' fun i => combineNat op u[i] v[i]

/-- The outcome contract of `MonomialTable.combineOwned` on a valid table.
Every outcome is a valid extension; a success returns the identifier of the
combined exponents, an existing one whenever they were already interned, and
certifies that the operation admitted every coordinate. -/
def Combined (T : MonomialTable) (n : Nat) (op : MonomialTable.Operation) (a b : Nat)
    (r : InternResult) : Prop :=
  TableValid r.table n ∧ Extends T r.table ∧ r.table.hashBits = T.hashBits ∧
    r.table.count ≤ T.count + 1 ∧
    match r.result with
    | .ok id => a < T.count ∧ b < T.count ∧ id < r.table.count ∧
        vec r.table n id = combineVec op (vec T n a) (vec T n b) ∧
        (∀ i : Fin n, Admits op (vec T n a)[i] (vec T n b)[i]) ∧
        ∀ id0 < T.count, vec T n id0 = combineVec op (vec T n a) (vec T n b) →
          id = id0 ∧ r.table.count = T.count
    | .error _ => r.table.count = T.count

/-- The `k`th identifier of a packed little-endian `UInt32` identifier slice. -/
def slot (support : ByteArray) (k : Nat) : Nat := (Packed.read .u32 support k).toNat

/-- The `k`th output of a product slice: an identifier of the final table whose
exponents are the product of the `k`th support identifier and the multiplier. -/
def ProductAt (T : MonomialTable) (n : Nat) (support output : ByteArray) (monomial start k : Nat) :
    Prop :=
  slot support (start + k) < T.count ∧ monomial < T.count ∧ slot output k < T.count ∧
    vec T n (slot output k) = combineVec .product (vec T n (slot support (start + k))) (vec T n monomial) ∧
    ∀ i : Fin n, (vec T n (slot support (start + k)))[i] + (vec T n monomial)[i] ≤ 4294967295

/-- The outcome contract of `MonomialTable.productsWith` on a valid table. -/
def Multiplied (T : MonomialTable) (n : Nat) (support : ByteArray) (monomial start count : Nat)
    (r : ProductResult) : Prop :=
  TableValid r.table n ∧ Extends T r.table ∧ r.table.hashBits = T.hashBits ∧
    match r.result with
    | .ok output => output.size = 4 * (min (support.size / 4) (start + count) - start) ∧
        ∀ k < min (support.size / 4) (start + count) - start,
          ProductAt r.table n support output monomial start k
    | .error _ => True

/-- The maximum of the first `k` values of `f`. -/
def rawMax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (rawMax f k) (f k)

namespace Table

theorem toNat_toUInt64 {x : Nat} (h : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem fill_coord (op : MonomialTable.Operation) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : ¬ ((opCode op == 1 && x.toUInt64 + y.toUInt64 > 4294967295) ||
      (opCode op == 2 && y.toUInt64 > x.toUInt64)) = true) :
    Admits op x y ∧ combineNat op x y < 2 ^ 32 ∧
      (if opCode op == 0 then max x.toUInt64 y.toUInt64 else if opCode op == 1 then
        x.toUInt64 + y.toUInt64 else x.toUInt64 - y.toUInt64) = (combineNat op x y).toUInt64 := by
  have ex := toNat_toUInt64 (show x < 2 ^ 64 by omega)
  have ey := toNat_toUInt64 (show y < 2 ^ 64 by omega)
  have e4 : (4294967295 : UInt64).toNat = 4294967295 := rfl
  cases op <;> simp only [opCode, combineNat, Admits] at h ⊢
  · refine ⟨⟨by simp, by simp⟩, by omega, ?_⟩
    simp only [Nat.reduceBEq, ↓reduceIte]
    rw [show max x.toUInt64 y.toUInt64 = if x.toUInt64 ≤ y.toUInt64 then y.toUInt64 else x.toUInt64
      from rfl]
    by_cases hxy : x ≤ y
    · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, ex, ey]; exact hxy), Nat.max_eq_right hxy]
    · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, ex, ey]; exact hxy), Nat.max_eq_left (by omega)]
  · simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, ex, ey, e4] at h
    have : x + y ≤ 4294967295 := by
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h
      omega
    refine ⟨⟨fun _ => this, by simp⟩, by omega, ?_⟩
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [toNat_toUInt64 (by omega), UInt64.toNat_add, ex, ey, Nat.mod_eq_of_lt (by omega)]
  · simp only [GT.gt, UInt64.lt_iff_toNat_lt, ex, ey] at h
    have : y ≤ x := by
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_or, decide_eq_true_eq] at h
      omega
    refine ⟨⟨by simp, fun _ => this⟩, by omega, ?_⟩
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [toNat_toUInt64 (by omega), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ex, ey]; exact this), ex, ey]

/-- Coordinate `i` of packed row `row` in an arena of width `w` and arity `n`. -/
def rowRead (source : ByteArray) (w n row i : Nat) : Nat := Native.read source w ((row * n + i) * w)

/-- The coordinates of an operation applied to two packed rows. -/
def rowOp (op : MonomialTable.Operation) (source : ByteArray) (w n left right : Nat) (i : Nat) : Nat :=
  combineNat op (rowRead source w n left i) (rowRead source w n right i)

theorem rowRead_lt {source : ByteArray} {w : Nat} (hw : w ≤ 4) (n row i : Nat) :
    rowRead source w n row i < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Raw.read_lt _ _ _)
    (by rw [show (2 : Nat) ^ 32 = 256 ^ 4 by norm_num]; exact Nat.pow_le_pow_right (by decide) hw)

theorem toNat_mod64 (x : UInt64) : x.toNat % 256 ^ 8 = x.toNat :=
  Nat.mod_eq_of_lt x.toNat_lt

theorem rawMax_lt {f : Nat → Nat} {k B : Nat} (hB : 0 < B) (h : ∀ i < k, f i < B) : rawMax f k < B := by
  induction k with
  | zero => exact hB
  | succ k ih =>
    simp only [rawMax]
    exact Nat.max_lt.mpr ⟨ih fun i hi => h i (by omega), h k (by omega)⟩

theorem le_rawMax {f : Nat → Nat} {k i : Nat} (hi : i < k) : f i ≤ rawMax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [rawMax]
    rcases Nat.lt_or_ge i k with e | e
    · exact Nat.le_trans (ih e) (Nat.le_max_left _ _)
    · have : i = k := by omega
      subst this; exact Nat.le_max_right _ _

private theorem max_toUInt64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    max x.toUInt64 y.toUInt64 = (max x y).toUInt64 := by
  rw [show max x.toUInt64 y.toUInt64 = if x.toUInt64 ≤ y.toUInt64 then y.toUInt64 else x.toUInt64
    from rfl]
  have ex := toNat_toUInt64 hx
  have ey := toNat_toUInt64 hy
  by_cases hxy : x ≤ y
  · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, ex, ey]; exact hxy), Nat.max_eq_right hxy]
  · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, ex, ey]; exact hxy), Nat.max_eq_left (by omega)]

/-- `Native.Monomial.fill` writes the coordinates of the operation and the
accumulated degree, support mask, additive hash and maximum coordinate. -/
theorem fill_spec (op : MonomialTable.Operation) (w n left right : Nat) (source : ByteArray)
    (hw : w ≤ 4) :
    ∀ (k index : Nat) (degree mask hash largest : UInt64) (ws ws' : ByteArray),
      index + k = n → n * 4 + 28 ≤ ws.size →
      degree = (rawSum (rowOp op source w n left right) index).toUInt64 →
      mask = rawMask (rowOp op source w n left right) index →
      hash = rawHash (rowOp op source w n left right) index →
      largest = (rawMax (rowOp op source w n left right) index).toUInt64 →
      (∀ i < index, rowOp op source w n left right i < 2 ^ 32) →
      Native.Monomial.fill (opCode op) w n left right index source degree mask hash largest k ws =
        some ws' →
      (∀ i < n, Admits op (rowRead source w n left i) (rowRead source w n right i) ∨ i < index) ∧
      (∀ i < n, rowOp op source w n left right i < 2 ^ 32) ∧ ws'.size = ws.size ∧
      (∀ i < n, Native.read ws' 4 (i * 4) =
        if i < index then Native.read ws 4 (i * 4) else rowOp op source w n left right i) ∧
      Native.read ws' 8 (n * 4) = (rawSum (rowOp op source w n left right) n).toUInt64.toNat ∧
      Native.read ws' 8 (n * 4 + 8) = (rawMask (rowOp op source w n left right) n).toNat ∧
      Native.read ws' 8 (n * 4 + 16) = (rawHash (rowOp op source w n left right) n).toNat ∧
      Native.read ws' 4 (n * 4 + 24) = rawMax (rowOp op source w n left right) n := by
  intro k
  induction k with
  | zero =>
    intro index degree mask hash largest ws ws' hk hs hd hm hh hl hf hfill
    simp only [Native.Monomial.fill, Option.some.injEq] at hfill
    subst hfill
    have hk' : index = n := by omega
    subst hk'
    have hmax := rawMax_lt (by norm_num) hf
    refine ⟨fun i hi => Or.inr hi, hf, by simp, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_left hi]
      repeat rw [Raw.read_write_other _ _ _ _ _ _ (by omega)]
    · repeat rw [Raw.read_write_other _ _ _ _ _ _ (by omega)]
      rw [Raw.read_write_same _ _ _ _ (by omega), toNat_mod64, hd]
    · repeat rw [Raw.read_write_other _ _ _ _ _ _ (by omega)]
      rw [Raw.read_write_same _ _ _ _ (by simp; omega), toNat_mod64, hm]
    · repeat rw [Raw.read_write_other _ _ _ _ _ _ (by omega)]
      rw [Raw.read_write_same _ _ _ _ (by simp; omega), toNat_mod64, hh]
    · rw [Raw.read_write_same _ _ _ _ (by simp; omega), hl, toNat_toUInt64 (by omega),
        Nat.mod_eq_of_lt (by norm_num; omega)]
  | succ k ih =>
    intro index degree mask hash largest ws ws' hk hs hd hm hh hl hf hfill
    simp only [Native.Monomial.fill] at hfill
    split at hfill
    · simp at hfill
    rename_i hc
    have hx := rowRead_lt hw (source := source) n left index
    have hy := rowRead_lt hw (source := source) n right index
    obtain ⟨hadm, hlt, hz⟩ := fill_coord op hx hy hc
    simp only [rowRead] at hz
    rw [hz] at hfill
    have hF : rowOp op source w n left right index = combineNat op (rowRead source w n left index)
      (rowRead source w n right index) := rfl
    have hF' : rowOp op source w n left right index = combineNat op
      (Native.read source w ((left * n + index) * w)) (Native.read source w ((right * n + index) * w)) := rfl
    rw [← hF] at hlt
    rw [← hF'] at hfill
    have hF64 : rowOp op source w n left right index < 2 ^ 64 := by omega
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih (index + 1) _ _ _ _ _ ws' (by omega)
      (by simp; omega) (by rw [hd]; simp only [rawSum, Nat.toUInt64_eq, UInt64.ofNat_add])
      (by
        rw [hm]; simp only [rawMask]
        by_cases e : rowOp op source w n left right index = 0
        · simp [e]
        · have : ¬ ((rowOp op source w n left right index).toUInt64 == 0) = true := by
            intro h'
            apply e
            have := congrArg UInt64.toNat (beq_iff_eq.mp h')
            rwa [toNat_toUInt64 hF64] at this
          rw [ite_eq_right this, ite_eq_left e])
      (by rw [hh]; rfl)
      (by rw [hl, max_toUInt64 (by have := rawMax_lt (by norm_num) hf; omega) hF64]; rfl)
      (fun i hi => by
        rcases Nat.lt_or_ge i index with e | e
        · exact hf i e
        · have : i = index := by omega
          subst this; exact hlt)
      hfill
    refine ⟨fun i hi => ?_, i2, by rw [i3]; simp, fun i hi => ?_, i5, i6, i7, i8⟩
    · rcases i1 i hi with h' | h'
      · exact Or.inl h'
      · rcases Nat.lt_or_ge i index with e | e
        · exact Or.inr e
        · have : i = index := by omega
          subst this; exact Or.inl hadm
    · rw [i4 i hi]
      by_cases e : i < index
      · rw [ite_eq_left (by omega), ite_eq_left e,
          Raw.read_write_other _ _ _ _ _ _ (by omega)]
      · by_cases e' : i = index
        · subst e'
          rw [ite_eq_left (by omega), ite_eq_right e, Raw.read_write_same _ _ _ _ (by omega),
            toNat_toUInt64 hF64, Nat.mod_eq_of_lt (by norm_num; omega)]
        · rw [ite_eq_right (by omega), ite_eq_right e]

/-- `Native.Monomial.equalAux` compares a packed row with `k` prepared coordinates. -/
theorem equalAux_iff (w n id : Nat) (source candidate : ByteArray) :
    ∀ k index, Native.Monomial.equalAux w n id index source candidate k = true ↔
      ∀ i, index ≤ i → i < index + k → rowRead source w n id i = Native.read candidate 4 (i * 4) := by
  intro k
  induction k with
  | zero => intro index; simp [Native.Monomial.equalAux]; intro i h1 h2; omega
  | succ k ih =>
    intro index
    simp only [Native.Monomial.equalAux, Bool.and_eq_true, beq_iff_eq, ih (index + 1), rowRead]
    constructor
    · rintro ⟨h0, h1⟩ i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with e | e
      · subst e; exact h0
      · exact h1 i (by omega) (by omega)
    · intro h
      exact ⟨h index (Nat.le_refl _) (by omega), fun i hi1 hi2 => h i (by omega) (by omega)⟩

/-- The candidate's probe position: the bucket array is nonempty, `cursor` is a
position on the probe sequence of the hash of `v`, and every earlier position
of that sequence is occupied by an identifier whose exponents are not `v`. -/
def Probe (T : MonomialTable) (n : Nat) (v : Hex.Mono n) (cursor : Nat) : Prop :=
  0 < T.index.capacity ∧ ∃ t, cursor = Index.pos (hashOf T.hashBits v) T.index.capacity t ∧
    ∀ s < t, T.index.entry (Index.pos (hashOf T.hashBits v) T.index.capacity s) ≠ 0 ∧
      vec T n (T.index.entry (Index.pos (hashOf T.hashBits v) T.index.capacity s) - 1) ≠ v

theorem Probe.lt {T : MonomialTable} {n : Nat} {v : Hex.Mono n} {cursor : Nat}
    (hp : Probe T n v cursor) : cursor < T.index.capacity := by
  obtain ⟨hc, t, rfl, -⟩ := hp
  exact Index.pos_lt _ hc t

/-- Bucket positions fit a machine word. -/
theorem Probe.lt64 {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n}
    {cursor : Nat} (hp : Probe T n v cursor) : cursor < 2 ^ 64 := by
  have := hp.lt
  have := h.index.bound
  have := h.count
  omega

private theorem count_pos {T : MonomialTable} {n : Nat} (h : TableValid T n)
    (hc : 0 < T.index.capacity) : 0 < T.count := by
  rcases Nat.eq_zero_or_pos T.count with e | e
  · have := h.index.empty e; omega
  · exact e

/-- One probe past an occupied bucket whose identifier is not `v`. -/
theorem Probe.next {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n}
    {cursor : Nat} (hp : Probe T n v cursor) (h0 : T.index.entry cursor ≠ 0)
    (hne : vec T n (T.index.entry cursor - 1) ≠ v) :
    Probe T n v ((cursor + 1) &&& (T.index.capacity - 1)) := by
  obtain ⟨hc, t, rfl, ho⟩ := hp
  obtain ⟨-, hpow⟩ := h.index.capacity (count_pos h hc)
  refine ⟨hc, t + 1, Index.pos_succ _ hpow t, fun s hs => ?_⟩
  rcases Nat.lt_or_ge s t with e | e
  · exact ho s e
  · obtain rfl : s = t := by omega
    exact ⟨h0, hne⟩

/-- Reaching an empty bucket certifies that no identifier has exponents `v`:
an equal identifier is stored on the same probe sequence with no empty bucket
before it, so it would lie before this position and have been rejected. -/
theorem Probe.fresh {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n}
    {cursor : Nat} (hp : Probe T n v cursor) (h0 : T.index.entry cursor = 0) :
    ∀ j < T.count, vec T n j ≠ v := by
  obtain ⟨-, t, rfl, ho⟩ := hp
  intro j hj e
  obtain ⟨u, -, he, hu⟩ := h.index.find j hj
  have hpc : ∀ s, Index.pos (T.hashAt j) T.index.capacity s =
      Index.pos (hashOf T.hashBits v) T.index.capacity s :=
    fun s => Index.pos_congr (by rw [h.hash j hj, e]) s
  rw [hpc] at he
  rcases Nat.lt_trichotomy u t with hlt | rfl | hgt
  · exact (ho u hlt).2 (by rw [he, Nat.add_sub_cancel]; exact e)
  · omega
  · exact hu t hgt (by rw [hpc]; exact h0)

/-- The probe sequence of `v` starts at its home bucket of a nonempty table. -/
theorem Probe.start {T : MonomialTable} {n : Nat} (h : TableValid T n) (v : Hex.Mono n)
    (hc : 0 < T.count) : Probe T n v (T.index.slot (hashOf T.hashBits v)) := by
  obtain ⟨hle, -⟩ := h.index.capacity hc
  refine ⟨by omega, 0, ?_, fun s hs => by omega⟩
  rw [Index.slot_eq, Index.pos_zero _ (by omega)]

/-- A fingerprint mismatch certifies the stored identifier is not `v`. -/
theorem vec_ne_of_print {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n}
    {cursor : Nat} (hb : cursor < T.index.capacity) (h0 : T.index.entry cursor ≠ 0)
    (hid : T.index.entry cursor - 1 < T.count)
    (hfp : (T.index.fingerprint cursor).toNat ≠ (hashOf T.hashBits v &&& 4294967295).toNat) :
    vec T n (T.index.entry cursor - 1) ≠ v := by
  intro e
  exact hfp (by rw [h.index.print cursor hb h0, h.hash _ hid, e])

/-- `Native.Monomial.equalPortable` decides equality of a table row with
prepared coordinates. -/
theorem equalPortable_iff {T : MonomialTable} {n : Nat} (h : TableValid T n) (hn0 : n ≠ 0)
    (hn4 : n ≤ 4096) {width : UInt8} {arity : UInt64} (hw : width.toNat = T.width.bytes)
    (hn : arity.toNat = n) {id : Nat} (hid : id < T.count) {candidate : ByteArray}
    (hcs : candidate.size = n * 4 + 28) {v : Hex.Mono n}
    (hv : ∀ i (hi : i < n), Native.read candidate 4 (i * 4) = v[i]) :
    Native.Monomial.equalPortable width arity id.toUInt64 T.exponents candidate = true ↔
      vec T n id = v := by
  have hid64 : id.toUInt64.toNat = id := toNat_toUInt64 (by have := h.count; omega)
  have hwb : 0 < T.width.bytes := by cases T.width <;> decide
  have hsz : T.exponents.size / (n * T.width.bytes) = T.count := by
    rw [h.exponents, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) hwb)]
  unfold Native.Monomial.equalPortable
  rw [hw, hn, hid64]
  have hval : ((T.width.bytes != 1 && T.width.bytes != 2 && T.width.bytes != 4) || n == 0 ||
      decide (n > 4096) || T.exponents.size % (n * T.width.bytes) != 0 ||
      decide (id ≥ T.exponents.size / (n * T.width.bytes)) || candidate.size != n * 4 + 28) = false := by
    rw [hsz, hcs, h.exponents, Nat.mul_assoc, Nat.mul_mod_left]
    cases T.width <;> simp [Width.bytes] <;> omega
  simp only [hval, Bool.false_eq_true, ↓reduceIte]
  rw [equalAux_iff]
  constructor
  · intro hq
    apply Vector.ext; intro i hi
    have := hq i (by omega) (by omega)
    unfold rowRead at this
    rw [getElem_vec _ _ _ _ hi, toNat_exponent, h.arity, this, hv i hi]
  · intro e i _ hi
    rw [hv i (by omega), ← e, getElem_vec _ _ _ _ (by omega), toNat_exponent, h.arity]; rfl

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem search_triple {T : MonomialTable} {n : Nat} (h : TableValid T n) (v : Hex.Mono n)
    (width : UInt8) (arity count hash link quantum : UInt64) (candidate : ByteArray) (allowance : Nat)
    (hw : width.toNat = T.width.bytes) (hn : arity.toNat = n) (hc : count.toNat = T.count)
    (hh : hash = hashOf T.hashBits v) (hv : ∀ i (hi : i < n), Native.read candidate 4 (i * 4) = v[i]) :
    Std.Do.Triple (m := Id) (Native.Monomial.searchPortable width arity count hash link quantum
        T.exponents T.index candidate allowance) ⌜Probe T n v link.toNat⌝
      (PostCond.noThrow fun r => ⌜(r.status = 1 → r.id < T.count ∧ vec T n r.id = v) ∧
        (r.status ≠ 1 → r.status ≠ 2 → r.status ≠ 3 → r.status ≠ 4 → Probe T n v r.link) ∧
        (r.status = 2 → ∀ j < T.count, vec T n j ≠ v)⌝) := by
  unfold Native.Monomial.searchPortable
  dsimp only [Id.run]
  split
  · mvcgen
    all_goals simp
  rename_i hval
  have hval' := hval
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
    not_or, Decidable.not_not] at hval'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hn0⟩, hn4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcs⟩ := hval'
  rw [hn] at hn0 hn4 hcs
  replace hn4 : n ≤ 4096 := by omega
  generalize hrb : Native.read T.index 4 = rb
  generalize heq : Native.Monomial.equalPortable width arity = eqf
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜(r.status = 1 → r.id < T.count ∧ vec T n r.id = v) ∧
        (r.status ≠ 1 → r.status ≠ 2 → r.status ≠ 3 → r.status ≠ 4 → Probe T n v r.link) ∧
        (r.status = 2 → ∀ j < T.count, vec T n j ≠ v)⌝)
      (onContinue := fun _ b => ⌜Probe T n v b.1⌝)
  case vc1 | vc3 | vc5 => exact Or.inr ⟨_, rfl, trivial, by simp, by simp, by simp⟩
  case vc2 =>
    rename_i pref cur suff hl b hwk h0 hinv
    rcases hinv with ⟨_, hp⟩ | ⟨a, _, hnil, _⟩
    · have he0 : T.index.entry b.2.1 = 0 := by rw [Index.entry_eq_read, hrb]; simpa using h0
      exact Or.inr ⟨_, rfl, trivial, by simp, by simp, fun _ => hp.fresh h he0⟩
    · simp at hnil
  case vc4 =>
    rename_i pref cur suff hl b hwk h0 hid hfp hinv
    rcases hinv with ⟨_, hp⟩ | ⟨a, _, hnil, _⟩
    · have h0' : T.index.entry b.2.1 ≠ 0 := by rw [Index.entry_eq_read, hrb]; simpa using h0
      have hid' : T.index.entry b.2.1 - 1 < T.count := by
        rw [Index.entry_eq_read, hrb, ← hc]; simpa using hid
      have hfp' : (T.index.fingerprint b.2.1).toNat ≠ (hashOf T.hashBits v &&& 4294967295).toNat := by
        rw [Index.fingerprint_toNat, hrb, ← hh]; simpa using hfp
      exact Or.inl ⟨trivial, hp.next h h0' (vec_ne_of_print h hp.lt h0' hid' hfp')⟩
    · simp at hnil
  case vc6 =>
    rename_i pref cur suff hl b hwk h0 hid hfp hwk2 he hinv
    have hid' : rb (b.2.1 * 8) - 1 < T.count := by rw [← hc]; simpa using hid
    rw [← heq] at he
    exact Or.inr ⟨_, rfl, trivial,
      fun _ => ⟨hid', (equalPortable_iff h hn0 hn4 hw hn hid' hcs hv).mp he⟩, by simp, by simp⟩
  case vc7 =>
    rename_i pref cur suff hl b hwk h0 hid hfp hwk2 he hinv
    rcases hinv with ⟨_, hp⟩ | ⟨a, _, hnil, _⟩
    · have h0' : T.index.entry b.2.1 ≠ 0 := by rw [Index.entry_eq_read, hrb]; simpa using h0
      have hid' : T.index.entry b.2.1 - 1 < T.count := by
        rw [Index.entry_eq_read, hrb, ← hc]; simpa using hid
      rw [← heq] at he
      refine Or.inl ⟨trivial, hp.next h h0' fun e => he ?_⟩
      have := (equalPortable_iff h hn0 hn4 hw hn hid' hcs hv).mpr e
      rwa [Index.entry_eq_read, hrb] at this
    · simp at hnil
  case vc8 =>
    rename_i hpre
    exact Or.inl ⟨trivial, hpre⟩
  case vc9 =>
    rename_i r a hr hinv
    rcases hinv with ⟨hn', _⟩ | ⟨a', ha, _, hpost⟩
    · simp [hn'] at hr
    · rw [hr] at ha; cases ha; exact hpost
  case vc10 =>
    rename_i r hr hinv
    rcases hinv with ⟨_, hp⟩ | ⟨a, ha, _⟩
    · exact ⟨by simp, fun _ _ _ _ => hp, by simp⟩
    · simp [hr] at ha

/-- `Native.Monomial.search` continues the probe sequence of `v`: a hit is an
identifier with exponents `v`, an empty bucket certifies that `v` is absent,
and an exhausted quantum returns the next probe position. -/
theorem search_spec {T : MonomialTable} {n : Nat} (h : TableValid T n) (v : Hex.Mono n)
    (width : UInt8) (arity count hash link quantum : UInt64) (candidate : ByteArray) (allowance : Nat)
    (hw : width.toNat = T.width.bytes) (hn : arity.toNat = n) (hc : count.toNat = T.count)
    (hh : hash = hashOf T.hashBits v) (hv : ∀ i (hi : i < n), Native.read candidate 4 (i * 4) = v[i])
    (hpre : Probe T n v link.toNat) :
    let r := Native.Monomial.search width arity count hash link quantum T.exponents T.index
      candidate allowance
    (r.status = 1 → r.id < T.count ∧ vec T n r.id = v) ∧
      (r.status ≠ 1 → r.status ≠ 2 → r.status ≠ 3 → r.status ≠ 4 → Probe T n v r.link) ∧
      (r.status = 2 → ∀ j < T.count, vec T n j ≠ v) :=
  search_triple h v width arity count hash link quantum candidate allowance hw hn hc hh hv hpre

/-- `Native.Monomial.prepare` writes the operation's coordinates and their
degree, support mask, additive hash and maximum into the workspace. -/
theorem prepare_spec (op : MonomialTable.Operation) {c width : UInt8} (hc : c.toNat = opCode op)
    (hw : width.toNat ≤ 4) {arity count left right : UInt64} {source ws ws' : ByteArray}
    (h : Native.Monomial.prepare c width arity count left right source ws = some ws') :
    ws.size = arity.toNat * 4 + 28 ∧
      (∀ i < arity.toNat, Admits op (rowRead source width.toNat arity.toNat left.toNat i)
        (rowRead source width.toNat arity.toNat right.toNat i)) ∧
      (∀ i < arity.toNat, rowOp op source width.toNat arity.toNat left.toNat right.toNat i < 2 ^ 32) ∧
      ws'.size = ws.size ∧
      (∀ i < arity.toNat, Native.read ws' 4 (i * 4) =
        rowOp op source width.toNat arity.toNat left.toNat right.toNat i) ∧
      Native.read ws' 8 (arity.toNat * 4) =
        (rawSum (rowOp op source width.toNat arity.toNat left.toNat right.toNat) arity.toNat).toUInt64.toNat ∧
      Native.read ws' 8 (arity.toNat * 4 + 8) =
        (rawMask (rowOp op source width.toNat arity.toNat left.toNat right.toNat) arity.toNat).toNat ∧
      Native.read ws' 8 (arity.toNat * 4 + 16) =
        (rawHash (rowOp op source width.toNat arity.toNat left.toNat right.toNat) arity.toNat).toNat ∧
      Native.read ws' 4 (arity.toNat * 4 + 24) =
        rawMax (rowOp op source width.toNat arity.toNat left.toNat right.toNat) arity.toNat := by
  unfold Native.Monomial.prepare Native.Monomial.preparePortable at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hval
  have hs : ws.size = arity.toNat * 4 + 28 := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hval
    exact hval.2
  rw [hc] at h
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := fill_spec op _ _ _ _ source hw arity.toNat 0 0 0 0 0 ws ws'
    (by omega) (by omega) rfl rfl rfl rfl (fun i hi => by omega) h
  refine ⟨hs, fun i hi => (i1 i hi).resolve_right (by omega), i2, i3, fun i hi => ?_, i5, i6, i7, i8⟩
  rw [i4 i hi, ite_eq_right (by omega)]

/-- Tables that agree on every field except the work counter and workspace. -/
structure Same (T T' : MonomialTable) : Prop where
  arity : T'.arity = T.arity
  width : T'.width = T.width
  exponents : T'.exponents = T.exponents
  metadata : T'.metadata = T.metadata
  count : T'.count = T.count
  index : T'.index = T.index
  hashBits : T'.hashBits = T.hashBits

theorem Same.eq {T T' : MonomialTable} (h : Same T T') :
    T' = { T with work := T'.work, workspace := T'.workspace } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases T; cases T'; simp_all

theorem Same.valid {T T' : MonomialTable} {n : Nat} (hs : Same T T') (h : TableValid T n) :
    TableValid T' n := by
  rw [hs.eq]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

theorem Same.vec {T T' : MonomialTable} (hs : Same T T') (n : Nat) : vec T' n = vec T n := by
  rw [hs.eq]; rfl

theorem Same.extends {T T' : MonomialTable} (hs : Same T T') : Extends T T' := by
  rw [hs.eq]; exact ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem rawMask_add (f g : Nat → Nat) (k : Nat) :
    rawMask (fun i => f i + g i) k = rawMask f k ||| rawMask g k := by
  induction k with
  | zero => simp [rawMask]
  | succ k ih =>
    simp only [rawMask, ih]
    by_cases hf : f k = 0 <;> by_cases hg : g k = 0 <;> simp [hf, hg] <;> ac_rfl

theorem rawHash_add (f g : Nat → Nat) (k : Nat) :
    rawHash (fun i => f i + g i) k = rawHash f k + rawHash g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rawHash, ih, Nat.toUInt64_eq, UInt64.ofNat_add, UInt64.add_mul]
    ac_rfl

theorem getElem_combineVec (op : MonomialTable.Operation) {n : Nat} (u v : Hex.Mono n) (i : Nat)
    (hi : i < n) : (combineVec op u v)[i] = combineNat op u[i] v[i] := by
  simp [combineVec]

theorem rowRead_eq {T : MonomialTable} {n : Nat} (h : TableValid T n) (id i : Nat) (hi : i < n) :
    rowRead T.exponents T.width.bytes n id i = (vec T n id)[i] := by
  rw [getElem_vec _ _ _ _ hi, toNat_exponent, h.arity]; rfl

theorem rowOp_eq {T : MonomialTable} {n : Nat} (h : TableValid T n) (op : MonomialTable.Operation)
    (a b i : Nat) (hi : i < n) :
    rowOp op T.exponents T.width.bytes n a b i = (combineVec op (vec T n a) (vec T n b))[i] := by
  rw [getElem_combineVec _ _ _ _ hi, rowOp, rowRead_eq h _ _ hi, rowRead_eq h _ _ hi]

theorem coord_combineVec {T : MonomialTable} {n : Nat} (h : TableValid T n) (op : MonomialTable.Operation)
    (a b : Nat) : ∀ i < n,
      coord (combineVec op (vec T n a) (vec T n b)) i = rowOp op T.exponents T.width.bytes n a b i :=
  fun i hi => by rw [rowOp_eq h _ _ _ _ hi]; simp [coord, hi]

theorem rawSum_le {f : Nat → Nat} {k B : Nat} (h : ∀ i < k, f i ≤ B) : rawSum f k ≤ k * B := by
  induction k with
  | zero => simp [rawSum]
  | succ k ih =>
    simp only [rawSum, Nat.succ_mul]
    have := ih fun i hi => h i (by omega)
    have := h k (by omega)
    omega

/-- What the packed route reads back from its prepared workspace. -/
structure Prepared (T : MonomialTable) (n : Nat) (op : MonomialTable.Operation) (a b : Nat)
    (P : ByteArray) : Prop where
  size : P.size = n * 4 + 28
  coord : ∀ i (hi : i < n), Native.read P 4 (i * 4) = (combineVec op (vec T n a) (vec T n b))[i]
  admits : ∀ i : Fin n, Admits op (vec T n a)[i] (vec T n b)[i]
  degree : (Packed.read64 P (n * 4)).toNat = ∑ i : Fin n, (combineVec op (vec T n a) (vec T n b))[i]
  mask : Packed.read64 P ((n + 2) * 4) = maskOf (combineVec op (vec T n a) (vec T n b))
  hash : reduceHash T.hashBits (Packed.read64 P ((n + 4) * 4)) =
    hashOf T.hashBits (combineVec op (vec T n a) (vec T n b))
  largest : ∀ i (hi : i < n),
    (combineVec op (vec T n a) (vec T n b))[i] ≤ (Packed.read .u32 P (n + 6)).toNat

theorem read64_eq {P : ByteArray} {off : Nat} {x : UInt64} (h : Native.read P 8 off = x.toNat) :
    Packed.read64 P off = x :=
  UInt64.toNat_inj.mp (by rw [Raw.toNat_read64, h])

theorem vec_lt {T : MonomialTable} (n id i : Nat) (hi : i < n) : (vec T n id)[i] < 2 ^ 32 := by
  rw [getElem_vec _ _ _ _ hi]
  have := exponent_lt T id i
  have : 256 ^ T.width.bytes ≤ 2 ^ 32 := by cases T.width <;> decide
  omega

theorem sum_lt {n : Nat} (hn : n ≤ 4096) (v : Hex.Mono n) (hv : ∀ i (hi : i < n), v[i] < 2 ^ 32) :
    ∑ i : Fin n, v[i] < 2 ^ 63 := by
  rw [sum_eq_rawSum]
  have := rawSum_le (f := coord v) (k := n) (B := 2 ^ 32) fun i hi => by
    simp only [coord, hi, dite_true]; exact Nat.le_of_lt (hv i hi)
  have : n * 2 ^ 32 ≤ 4096 * 2 ^ 32 := Nat.mul_le_mul_right _ hn
  omega

/-- The workspace prepared by `Native.Monomial.prepare` from a valid table. -/
theorem prepared_fill {T : MonomialTable} (h : TableValid T T.arity) (op : MonomialTable.Operation)
    {a b : Nat} (ha : a < T.count) (hb : b < T.count) (hn4 : T.arity ≤ 4096) {code : UInt8}
    (hc : code.toNat = opCode op) {ws prepared : ByteArray}
    (hprep : Native.Monomial.prepare code T.width.bytes.toUInt8 T.arity.toUInt64 T.count.toUInt64
      a.toUInt64 b.toUInt64 T.exponents ws = some prepared) :
    Prepared T T.arity op a b prepared := by
  have hcount := h.count
  have hn64 : T.arity.toUInt64.toNat = T.arity := toNat_toUInt64 (by omega)
  have ha64 : a.toUInt64.toNat = a := toNat_toUInt64 (by omega)
  have hb64 : b.toUInt64.toNat = b := toNat_toUInt64 (by omega)
  have hw4 : T.width.bytes.toUInt8.toNat = T.width.bytes := by cases T.width <;> rfl
  have hwle : T.width.bytes ≤ 4 := by cases T.width <;> decide
  obtain ⟨s0, adm, lt32, s1, co, deg, msk, hsh, lrg⟩ :=
    prepare_spec op hc (by rw [hw4]; exact hwle) hprep
  simp only [hn64, ha64, hb64, hw4] at s0 adm lt32 co deg msk hsh lrg
  have hF := coord_combineVec h op a b
  refine ⟨by rw [s1, s0], fun i hi => by rw [co i hi, rowOp_eq h _ _ _ _ hi], fun i => ?_, ?_, ?_, ?_,
    fun i hi => ?_⟩
  · have := adm i i.2
    rwa [rowRead_eq h _ _ i.2, rowRead_eq h _ _ i.2] at this
  · rw [Raw.toNat_read64, deg, sum_eq_rawSum, rawSum_congr hF]
    apply toNat_toUInt64
    have := rawSum_le (f := rowOp op T.exponents T.width.bytes T.arity a b) (k := T.arity)
      (B := 2 ^ 32) fun i hi => Nat.le_of_lt (lt32 i hi)
    have : T.arity * 2 ^ 32 ≤ 4096 * 2 ^ 32 := Nat.mul_le_mul_right _ hn4
    omega
  · rw [read64_eq (by rw [show (T.arity + 2) * 4 = T.arity * 4 + 8 by ring]; exact msk), maskOf_eq,
      rawMask_congr hF]
  · rw [read64_eq (by rw [show (T.arity + 4) * 4 = T.arity * 4 + 16 by ring]; exact hsh), hashOf,
      rawHash_congr hF]
  · rw [Raw.toNat_read, Width.bytes, show (T.arity + 6) * 4 = T.arity * 4 + 24 by ring, lrg,
      ← rowOp_eq h _ _ _ _ hi]
    exact le_rawMax hi

theorem read64_write_other (d : ByteArray) (k off v off' : Nat) (h : off + k ≤ off' ∨ off' + 8 ≤ off) :
    Packed.read64 (Native.write d k off v) off' = Packed.read64 d off' :=
  UInt64.toNat_inj.mp (by rw [Raw.toNat_read64, Raw.toNat_read64, Raw.read_write_other _ _ _ _ _ _ h])

theorem read32_write_other (d : ByteArray) (k off v j : Nat) (h : off + k ≤ j * 4 ∨ j * 4 + 4 ≤ off) :
    Packed.read .u32 (Native.write d k off v) j = Packed.read .u32 d j :=
  UInt64.toNat_inj.mp (by
    rw [Raw.toNat_read, Raw.toNat_read]; exact Raw.read_write_other _ _ _ _ _ _ h)

theorem read64_write_same (d : ByteArray) (off : Nat) (x : UInt64) (h : off + 8 ≤ d.size) :
    Packed.read64 (Native.write d 8 off x.toNat) off = x :=
  read64_eq (by rw [Raw.read_write_same _ _ _ _ h, toNat_mod64])

private theorem off2 (n : Nat) : (n + 2) * 4 = n * 4 + 8 := by ring
private theorem off4 (n : Nat) : (n + 4) * 4 = n * 4 + 16 := by ring

/-- Overwriting the degree field with the degree keeps a prepared workspace. -/
theorem Prepared.write_degree {T : MonomialTable} {n a b : Nat} {op : MonomialTable.Operation}
    {P : ByteArray} (hp : Prepared T n op a b P) (x : UInt64)
    (hx : x.toNat = ∑ i : Fin n, (combineVec op (vec T n a) (vec T n b))[i]) :
    Prepared T n op a b (Native.write P 8 (n * 4) x.toNat) := by
  have hs := hp.size
  refine ⟨by rw [Native.size_write, hs], fun i hi => ?_, hp.admits, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [Raw.read_write_other _ _ _ _ _ _ (by omega), hp.coord i hi]
  · rw [read64_write_same _ _ _ (by omega), hx]
  · rw [read64_write_other _ _ _ _ _ (by rw [off2]; omega), hp.mask]
  · rw [read64_write_other _ _ _ _ _ (by rw [off4]; omega), hp.hash]
  · rw [read32_write_other _ _ _ _ _ (by omega)]; exact hp.largest i hi

/-- Overwriting the mask field with the support mask keeps a prepared workspace. -/
theorem Prepared.write_mask {T : MonomialTable} {n a b : Nat} {op : MonomialTable.Operation}
    {P : ByteArray} (hp : Prepared T n op a b P) (x : UInt64)
    (hx : x = maskOf (combineVec op (vec T n a) (vec T n b))) :
    Prepared T n op a b (Native.write P 8 (n * 4 + 8) x.toNat) := by
  have hs := hp.size
  refine ⟨by rw [Native.size_write, hs], fun i hi => ?_, hp.admits, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [Raw.read_write_other _ _ _ _ _ _ (by omega), hp.coord i hi]
  · rw [read64_write_other _ _ _ _ _ (by omega), hp.degree]
  · rw [off2, read64_write_same _ _ _ (by omega), hx]
  · rw [read64_write_other _ _ _ _ _ (by rw [off4]; omega), hp.hash]
  · rw [read32_write_other _ _ _ _ _ (by omega)]; exact hp.largest i hi

/-- Overwriting the hash field with a hash of the same reduction keeps a prepared workspace. -/
theorem Prepared.write_hash {T : MonomialTable} {n a b : Nat} {op : MonomialTable.Operation}
    {P : ByteArray} (hp : Prepared T n op a b P) (x : UInt64)
    (hx : reduceHash T.hashBits x = hashOf T.hashBits (combineVec op (vec T n a) (vec T n b))) :
    Prepared T n op a b (Native.write P 8 (n * 4 + 16) x.toNat) := by
  have hs := hp.size
  refine ⟨by rw [Native.size_write, hs], fun i hi => ?_, hp.admits, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [Raw.read_write_other _ _ _ _ _ _ (by omega), hp.coord i hi]
  · rw [read64_write_other _ _ _ _ _ (by omega), hp.degree]
  · rw [read64_write_other _ _ _ _ _ (by rw [off2]; omega), hp.mask]
  · rw [off4, read64_write_same _ _ _ (by omega), hx]
  · rw [read32_write_other _ _ _ _ _ (by omega)]; exact hp.largest i hi

theorem coord_product {n : Nat} (u v : Hex.Mono n) (i : Nat) :
    coord (combineVec .product u v) i = coord u i + coord v i := by
  by_cases hi : i < n
  · simp [coord, hi, getElem_combineVec _ _ _ _ hi, combineNat]
  · simp [coord, hi]

/-- The cached degrees of two rows add up to the degree of their product. -/
private theorem degree_product {T : MonomialTable} {n : Nat} (h : TableValid T n) (hn : n ≤ 4096) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) :
    (MonomialTable.metaWord T.metadata (3 * a) + MonomialTable.metaWord T.metadata (3 * b)).toNat =
      ∑ i : Fin n, (combineVec .product (vec T n a) (vec T n b))[i] := by
  have da := h.degree a ha
  have db := h.degree b hb
  simp only [MonomialTable.degree] at da db
  have la := sum_lt hn (vec T n a) fun i hi => vec_lt n a i hi
  have lb := sum_lt hn (vec T n b) fun i hi => vec_lt n b i hi
  rw [UInt64.toNat_add, da, db, Nat.mod_eq_of_lt (by omega), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [Fin.getElem_fin]
  rw [getElem_combineVec _ _ _ _ i.2]; rfl

/-- The cached masks of two rows combine to the support mask of their product. -/
theorem mask_product {T : MonomialTable} {n : Nat} (h : TableValid T n) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) :
    T.mask a ||| T.mask b = maskOf (combineVec .product (vec T n a) (vec T n b)) := by
  rw [h.mask a ha, h.mask b hb, maskOf_eq, maskOf_eq, maskOf_eq,
    rawMask_congr fun i _ => coord_product _ _ i, rawMask_add]

/-- Full-width cached hashes of two rows add up to the hash of their product. -/
theorem hash_product {T : MonomialTable} {n : Nat} (h : TableValid T n) (hbits : T.hashBits = 64)
    {a b : Nat} (ha : a < T.count) (hb : b < T.count) :
    reduceHash T.hashBits (T.hashAt a + T.hashAt b) =
      hashOf T.hashBits (combineVec .product (vec T n a) (vec T n b)) := by
  rw [h.hash a ha, h.hash b hb]
  simp only [hashOf, reduceHash, hbits, Nat.lt_irrefl, ite_false]
  rw [rawHash_congr fun i _ => coord_product _ _ i, rawHash_add]

theorem combined_error {T T' : MonomialTable} {n : Nat} {op : MonomialTable.Operation} {a b : Nat}
    (h : TableValid T n) (hs : Same T T') {r : InternResult} (ht : r.table = T') {e : MonomialFailure}
    (hr : r.result = .error e) : Combined T n op a b r := by
  unfold Combined; rw [hr, ht]
  exact ⟨hs.valid h, hs.extends, hs.hashBits, by rw [hs.count]; omega, hs.count⟩

theorem combined_hit {T T' : MonomialTable} {n : Nat} {op : MonomialTable.Operation} {a b : Nat}
    (h : TableValid T n) (hs : Same T T') (ha : a < T.count) (hb : b < T.count)
    (hadm : ∀ i : Fin n, Admits op (vec T n a)[i] (vec T n b)[i]) {r : InternResult}
    (ht : r.table = T') {id : Nat} (hr : r.result = .ok id) (hid : id < T.count)
    (hv : vec T n id = combineVec op (vec T n a) (vec T n b)) : Combined T n op a b r := by
  unfold Combined; rw [hr, ht]
  refine ⟨hs.valid h, hs.extends, hs.hashBits, by rw [hs.count]; omega, ha, hb, by rw [hs.count]; exact hid,
    by rw [hs.vec]; exact hv, hadm, fun id0 h0 e => ⟨h.injective _ hid _ h0 (hv.trans e.symm), hs.count⟩⟩

private theorem combined_append {T T' : MonomialTable} {n : Nat} {op : MonomialTable.Operation} {a b : Nat}
    {P : ByteArray} (h : TableValid T n) (hs : Same T T') (ha : a < T.count) (hb : b < T.count)
    (hp : Prepared T n op a b P)
    (fresh : ∀ j < T.count, vec T n j ≠ combineVec op (vec T n a) (vec T n b))
    (width : Width) (hw : T.width.bytes ≤ width.bytes)
    (hfit : ∀ i : Fin n, (combineVec op (vec T n a) (vec T n b))[i] < 256 ^ width.bytes)
    (hash : UInt64) (hh : hash = hashOf T.hashBits (combineVec op (vec T n a) (vec T n b)))
    (work maxCount maxBytes maxWork : Nat) :
    Combined T n op a b (T'.append width (Packed.read64 P (n * 4)) (Packed.read64 P ((n + 2) * 4))
      hash (fun i => Packed.read .u32 P i) work maxCount maxBytes maxWork) := by
  have h' := hs.valid h
  have hv' := hs.vec n
  rw [← hs.width] at hw
  have hspec := append_spec h' (combineVec op (vec T n a) (vec T n b)) width hw hfit
    (Packed.read64 P (n * 4)) (Packed.read64 P ((n + 2) * 4))
    hash hp.degree hp.mask (by rw [hs.hashBits, hh]) (fun i => Packed.read .u32 P i)
    (fun i => by rw [Raw.toNat_read]; exact hp.coord i i.2)
    (fun j hj => by rw [hv']; exact fresh j (hs.count ▸ hj)) work maxCount maxBytes maxWork
  dsimp only at hspec
  rcases hspec with ⟨ht, e, he⟩ | ⟨hr, hc, hv, hx, hvec, hbits⟩
  · exact combined_error h hs ht he
  · unfold Combined; rw [hr]
    refine ⟨hv, hs.extends.trans hx, hbits.trans hs.hashBits, by rw [hc, hs.count], ha, hb,
      by omega, hvec, hp.admits, fun id0 h0 e => absurd e (fresh id0 h0)⟩

/-- The exponent width selected by the packed route covers every coordinate. -/
theorem width_fit {n : Nat} {v : Hex.Mono n} (w : Width) (L : UInt64) (hL : ∀ i (hi : i < n), v[i] ≤ L.toNat)
    (hL32 : L.toNat < 2 ^ 32) :
    let W := if L > 65535 then Width.u32 else if (decide (L > 255) && w == Width.u8) = true then Width.u16 else w
    w.bytes ≤ W.bytes ∧ ∀ i : Fin n, v[i] < 256 ^ W.bytes := by
  intro W
  have e1 : (65535 : UInt64).toNat = 65535 := rfl
  have e2 : (255 : UInt64).toNat = 255 := rfl
  simp only [W]
  split
  · exact ⟨le_u32 w, fun i => by have := hL i i.2; simp only [Width.bytes, Fin.getElem_fin] at *; omega⟩
  · rename_i h1
    rw [GT.gt, UInt64.lt_iff_toNat_lt, e1] at h1
    split
    · rename_i h2
      exact ⟨le_u16 h2, fun i => by have := hL i i.2; simp only [Width.bytes, Fin.getElem_fin] at *; omega⟩
    · rename_i h2
      refine ⟨Nat.le_refl _, fun i => ?_⟩
      have := hL i i.2
      rw [Fin.getElem_fin]
      cases w
      · have : ¬ L > 255 := fun hx => h2 (by rw [decide_eq_true hx]; rfl)
        rw [GT.gt, UInt64.lt_iff_toNat_lt, e2] at this
        simp only [Width.bytes]; omega
      · simp only [Width.bytes]; omega
      · simp only [Width.bytes]; omega

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem packed_triple {T : MonomialTable} {n : Nat} (h : TableValid T n)
    (op : MonomialTable.Operation) (a b : Nat) (ha : a < T.count) (hb : b < T.count) (hn0 : 0 < n)
    (hn4 : n ≤ 4096) (maxCount maxBytes maxWork work : Nat) :
    Std.Do.Triple (m := Id) (MonomialTable.combinePacked T op a b maxCount maxBytes maxWork work) ⌜True⌝
      (PostCond.noThrow fun r => ⌜Combined T n op a b r⌝) := by
  have hA := h.arity
  subst hA
  unfold MonomialTable.combinePacked
  dsimp only [Id.run]
  generalize hws : (if (T.workspace.size == T.arity * 4 + 28) = true then T.workspace
    else MonomialTable.zeros (T.arity * 4 + 28)) = ws
  generalize hcode : (match op with
    | MonomialTable.Operation.lcm => (0 : UInt8)
    | MonomialTable.Operation.product => 1
    | MonomialTable.Operation.quotient => 2) = code
  split
  rotate_left
  · mvcgen
    exact combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl
  rename_i prepared hprep
  have hp0 := prepared_fill h op ha hb hn4 (by cases op <;> rfl) hprep
  generalize hP : (if (op == MonomialTable.Operation.product) = true then (_ : Id ByteArray)
    else prepared : Id ByteArray) = P
  have hp : Prepared T T.arity op a b P := by
    rw [← hP]
    cases op
    · exact hp0
    · simp only [show (MonomialTable.Operation.product == .product) = true from rfl, ↓reduceIte]
      split
      · rename_i hbits
        exact ((hp0.write_degree _ (degree_product h hn4 ha hb)).write_mask _ (mask_product h ha hb)).write_hash
          _ (hash_product h (by simpa using hbits) ha hb)
      · exact (hp0.write_degree _ (degree_product h hn4 ha hb)).write_mask _ (mask_product h ha hb)
    · exact hp0
  clear hP hp0 hprep
  have hcount := h.count
  have hw4 : T.width.bytes.toUInt8.toNat = T.width.bytes := by cases T.width <;> rfl
  have hn64 : T.arity.toUInt64.toNat = T.arity := toNat_toUInt64 (by omega)
  have hc64 : T.count.toUInt64.toNat = T.count := toNat_toUInt64 (by omega)
  have hsame : Same T { T with workspace := P, work := work } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hL32 : (Packed.read .u32 P (T.arity + 6)).toNat < 2 ^ 32 := by
    rw [Raw.toNat_read]; exact Raw.read_lt _ _ _
  have hfit := width_fit (v := combineVec op (vec T T.arity a) (vec T T.arity b)) T.width _ hp.largest hL32
  dsimp only at hfit
  generalize hsearch : Native.Monomial.search = search
  have hS : ∀ (K : UInt64), K = hashOf T.hashBits (combineVec op (vec T T.arity a) (vec T T.arity b)) →
      ∀ (cursor : Nat) (q : UInt64) (al : Nat),
      Probe T T.arity (combineVec op (vec T T.arity a) (vec T T.arity b)) cursor →
      let r := search T.width.bytes.toUInt8 T.arity.toUInt64 T.count.toUInt64 K cursor.toUInt64 q
        T.exponents T.index P al
      (r.status = 1 → r.id < T.count ∧
          vec T T.arity r.id = combineVec op (vec T T.arity a) (vec T T.arity b)) ∧
        (r.status ≠ 1 → r.status ≠ 2 → r.status ≠ 3 → r.status ≠ 4 →
          Probe T T.arity (combineVec op (vec T T.arity a) (vec T T.arity b)) r.link) ∧
        (r.status = 2 → ∀ j < T.count,
          vec T T.arity j ≠ combineVec op (vec T T.arity a) (vec T T.arity b)) := by
    intro K hK cursor q al hc
    rw [← hsearch]
    exact search_spec h _ _ _ _ K cursor.toUInt64 q P al hw4 hn64 hc64 hK hp.coord
      (by rwa [toNat_toUInt64 (hc.lt64 h)])
  split
  · mvcgen
    exact combined_error h hsame rfl rfl
  split
  · rename_i hwork hbits
    generalize hK : (Packed.read64 P ((T.arity + 4) * 4) &&& 1 <<< T.hashBits.toUInt64 - 1) = K
    have hKv : K = hashOf T.hashBits (combineVec op (vec T T.arity a) (vec T T.arity b)) := by
      rw [← hK, ← hp.hash]; simp [reduceHash, hbits]
    clear hK
    mvcgen invariants
    · Invariant.withEarlyReturnNewDo
        (onReturn := fun r _ => ⌜Combined T T.arity op a b r⌝)
        (onContinue := fun _ st =>
          ⌜Probe T T.arity (combineVec op (vec T T.arity a) (vec T T.arity b)) st.2.1 ∧
            (st.2.2.2 = true → ∀ j < T.count,
              vec T T.arity j ≠ combineVec op (vec T T.arity a) (vec T T.arity b))⌝)
    case vc1 =>
      rename_i pref cur suff hl st hst hinv
      rcases hinv with ⟨_, hc, -⟩ | ⟨_, _, hnil, _⟩
      · have := (hS K hKv _ _ _ hc).1 (by simpa using hst)
        exact Or.inr ⟨_, rfl, trivial, combined_hit h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ha hb hp.admits rfl rfl
          this.1 this.2⟩
      · simp at hnil
    case vc2 =>
      rename_i pref cur suff hl st h1 h2 hinv
      rcases hinv with ⟨_, hc, -⟩ | ⟨_, _, hnil, _⟩
      · exact Or.inl ⟨trivial, hc, (hS K hKv _ _ _ hc).2.2 (by simpa using h2)⟩
      · simp at hnil
    case vc3 | vc4 =>
      exact Or.inr ⟨_, rfl, trivial, combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl⟩
    case vc5 | vc6 =>
      rename_i pref cur suff hl st h1 h2 h3 h4 hz hinv
      rcases hinv with ⟨_, hc, hf⟩ | ⟨_, _, hnil, _⟩
      · exact Or.inl ⟨trivial, (hS K hKv _ _ _ hc).2.1 (by simpa using h1) (by simpa using h2)
          (by simpa using h3) (by simpa using h4), hf⟩
      · simp at hnil
    case vc7 =>
      exact Or.inl ⟨trivial, hKv ▸ Probe.start h _ (by omega), fun e => by simp at e⟩
    case vc8 =>
      rename_i r a' hr hinv
      rcases hinv with ⟨hn', _⟩ | ⟨a'', ha', _, hc⟩
      · simp [hn'] at hr
      · rw [hr] at ha'; cases ha'; exact hc
    case vc9 =>
      exact combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl
    case vc10 =>
      rename_i r hr hz hinv
      rcases hinv with ⟨_, -, hf⟩ | ⟨a', ha', _⟩
      · exact combined_append h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ha hb hp
          (hf (by simpa using hz)) _ hfit.1 hfit.2 K hKv _ _ _ _
      · simp [hr] at ha'

  · rename_i hwork hbits
    generalize hK : Packed.read64 P ((T.arity + 4) * 4) = K
    have hKv : K = hashOf T.hashBits (combineVec op (vec T T.arity a) (vec T T.arity b)) := by
      rw [← hK, ← hp.hash]; simp [reduceHash, hbits]
    clear hK
    mvcgen invariants
    · Invariant.withEarlyReturnNewDo
        (onReturn := fun r _ => ⌜Combined T T.arity op a b r⌝)
        (onContinue := fun _ st =>
          ⌜Probe T T.arity (combineVec op (vec T T.arity a) (vec T T.arity b)) st.2.1 ∧
            (st.2.2.2 = true → ∀ j < T.count,
              vec T T.arity j ≠ combineVec op (vec T T.arity a) (vec T T.arity b))⌝)
    case vc1 =>
      rename_i pref cur suff hl st hst hinv
      rcases hinv with ⟨_, hc, -⟩ | ⟨_, _, hnil, _⟩
      · have := (hS K hKv _ _ _ hc).1 (by simpa using hst)
        exact Or.inr ⟨_, rfl, trivial, combined_hit h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ha hb hp.admits rfl rfl
          this.1 this.2⟩
      · simp at hnil
    case vc2 =>
      rename_i pref cur suff hl st h1 h2 hinv
      rcases hinv with ⟨_, hc, -⟩ | ⟨_, _, hnil, _⟩
      · exact Or.inl ⟨trivial, hc, (hS K hKv _ _ _ hc).2.2 (by simpa using h2)⟩
      · simp at hnil
    case vc3 | vc4 =>
      exact Or.inr ⟨_, rfl, trivial, combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl⟩
    case vc5 | vc6 =>
      rename_i pref cur suff hl st h1 h2 h3 h4 hz hinv
      rcases hinv with ⟨_, hc, hf⟩ | ⟨_, _, hnil, _⟩
      · exact Or.inl ⟨trivial, (hS K hKv _ _ _ hc).2.1 (by simpa using h1) (by simpa using h2)
          (by simpa using h3) (by simpa using h4), hf⟩
      · simp at hnil
    case vc7 =>
      exact Or.inl ⟨trivial, hKv ▸ Probe.start h _ (by omega), fun e => by simp at e⟩
    case vc8 =>
      rename_i r a' hr hinv
      rcases hinv with ⟨hn', _⟩ | ⟨a'', ha', _, hc⟩
      · simp [hn'] at hr
      · rw [hr] at ha'; cases ha'; exact hc
    case vc9 =>
      exact combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl
    case vc10 =>
      rename_i r hr hz hinv
      rcases hinv with ⟨_, -, hf⟩ | ⟨a', ha', _⟩
      · exact combined_append h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ha hb hp
          (hf (by simpa using hz)) _ hfit.1 hfit.2 K hKv _ _ _ _
      · simp [hr] at ha'


private theorem portable_coord {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (op : MonomialTable.Operation)
    (h1 : ¬(op == .product && decide (x + y > 4294967295)) = true)
    (h2 : ¬(op == .quotient && decide (y > x)) = true) :
    Admits op x.toNat y.toNat ∧
      (match op with | .lcm => max x y | .product => x + y | .quotient => x - y).toNat =
        combineNat op x.toNat y.toNat := by
  have e4 : (4294967295 : UInt64).toNat = 4294967295 := rfl
  cases op
  · refine ⟨⟨by simp, by simp⟩, ?_⟩
    simp only [combineNat]
    rw [show max x y = if x ≤ y then y else x from rfl]
    by_cases hxy : x ≤ y
    · rw [ite_eq_left hxy, Nat.max_eq_right (UInt64.le_iff_toNat_le.mp hxy)]
    · rw [ite_eq_right hxy, Nat.max_eq_left (by rw [UInt64.le_iff_toNat_le] at hxy; omega)]
  · have : x.toNat + y.toNat ≤ 4294967295 := by
      have h1' : ¬ (x + y > 4294967295) := fun hc => h1 (by simp [hc]; rfl)
      rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, e4, Nat.mod_eq_of_lt (by omega)] at h1'
      omega
    refine ⟨⟨fun _ => this, by simp⟩, ?_⟩
    simp only [combineNat]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  · have : y.toNat ≤ x.toNat := by
      have h2' : ¬ (y > x) := fun hc => h2 (by simp [hc]; rfl)
      rw [GT.gt, UInt64.lt_iff_toNat_lt] at h2'
      omega
    refine ⟨⟨by simp, fun _ => this⟩, ?_⟩
    simp only [combineNat]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr this)]

private theorem push_step {vs : Array UInt64} {k : Nat} {z : UInt64} {f : Nat → Nat} {P : Nat → Prop}
    (hs : vs.size = k) (hv : ∀ i < k, (vs[i]!).toNat = f i ∧ P i) (hz : z.toNat = f k) (hp : P k) :
    (vs.push z).size = k + 1 ∧ ∀ i < k + 1, ((vs.push z)[i]!).toNat = f i ∧ P i := by
  refine ⟨by simp [hs], fun i hi => ?_⟩
  rw [getElem!_pos (vs.push z) i (by simp; omega), Array.getElem_push]
  split
  · rw [← getElem!_pos vs i (by omega)]; exact hv i (by omega)
  · have : i = k := by omega
    subst this; exact ⟨hz, hp⟩

theorem combined_intern {T : MonomialTable} {n : Nat} (h : TableValid T n) {op : MonomialTable.Operation}
    {a b : Nat} (ha : a < T.count) (hb : b < T.count) {values : Array UInt64}
    (hv : ofValues n values = combineVec op (vec T n a) (vec T n b))
    (hadm : ∀ i : Fin n, Admits op (vec T n a)[i] (vec T n b)[i]) (w maxCount maxBytes maxWork : Nat) :
    Combined T n op a b ({ T with work := w }.internOwned values maxCount maxBytes maxWork) := by
  have hI := intern_spec (TableValid.with_work h w) values maxCount maxBytes maxWork
  have hsame : Same T { T with work := w } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize { T with work := w }.internOwned values maxCount maxBytes maxWork = r at hI ⊢
  unfold Interned at hI
  split at hI
  · rename_i id hr
    obtain ⟨-, hid, hvec, hc, hval, hx, hbits, hcons⟩ := hI
    unfold Combined; rw [hr]
    refine ⟨hval, hsame.extends.trans hx, hbits, hc, ha, hb, hid, hvec.trans hv, hadm,
      fun id0 h0 e => hcons id0 h0 (by rw [hsame.vec]; exact e.trans hv.symm)⟩
  · rename_i e hr
    exact combined_error h hsame hI hr

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem portable_triple {T : MonomialTable} {n : Nat} (h : TableValid T n)
    (op : MonomialTable.Operation) (a b : Nat) (ha : a < T.count) (hb : b < T.count)
    (maxCount maxBytes maxWork work : Nat) :
    Std.Do.Triple (m := Id) (MonomialTable.combinePortable T op a b maxCount maxBytes maxWork work) ⌜True⌝
      (PostCond.noThrow fun r => ⌜Combined T n op a b r⌝) := by
  have hA := h.arity
  subst hA
  unfold MonomialTable.combinePortable
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r.table = T ∧ ∃ e, r.result = .error e⌝)
      (onContinue := fun cursor values => ⌜values.size = cursor.prefix.length ∧
        ∀ i < cursor.prefix.length, (values[i]!).toNat =
          combineNat op (coord (vec T T.arity a) i) (coord (vec T T.arity b) i) ∧
          Admits op (coord (vec T T.arity a) i) (coord (vec T T.arity b) i)⌝)
  case vc1 | vc2 => exact Or.inr ⟨_, rfl, trivial, rfl, _, rfl⟩
  case vc3 =>
    rename_i pref cur suff hl st h1 h2 hinv
    obtain ⟨hc, hlt⟩ := cursor_cur hl
    subst hc
    rcases hinv with ⟨_, hs, hv⟩ | ⟨_, _, hnil, _⟩
    · have hx := exponent_lt T a pref.length
      have hy := exponent_lt T b pref.length
      have h32 : 256 ^ T.width.bytes ≤ 2 ^ 32 := by cases T.width <;> decide
      obtain ⟨hadm, hz⟩ := portable_coord (by omega) (by omega) op h1 h2
      rw [← coord_vec T T.arity a _ hlt, ← coord_vec T T.arity b _ hlt] at hadm hz
      rw [List.length_append, List.length_singleton]
      refine Or.inl ⟨trivial, ?_⟩
      cases op <;> exact push_step hs hv hz hadm
    · simp at hnil
  case vc4 => exact Or.inl ⟨trivial, by simp, fun i hi => by simp at hi⟩
  case vc5 =>
    rename_i r a' hr hinv
    rcases hinv with ⟨hn', _⟩ | ⟨a'', ha', _, ht, e, he⟩
    · simp [hn'] at hr
    · rw [hr] at ha'; cases ha'; exact combined_error h (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ht he
  case vc6 =>
    rename_i r hr hinv
    rcases hinv with ⟨_, hs, hv⟩ | ⟨a', ha', _⟩
    · rw [cursor_full] at hs hv
      have hadm : ∀ i : Fin T.arity, Admits op (vec T T.arity a)[i] (vec T T.arity b)[i] := fun i => by
        have := (hv i i.2).2
        simp only [coord, i.2, dite_true] at this
        exact this
      refine combined_intern h ha hb ?_ hadm _ _ _ _
      apply Vector.ext; intro i hi
      rw [getElem_ofValues _ _ _ hi, (hv i hi).1, getElem_combineVec _ _ _ _ hi]
      simp only [coord, hi, dite_true]
    · simp [hr] at ha' 

/-- `MonomialTable.combineOwned`, on either backend, meets the combination
contract on a valid table. -/
theorem combine_spec {T : MonomialTable} {n : Nat} (h : TableValid T n) (op : MonomialTable.Operation)
    (a b maxCount maxBytes maxWork : Nat) (native : Bool) :
    Combined T n op a b (T.combineOwned op a b maxCount maxBytes maxWork native) := by
  rw [MonomialTable.combineOwned_spec]
  unfold MonomialTable.combineReference
  have hrefl : Same T T := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact combined_error h hrefl rfl rfl
  rename_i hab
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hab
  split
  · exact combined_error h hrefl rfl rfl
  dsimp only
  split
  · exact combined_error h hrefl rfl rfl
  split
  · exact combined_error h hrefl rfl rfl
  split
  · exact combined_error h hrefl rfl rfl
  split
  · rename_i hnat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
    have hn := h.arity
    exact packed_triple h op a b hab.1 hab.2 (by omega) (by omega) _ _ _ _ True.intro
  · exact portable_triple h op a b hab.1 hab.2 _ _ _ _ True.intro

/-- A successful combination returns the identifier of the coordinatewise
LCM, product or quotient in a valid extension of the table. -/
theorem combine_ok {T T' : MonomialTable} {n : Nat} (h : TableValid T n) {op : MonomialTable.Operation}
    {a b maxCount maxBytes maxWork id : Nat} {native : Bool}
    (hr : T.combineOwned op a b maxCount maxBytes maxWork native = ⟨.ok id, T'⟩) :
    TableValid T' n ∧ Extends T T' ∧ T'.hashBits = T.hashBits ∧ T'.count ≤ T.count + 1 ∧
      a < T.count ∧ b < T.count ∧ id < T'.count ∧
      vec T' n id = combineVec op (vec T n a) (vec T n b) ∧
      (∀ i : Fin n, Admits op (vec T n a)[i] (vec T n b)[i]) ∧
      ∀ id0 < T.count, vec T n id0 = combineVec op (vec T n a) (vec T n b) →
        id = id0 ∧ T'.count = T.count := by
  have := combine_spec h op a b maxCount maxBytes maxWork native
  rw [hr] at this
  exact this

/-- A failed combination returns a valid extension with no new identifier. -/
theorem combine_error {T T' : MonomialTable} {n : Nat} (h : TableValid T n) {op : MonomialTable.Operation}
    {a b maxCount maxBytes maxWork : Nat} {native : Bool} {e : MonomialFailure}
    (hr : T.combineOwned op a b maxCount maxBytes maxWork native = ⟨.error e, T'⟩) :
    TableValid T' n ∧ Extends T T' ∧ T'.hashBits = T.hashBits ∧ T'.count = T.count := by
  have := combine_spec h op a b maxCount maxBytes maxWork native
  rw [hr] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩

/-- A successful quotient certifies that the divisor divides the dividend. -/
theorem quotient_ok {T T' : MonomialTable} {n : Nat} (h : TableValid T n)
    {a b maxCount maxBytes maxWork id : Nat} {native : Bool}
    (hr : T.combineOwned .quotient a b maxCount maxBytes maxWork native = ⟨.ok id, T'⟩) :
    (∀ i : Fin n, (vec T n b)[i] ≤ (vec T n a)[i]) ∧
      ∀ i : Fin n, (vec T' n id)[i] + (vec T n b)[i] = (vec T n a)[i] := by
  obtain ⟨-, -, -, -, -, -, -, hv, hadm, -⟩ := combine_ok h hr
  refine ⟨fun i => (hadm i).2 rfl, fun i => ?_⟩
  rw [hv, Fin.getElem_fin, getElem_combineVec _ _ _ _ i.2, combineNat]
  have := (hadm i).2 rfl
  simp only [Fin.getElem_fin] at this ⊢
  omega

/-- info: 'HexGroebnerTheory.Refines.Table.combine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_spec

theorem cursor_from {start stop : Nat} {pref suff : List Nat} {cur : Nat}
    (h : [start:stop].toList = pref ++ cur :: suff) :
    cur = start + pref.length ∧ start + pref.length < stop := by
  simp only [Std.Legacy.Range.toList, Nat.add_sub_cancel, Nat.div_one] at h
  have hl := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hl
  have hg : (List.range' start (stop - start))[pref.length]'(by simp; omega) =
      (pref ++ cur :: suff)[pref.length]'(by simp) := by
    simp only [h]
  simp at hg
  exact ⟨hg.symm, by omega⟩

theorem cursor_from_full (start stop : Nat) : ([start:stop].toList).length = stop - start := by
  simp [Std.Legacy.Range.toList]

theorem Extends.vec {T T' : MonomialTable} {n : Nat} (h : T.arity = n) (hx : Extends T T') {id : Nat}
    (hid : id < T.count) : Refines.vec T' n id = Refines.vec T n id := by
  apply Vector.ext; intro i hi
  rw [getElem_vec _ _ _ _ hi, getElem_vec _ _ _ _ hi, hx.exponent id hid i (by rw [h]; exact hi)]

theorem ProductAt.of_extends {T T' : MonomialTable} {n : Nat} {support output : ByteArray} {monomial start k : Nat}
    (hp : ProductAt T n support output monomial start k) (h : TableValid T n) (hx : Extends T T') :
    ProductAt T' n support output monomial start k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  refine ⟨Nat.lt_of_lt_of_le h1 hx.count, Nat.lt_of_lt_of_le h2 hx.count,
    Nat.lt_of_lt_of_le h3 hx.count, ?_, ?_⟩
  · rw [Extends.vec h.arity hx h3, Extends.vec h.arity hx h1, Extends.vec h.arity hx h2, h4]
  · rw [Extends.vec h.arity hx h1, Extends.vec h.arity hx h2]; exact h5

theorem slot_push_old (output : ByteArray) (v : UInt64) {j : Nat} (hj : j * 4 + 4 ≤ output.size) :
    slot (Packed.push .u32 output v) j = slot output j := by
  simp only [slot, Raw.toNat_read, Width.bytes]
  exact Raw.read_push_old _ _ _ hj

theorem slot_push_new (output : ByteArray) {k id : Nat} (hs : output.size = 4 * k) (hid : id < 2 ^ 32) :
    slot (Packed.push .u32 output id.toUInt64) k = id := by
  simp only [slot, Raw.toNat_read, Width.bytes]
  have := Raw.read_push_new .u32 output id.toUInt64
  simp only [Width.bytes] at this
  rw [show k * 4 = output.size by omega, this, toNat_toUInt64 (by omega),
    Nat.mod_eq_of_lt (by norm_num; omega)]

/-- One product of a support slice extends the slice contract. -/
theorem products_step {T T₁ : MonomialTable} {n : Nat} {support output : ByteArray}
    {monomial start k : Nat} (h₁ : TableValid T₁ n) (hx : Extends T T₁) (hbits : T₁.hashBits = T.hashBits)
    (hs : output.size = 4 * k) (hk : ∀ j < k, ProductAt T₁ n support output monomial start j)
    {maxCount maxBytes maxWork id : Nat} {native : Bool}
    (hr : (T₁.combineOwned .product (slot support (start + k)) monomial maxCount maxBytes maxWork
      native).result = .ok id) :
    let T₂ := (T₁.combineOwned .product (slot support (start + k)) monomial maxCount maxBytes maxWork
      native).table
    TableValid T₂ n ∧ Extends T T₂ ∧ T₂.hashBits = T.hashBits ∧
      (Packed.push .u32 output id.toUInt64).size = 4 * (k + 1) ∧
      ∀ j < k + 1, ProductAt T₂ n support (Packed.push .u32 output id.toUInt64) monomial start j := by
  intro T₂
  obtain ⟨v₂, x₂, b₂, -, ha, hb, hid, hvec, hadm, -⟩ := combine_ok h₁ (T' := T₂) (by
    rw [← hr])
  have hc₂ := v₂.count
  refine ⟨v₂, hx.trans x₂, b₂.trans hbits, by rw [Raw.size_push, hs]; rfl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j k with e | e
  · have := ProductAt.of_extends (hk j e) h₁ x₂
    obtain ⟨p1, p2, p3, p4, p5⟩ := this
    have hj4 : j * 4 + 4 ≤ output.size := by omega
    exact ⟨p1, p2, by rw [slot_push_old _ _ hj4]; exact p3, by rw [slot_push_old _ _ hj4]; exact p4, p5⟩
  · have : j = k := by omega
    subst this
    rw [← Extends.vec h₁.arity x₂ ha, ← Extends.vec h₁.arity x₂ hb] at hvec hadm
    refine ⟨Nat.lt_of_lt_of_le ha x₂.count, Nat.lt_of_lt_of_le hb x₂.count, ?_, ?_, fun i => (hadm i).1 rfl⟩
    · rw [slot_push_new _ hs (by omega)]; exact hid
    · rw [slot_push_new _ hs (by omega)]; exact hvec

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem products_triple {T : MonomialTable} {n : Nat} (h : TableValid T n) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) :
    Std.Do.Triple (m := Id)
      (MonomialTable.productsReference T support monomial start count maxCount maxBytes maxWork native)
      ⌜True⌝ (PostCond.noThrow fun r => ⌜Multiplied T n support monomial start count r⌝) := by
  unfold MonomialTable.productsReference
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜TableValid r.table n ∧ Extends T r.table ∧ r.table.hashBits = T.hashBits ∧
        ∃ e, r.result = .error e⌝)
      (onContinue := fun cursor st => ⌜TableValid st.1 n ∧ Extends T st.1 ∧ st.1.hashBits = T.hashBits ∧
        st.2.size = 4 * cursor.prefix.length ∧
        ∀ k < cursor.prefix.length, ProductAt st.1 n support st.2 monomial start k⌝)
  case vc1 =>
    rename_i pref cur suff hl st e hr hinv
    rcases hinv with ⟨_, v₁, x₁, b₁, -, -⟩ | ⟨_, _, hnil, _⟩
    · obtain ⟨v₂, x₂, b₂, -⟩ := combine_error v₁ (T' := (st.2.1.combineOwned .product _ monomial maxCount
        maxBytes maxWork native).table) (by rw [← hr])
      exact Or.inr ⟨_, rfl, trivial, v₂, x₁.trans x₂, b₂.trans b₁, _, rfl⟩
    · simp at hnil
  case vc2 =>
    rename_i pref cur suff hl st id hr hinv
    obtain ⟨hc, -⟩ := cursor_from hl
    subst hc
    rcases hinv with ⟨_, v₁, x₁, b₁, hs, hk⟩ | ⟨_, _, hnil, _⟩
    · rw [List.length_append, List.length_singleton]
      exact Or.inl ⟨trivial, products_step v₁ x₁ b₁ hs hk hr⟩
    · simp at hnil
  case vc3 =>
    exact Or.inl ⟨trivial, h, Extends.refl _, trivial, rfl, fun k hk => by simp at hk⟩
  case vc4 =>
    rename_i r a' hr hinv
    rcases hinv with ⟨hn', _⟩ | ⟨a'', ha', _, v, x, bb, e, he⟩
    · simp [hn'] at hr
    · rw [hr] at ha'; cases ha'
      unfold Multiplied; rw [he]; exact ⟨v, x, bb, trivial⟩
  case vc5 =>
    rename_i r hr hinv
    rcases hinv with ⟨_, v, x, bb, hs, hk⟩ | ⟨a', ha', _⟩
    · rw [cursor_from_full] at hs hk
      exact ⟨v, x, bb, hs, hk⟩
    · simp [hr] at ha'

/-- `MonomialTable.productsWith`, on either backend, meets the slice contract
on a valid table: every outcome is a valid extension, and a success lists, for
each support identifier, the identifier of its product with `monomial`. -/
theorem products_spec {T : MonomialTable} {n : Nat} (h : TableValid T n) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) :
    Multiplied T n support monomial start count
      (T.productsWith support monomial start count maxCount maxBytes maxWork native) := by
  rw [MonomialTable.productsWith_spec]
  exact products_triple h support monomial start count maxCount maxBytes maxWork native True.intro

/-- A slice product whose support identifiers and multiplier belong to the
input table, read against that input table. -/
theorem ProductAt.input {T T' : MonomialTable} {n : Nat} (h : TableValid T n) (hx : Extends T T')
    {support output : ByteArray} {monomial start k : Nat}
    (hp : ProductAt T' n support output monomial start k) (hs : slot support (start + k) < T.count)
    (hm : monomial < T.count) :
    slot output k < T'.count ∧
      vec T' n (slot output k) =
        combineVec .product (vec T n (slot support (start + k))) (vec T n monomial) ∧
      ∀ i : Fin n, (vec T n (slot support (start + k)))[i] + (vec T n monomial)[i] ≤ 4294967295 := by
  obtain ⟨-, -, h3, h4, h5⟩ := hp
  rw [Extends.vec h.arity hx hs, Extends.vec h.arity hx hm] at h4 h5
  exact ⟨h3, h4, h5⟩

/-- info: 'HexGroebnerTheory.Refines.Table.products_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms products_spec

end Table
end HexGroebnerTheory.Refines
