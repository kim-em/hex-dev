/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Refines.MatrixBytes
public import HexGroebnerTheory.Refines.Compare
public import HexGroebnerTheory.Refines.Packed
public import HexGroebnerTheory.Refines.Normalize
import all HexGroebner.Native
import all HexGroebner.NativeGather
public import HexGroebner.NativeSignature
import all HexGroebner.NativeSignature
public import HexGroebner.Signature.Pairs
import all HexGroebner.Signature.Pairs

@[expose] public section

/-! Syzygy-signature sets of signature F4 (`Native.Signature.Syzygies`).

A set of one index stores packed `u32` exponent vectors; a query is a `u64`
exponent vector. Only soundness of a positive syzygy test is needed: `find`
reporting a member means some member divides the query (`find_sound`).
Insertion only grows the monomial module the set generates: every old member
is divisible by a member of the new set, the query is, and every new member is
an old member or the query (`insert_spec`). -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Native Hex.Groebner.Native.Signature

/-- Coordinatewise order of exponent functions on the first `arity` coordinates. -/
def Divides (arity : Nat) (x y : Nat → Nat) : Prop := ∀ v < arity, x v ≤ y v

theorem Divides.trans {arity : Nat} {x y z : Nat → Nat} (h : Divides arity x y)
    (h' : Divides arity y z) : Divides arity x z := fun v hv => (h v hv).trans (h' v hv)

theorem Divides.refl (arity : Nat) (x : Nat → Nat) : Divides arity x x := fun _ _ => le_rfl

theorem Divides.congr {arity : Nat} {x x' y y' : Nat → Nat} (h : Divides arity x y)
    (hx : ∀ v < arity, x' v = x v) (hy : ∀ v < arity, y' v = y v) : Divides arity x' y' :=
  fun v hv => by rw [hx v hv, hy v hv]; exact h v hv

/-- Coordinates of the `u64` query at offset `qo`. -/
def queryVec (q : ByteArray) (qo : Nat) : Nat → Nat := fun v => read q 8 (qo + 8 * v)

end HexGroebnerTheory.Refines.Signature

namespace Hex.Groebner.Native.Signature.Syzygies
open HexGroebnerTheory.Refines.Signature

/-- Coordinates of member `i`. -/
def member (arity : Nat) (set : Syzygies) (i : Nat) : Nat → Nat :=
  fun v => read set.exps 4 (4 * arity * i + 4 * v)

/-- Some member divides `x`. -/
def Covers (arity : Nat) (set : Syzygies) (x : Nat → Nat) : Prop :=
  ∃ i < set.size, Divides arity (set.member arity i) x

/-- A set covering every member of `set` covers everything `set` covers. -/
theorem Covers.mono {arity : Nat} {set set' : Syzygies}
    (h : ∀ i < set.size, set'.Covers arity (set.member arity i)) {x : Nat → Nat}
    (hx : set.Covers arity x) : set'.Covers arity x := by
  obtain ⟨i, hi, hd⟩ := hx
  obtain ⟨j, hj, hd'⟩ := h i hi
  exact ⟨j, hj, hd'.trans hd⟩

theorem Covers.of_dvd {arity : Nat} {set : Syzygies} {x y : Nat → Nat}
    (h : set.Covers arity x) (hd : Divides arity x y) : set.Covers arity y := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, h.trans hd⟩

theorem Covers.congr {arity : Nat} {set : Syzygies} {x y : Nat → Nat}
    (h : set.Covers arity x) (hd : ∀ v < arity, y v = x v) : set.Covers arity y :=
  h.of_dvd fun v hv => (hd v hv).ge

end Hex.Groebner.Native.Signature.Syzygies

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Native Hex.Groebner.Native.Signature

/-! # Loops -/

/-- Invariant rule for a pure `for` loop over a list: `I` holds of the live
state after each processed prefix, `J` of a state returned early. -/
theorem forIn_id {α β : Type} {xs : List α} {f : α → β → Id (ForInStep β)}
    (I : List α → β → Prop) (J : β → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b, I pref b → ∀ r, (f x b).run = r →
      match r with
      | .yield b' => I (pref ++ [x]) b'
      | .done b' => J b')
    {init : β} (h0 : I [] init) : I xs (forIn xs init f).run ∨ J (forIn xs init f).run := by
  suffices ∀ pref suff, xs = pref ++ suff → ∀ init, I pref init →
      I xs (forIn suff init f).run ∨ J (forIn suff init f).run from
    this [] xs rfl init h0
  intro pref suff
  induction suff generalizing pref with
  | nil => intro h init hI; left; simpa [h] using hI
  | cons x suff ih =>
    intro h init hI
    have hs := step pref x suff h init hI _ rfl
    simp only [List.forIn_cons]
    revert hs
    cases f x init with
    | done b' => intro hs; exact .inr hs
    | yield b' => intro hs; exact ih (pref ++ [x]) (by simp [h]) b' hs

theorem range_split {n : Nat} {pref suff : List Nat} {x : Nat}
    (h : List.range' 0 n = pref ++ x :: suff) : x = pref.length ∧ pref.length < n := by
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hx := congrArg (fun l => l[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hx
  rw [List.getElem?_range' (by omega)] at hx
  simp only [Option.some.injEq] at hx
  omega

/-- A pure loop followed by a continuation: the invariants at the end of the
loop must imply the property of the continuation's result. -/
theorem forIn_bind {α β γ : Type} {xs : List α} {init : β} {f : α → β → Id (ForInStep β)}
    {g : β → Id γ} (P : γ → Prop) (I : List α → β → Prop) (J : β → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b, I pref b → ∀ r, (f x b).run = r →
      match r with
      | .yield b' => I (pref ++ [x]) b'
      | .done b' => J b')
    (h0 : I [] init) (fin : ∀ b, I xs b ∨ J b → P (g b)) :
    P (forIn xs init f >>= g) :=
  fin _ (forIn_id I J step h0)

/-- A pure loop's result: the invariants at the end of the loop must imply `Q`. -/
theorem forIn_run {α β : Type} {xs : List α} {init : β} {f : α → β → Id (ForInStep β)}
    (Q : β → Prop) (I : List α → β → Prop) (J : β → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b, I pref b → ∀ r, (f x b).run = r →
      match r with
      | .yield b' => I (pref ++ [x]) b'
      | .done b' => J b')
    (h0 : I [] init) (fin : ∀ b, I xs b ∨ J b → Q b) : Q (forIn xs init f).run :=
  fin _ (forIn_id I J step h0)

/-- `dividesAt` is coordinatewise order of the two vectors. -/
theorem dividesAt_iff (arity : Nat) (a : ByteArray) (aw ao : Nat) (b : ByteArray) (bw bo : Nat) :
    dividesAt arity a aw ao b bw bo = true ↔
      ∀ i < arity, read a aw (ao + aw * i) ≤ read b bw (bo + bw * i) := by
  unfold dividesAt
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, gt_iff_lt]
  rw [Scan.forIn_find]
  cases h : (List.range' 0 arity).find? (fun k => decide (read b bw (bo + bw * k) <
      read a aw (ao + aw * k))) with
  | none =>
    simp only [Option.map_none, pure_bind]
    change true = true ↔ _
    simp only [true_iff]
    intro i hi
    have := List.find?_eq_none.mp h i (by simp [List.mem_range'_1]; omega)
    simpa using this
  | some k =>
    simp only [Option.map_some, pure_bind]
    change false = true ↔ _
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_range'_1, decide_eq_true_eq] at hmem hp
    simp only [Bool.false_eq_true, false_iff, not_forall, not_le]
    exact ⟨k, by omega, hp⟩

/-- Syzygy criterion soundness: a positive answer names a member dividing the query. -/
theorem Syzygies.find_sound {arity : Nat} {set : Syzygies} {q : ByteArray} {qo : Nat}
    (h : (set.find arity q qo).1 = true) : set.Covers arity (queryVec q qo) := by
  revert h
  unfold Syzygies.find
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine forIn_bind (fun r : Bool × Nat => r.1 = true → set.Covers arity (queryVec q qo))
    (fun _ (b : Option (Bool × Nat) × Nat) => b.1 = none)
    (fun b => ∀ r, b.1 = some r → r.1 = true → set.Covers arity (queryVec q qo)) ?_ rfl ?_
  · intro pref i suff hxs b _ r hr
    obtain ⟨rfl, hlt⟩ := range_split hxs
    subst hr
    split_ifs with hm hd
    · intro r _ _
      exact ⟨pref.length, hlt, fun v hv => (dividesAt_iff _ _ _ _ _ _ _).mp hd v hv⟩
    · rfl
    · rfl
  · intro b hb
    rcases hb with hb | hb
    · simp [hb]
    · revert hb
      rcases b with ⟨_ | r, w⟩
      · simp
      · exact fun hb => hb r rfl

theorem Syzygies.findFrom_sound {arity : Nat} {set : Syzygies} {mask : UInt64} {q : ByteArray}
    {qo work hint : Nat} (h : (set.findFrom arity mask q qo work hint).1 = true) :
    set.Covers arity (queryVec q qo) := by
  revert h
  unfold Syzygies.findFrom
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  refine forIn_bind (fun r : Bool × Nat × Nat => r.1 = true → set.Covers arity (queryVec q qo))
    (fun _ (b : Option (Bool × Nat × Nat) × Nat) => b.1 = none)
    (fun b => ∀ r, b.1 = some r → r.1 = true → set.Covers arity (queryVec q qo)) ?_ rfl ?_
  · intro pref i suff hxs b _ r hr
    obtain ⟨rfl, hlt⟩ := range_split hxs
    subst hr
    split_ifs with hm hd
    · intro r _ _
      exact ⟨pref.length, hlt, fun v hv => (dividesAt_iff _ _ _ _ _ _ _).mp hd v hv⟩
    · rfl
    · rfl
  · intro b hb
    rcases hb with hb | hb
    · simp [hb]
    · revert hb
      rcases b with ⟨_ | r, w⟩
      · simp
      · exact fun hb => hb r rfl

/-- `findHint` soundness: a positive answer names a member dividing the query. -/
theorem Syzygies.findHint_sound {arity : Nat} {set : Syzygies} {hint : Nat} {q : ByteArray}
    {qo : Nat} (h : (set.findHint arity hint q qo).1 = true) : set.Covers arity (queryVec q qo) := by
  unfold Syzygies.findHint at h
  dsimp only at h
  split at h
  · rename_i hh
    split at h
    · split at h
      · rename_i hd
        exact ⟨hint, hh, fun v hv => (dividesAt_iff _ _ _ _ _ _ _).mp hd v hv⟩
      · exact Syzygies.findFrom_sound h
    · exact Syzygies.findFrom_sound h
  · exact Syzygies.findFrom_sound h

/-! # Bytes -/

namespace Buffer

theorem read_append_left {A B : ByteArray} {w o : Nat} (h : o + w ≤ A.size) :
    read (A ++ B) w o = read A w o :=
  MatrixBytes.read_congr _ _ _ _ fun i _ hi => by
    rw [HexGroebnerTheory.Refines.Bytes.getElem!_append, ite_eq_left_iff.mpr (by omega)]

theorem read_append_right {A B : ByteArray} {w o : Nat} (h : A.size ≤ o) :
    read (A ++ B) w o = read B w (o - A.size) := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read]
    rw [ih (by omega), HexGroebnerTheory.Refines.Bytes.getElem!_append, ite_eq_right_iff.mpr (by omega)]
    congr 3
    omega

theorem read_extract {src : ByteArray} {s e w o : Nat} (h : s + o + w ≤ e) :
    read (src.extract s e) w o = read src w (s + o) := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read]
    rw [ih (by omega), HexGroebnerTheory.Refines.Bytes.getElem!_extract_of_lt _ (by omega)]
    congr 3

/-- Copying a slice to the end of `dest` appends it. -/
theorem copySlice_end (src dest : ByteArray) (off len : Nat) (exact : Bool) :
    src.copySlice off dest dest.size len exact = dest ++ src.extract off (off + len) := by
  rw [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size,
    show dest.extract (dest.size + min len (src.data.size - off)) dest.data.size = ByteArray.empty
      from ByteArray.extract_eq_empty_iff.mpr (by simp), ByteArray.append_empty]

theorem size_extract_of_le {src : ByteArray} {s e : Nat} (h : e ≤ src.size) (hs : s ≤ e) :
    (src.extract s e).size = e - s := by
  rw [ByteArray.size_extract]; omega

theorem push32_eq (b : ByteArray) (v : Nat) : push32 b v = Native.Gather.push 4 b v := by
  simp [push32, Native.Gather.push, Nat.div_div_eq_div_mul, Nat.toUInt8_eq]

@[simp] theorem size_push32 (b : ByteArray) (v : Nat) : (push32 b v).size = b.size + 4 := by
  rw [push32_eq, MatrixBytes.size_push]

theorem read_push32_self (b : ByteArray) {v : Nat} (hv : v < 2 ^ 32) :
    read (push32 b v) 4 b.size = v := by
  rw [push32_eq, MatrixBytes.read_push_self, Nat.mod_eq_of_lt (by simpa using hv)]

theorem read_push32_lt (b : ByteArray) (v : Nat) {o : Nat} (h : o + 4 ≤ b.size) :
    read (push32 b v) 4 o = read b 4 o := by
  rw [push32_eq, MatrixBytes.read_push_lt _ _ _ _ _ h]

end Buffer

open Buffer

/-- Slot `t < c` of `arity`-word records ends within `c` records. -/
theorem slot_le {a t c v : Nat} (ht : t < c) (hv : v < a) : 4 * a * t + 4 * v + 4 ≤ 4 * a * c := by
  have : a * (t + 1) ≤ a * c := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_add] at this
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- The packing loop of `insert` after `k` coordinates: each coordinate fits
`u32` and the packed vector reads back the query. -/
private def Packing (arity : Nat) (q : ByteArray) (qo : Nat) (k : Nat) (p : ByteArray) : Prop :=
  p.size = 4 * k ∧ ∀ v < k, v < arity → read p 4 (4 * v) = queryVec q qo v ∧ queryVec q qo v < 2 ^ 32

/-- The filtering loop of `insert` after the members `j < k`: the kept set has
`c` members, each a copy of an old one, and every old member is kept or is
divided by the packed query. -/
private def Kept (arity : Nat) (set : Syzygies) (x : Nat → Nat) (k : Nat) (kept : Syzygies) :
    Prop :=
  ∃ c, kept.masks.size = 8 * c ∧ kept.exps.size = 4 * arity * c ∧
    (∀ t < c, ∃ j < set.size, ∀ v < arity, kept.member arity t v = set.member arity j v) ∧
    ∀ j < k, (∃ t < c, ∀ v < arity, kept.member arity t v = set.member arity j v) ∨
      Divides arity x (set.member arity j)

/-- The conclusion of `Syzygies.insert_spec`. -/
private def InsertOk (arity : Nat) (set : Syzygies) (q : ByteArray) (qo : Nat) (set' : Syzygies)
    (inserted : Bool) : Prop :=
  set'.valid arity ∧
    (∀ i < set.size, set'.Covers arity (set.member arity i)) ∧
    set'.Covers arity (queryVec q qo) ∧
    (∀ i < set'.size, (∃ j < set.size, ∀ v < arity, set'.member arity i v = set.member arity j v) ∨
      ∀ v < arity, set'.member arity i v = queryVec q qo v) ∧
    (inserted = false → set' = set) ∧
    (inserted = true → ∀ v < arity, queryVec q qo v < 2 ^ 32) ∧
    ∀ i < set.size, (∃ j < set'.size, ∀ v < arity, set'.member arity j v = set.member arity i v) ∨
      Divides arity (queryVec q qo) (set.member arity i)

private theorem insert_ok {arity : Nat} {set set' : Syzygies} {q : ByteArray} {qo : Nat}
    {inserted : Bool} {w : Nat} (hv : set.valid arity)
    (h : set.insert arity q qo = some (set', inserted, w)) : InsertOk arity set q qo set' inserted := by
  have hvm : set.masks.size % 8 = 0 := by
    have := hv; simp only [Syzygies.valid, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hve : set.exps.size = set.size * 4 * arity := by
    have := hv; simp only [Syzygies.valid, Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hsz : set.masks.size = 8 * set.size := by
    simp only [Syzygies.size]; omega
  unfold Syzygies.insert at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · rename_i hf
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    refine ⟨hv, fun i hi => ⟨i, hi, Divides.refl _ _⟩, Syzygies.find_sound hf,
      fun i hi => .inl ⟨i, hi, fun _ _ => rfl⟩, fun _ => rfl, fun h => absurd h (by simp),
      fun i hi => .inl ⟨i, hi, fun _ _ => rfl⟩⟩
  revert h
  refine forIn_bind (xs := List.range' 0 arity) (init := (none, ByteArray.emptyWithCapacity (4 * arity)))
    (fun r => r = some (set', inserted, w) → InsertOk arity set q qo set' inserted)
    (fun pref (b : Option (Option (Syzygies × Bool × Nat)) × ByteArray) =>
      b.1 = none ∧ Packing arity q qo pref.length b.2)
    (fun b => b.1 = some none) ?_ ⟨rfl, rfl, by simp⟩ ?_
  · intro pref v suff hxs b hb r hr
    by_cases hbig : Native.read q 8 (qo + 8 * v) ≥ 2 ^ 32
    · simp only [hbig, ↓reduceIte] at hr; subst hr; rfl
    simp only [hbig, ↓reduceIte] at hr; subst hr
    obtain ⟨-, hI⟩ := hb
    obtain ⟨rfl, hlt⟩ := range_split hxs
    · refine ⟨rfl, ?_, fun u hu hua => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, size_push32, hI.1]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil] at hu
        have hq : queryVec q qo pref.length < 2 ^ 32 := by simp [queryVec]; omega
        rcases Nat.lt_or_ge u pref.length with hu' | hu'
        · rw [read_push32_lt _ _ (by rw [hI.1]; omega)]
          exact hI.2 u hu' hua
        · obtain rfl : u = pref.length := by omega
          show read (push32 b.2 (queryVec q qo pref.length)) 4 (4 * pref.length) = _ ∧ _
          rw [show 4 * pref.length = b.2.size by rw [hI.1], read_push32_self _ hq]
          exact ⟨rfl, hq⟩
  · intro b hb
    rcases hb with ⟨hr, hI⟩ | hr
    swap
    · rw [hr]; intro h; simp at h
    rw [hr]
    simp only [List.length_range'] at hI
    generalize b.2 = p at hI ⊢
    refine forIn_bind (fun r => r = some (set', inserted, w) → InsertOk arity set q qo set' inserted)
      (fun pref (kept : Syzygies) => Kept arity set (queryVec q qo) pref.length kept)
      (fun _ => False) ?_ ⟨0, by simp, by simp, fun t ht => absurd ht (by omega), fun j hj => absurd hj (by simp)⟩ ?_
    · intro pref j suff hxs kept hkept r hr
      split_ifs at hr with hk
      all_goals subst hr
      all_goals obtain ⟨c, hcm, hce, hold, hcov⟩ := hkept
      all_goals obtain ⟨rfl, hlt⟩ := range_split hxs
      have hex : 4 * arity * pref.length + 4 * arity ≤ set.exps.size := by
        rw [hve]; nlinarith
      have hmx : 8 * pref.length + 8 ≤ set.masks.size := by rw [hsz]; omega
      · refine ⟨c + 1, ?_, ?_, fun t ht => ?_, fun i hi => ?_⟩
        · dsimp only
          rw [copySlice_end, ByteArray.size_append, size_extract_of_le hmx (by omega), hcm]
          omega
        · dsimp only
          rw [copySlice_end, ByteArray.size_append, size_extract_of_le hex (by omega), hce]
          rw [Nat.add_sub_cancel_left]; ring
        · rcases Nat.lt_or_ge t c with ht' | ht'
          · obtain ⟨j, hj, he⟩ := hold t ht'
            refine ⟨j, hj, fun v hv => ?_⟩
            rw [← he v hv]
            simp only [Syzygies.member, copySlice_end]
            rw [read_append_left (by rw [hce]; exact slot_le ht' hv)]
          · obtain rfl : t = c := by omega
            refine ⟨pref.length, hlt, fun v hv => ?_⟩
            simp only [Syzygies.member, copySlice_end]
            rw [read_append_right (by rw [hce]; omega), read_extract (by rw [hce]; omega)]
            exact congrArg (read set.exps 4) (by rw [hce]; omega)
        · simp only [List.length_append, List.length_cons, List.length_nil] at hi
          rcases Nat.lt_or_ge i pref.length with hi' | hi'
          · rcases hcov i hi' with ⟨t, ht, he⟩ | hd
            · refine .inl ⟨t, by omega, fun v hv => ?_⟩
              rw [← he v hv]
              simp only [Syzygies.member, copySlice_end]
              rw [read_append_left (by rw [hce]; exact slot_le ht hv)]
            · exact .inr hd
          · obtain rfl : i = pref.length := by omega
            refine .inl ⟨c, by omega, fun v hv => ?_⟩
            simp only [Syzygies.member, copySlice_end]
            rw [read_append_right (by rw [hce]; omega), read_extract (by rw [hce]; omega)]
            exact congrArg (read set.exps 4) (by rw [hce]; omega)
      · refine ⟨c, hcm, hce, hold, fun i hi => ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        rcases Nat.lt_or_ge i pref.length with hi' | hi'
        · exact hcov i hi'
        · obtain rfl : i = pref.length := by omega
          simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
            not_or, Bool.not_eq_false] at hk
          refine .inr fun v hv => ?_
          have := (dividesAt_iff _ _ _ _ _ _ _).mp hk.2 v hv
          rw [Nat.zero_add, (hI.2 v hv hv).1] at this
          exact this
    · intro kept hk' h
      rcases hk' with ⟨c, hcm, hce, hold, hcov⟩ | hf
      swap
      · exact hf.elim
      change some _ = some _ at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hS, rfl, -⟩ := h
      simp only [List.length_range'] at hcov
      have he : set'.exps = kept.exps ++ p := by rw [← hS]
      have hm : set'.masks.size = 8 * (c + 1) := by
        rw [← hS]
        simp only [Native.size_write]
        change (kept.masks ++ ⟨Array.replicate 8 0⟩).size = _
        rw [ByteArray.size_append, hcm]
        show 8 * c + (Array.replicate 8 (0 : UInt8)).size = _
        rw [Array.size_replicate]; omega
      have hsize : set'.size = c + 1 := by simp only [Syzygies.size, hm]; omega
      have hlast : ∀ v < arity, set'.member arity c v = queryVec q qo v := by
        intro v hv
        simp only [Syzygies.member, he]
        rw [read_append_right (by rw [hce]; omega), show 4 * arity * c + 4 * v - kept.exps.size =
          4 * v by rw [hce]; omega]
        exact (hI.2 v hv hv).1
      have hfirst : ∀ t < c, ∀ v < arity, set'.member arity t v = kept.member arity t v := by
        intro t ht v hv
        simp only [Syzygies.member, he]
        rw [read_append_left (by rw [hce]; exact slot_le ht hv)]
      refine ⟨?_, fun i hi => ?_, ⟨c, by omega, fun v hv => (hlast v hv).le⟩, fun i hi => ?_,
        fun h => absurd h (by simp), fun _ v hv => (hI.2 v hv hv).2, fun i hi => ?_⟩
      · simp only [Syzygies.valid, hsize, Bool.and_eq_true, beq_iff_eq, hm, he,
          ByteArray.size_append, hce, hI.1]
        constructor
        · simp
        · ring
      · rcases hcov i hi with ⟨t, ht, he⟩ | hd
        · exact ⟨t, by omega, fun v hv => by rw [hfirst t ht v hv, he v hv]⟩
        · exact ⟨c, by omega, fun v hv => by rw [hlast v hv]; exact hd v hv⟩
      · rw [hsize] at hi
        rcases Nat.lt_or_ge i c with hi' | hi'
        · obtain ⟨j, hj, he⟩ := hold i hi'
          exact .inl ⟨j, hj, fun v hv => by rw [hfirst i hi' v hv, he v hv]⟩
        · obtain rfl : i = c := by omega
          exact .inr hlast
      · rcases hcov i hi with ⟨t, ht, he⟩ | hd
        · exact .inl ⟨t, by omega, fun v hv => by rw [hfirst t ht v hv, he v hv]⟩
        · exact .inr hd


/-- Insertion keeps the set well-formed and only grows the monomial module it
generates: every old member is divisible by a new one, the query is, and every
new member is an old member or the query. A rejected query leaves the set
unchanged; an inserted one fits `u32`. -/
theorem Syzygies.insert_spec {arity : Nat} {set set' : Syzygies} {q : ByteArray} {qo : Nat}
    {inserted : Bool} {w : Nat} (hv : set.valid arity)
    (h : set.insert arity q qo = some (set', inserted, w)) :
    set'.valid arity ∧
    (∀ i < set.size, set'.Covers arity (set.member arity i)) ∧
    set'.Covers arity (queryVec q qo) ∧
    (∀ i < set'.size, (∃ j < set.size, ∀ v < arity, set'.member arity i v = set.member arity j v) ∨
      ∀ v < arity, set'.member arity i v = queryVec q qo v) ∧
    (inserted = false → set' = set) ∧
    (inserted = true → ∀ v < arity, queryVec q qo v < 2 ^ 32) :=
  let ⟨h1, h2, h3, h4, h5, h6, _⟩ := insert_ok hv h
  ⟨h1, h2, h3, h4, h5, h6⟩

/-- Insertion removes only members the query divides: every old member survives
as a member of the new set (the same vector) or is divisible by the query. -/
theorem Syzygies.insert_removal {arity : Nat} {set set' : Syzygies} {q : ByteArray} {qo : Nat}
    {inserted : Bool} {w : Nat} (hv : set.valid arity)
    (h : set.insert arity q qo = some (set', inserted, w)) :
    ∀ i < set.size, (∃ j < set'.size, ∀ v < arity, set'.member arity j v = set.member arity i v) ∨
      Divides arity (queryVec q qo) (set.member arity i) :=
  (insert_ok hv h).2.2.2.2.2.2

/-! # The syzygy wrappers of the labelled state -/

/-- The Lean body of the extern syzygy test is `isSyzygyPortable`. That the C
implementation agrees with this body is the project's trust assumption. -/
theorem isSyzygy_eq (arity : Nat) (set : Syzygies) (q : ByteArray) :
    Native.Signature.isSyzygy arity set q = isSyzygyPortable arity set q := rfl

/-- The Lean body of the extern syzygy insertion is `addSyzygyPortable`. That the
C implementation agrees with this body is the project's trust assumption. -/
theorem addSyzygy_eq (arity : Nat) (set : Syzygies) (q : ByteArray) :
    Native.Signature.addSyzygy arity set q = addSyzygyPortable arity set q := rfl

/-- Either test path returns the portable search when it returns anything. -/
theorem test_some {c : Bool} {arity : Nat} {set : Syzygies} {q : ByteArray} {r : Bool × Nat}
    (h : (if c = true then Native.Signature.isSyzygy arity set q
      else some (set.find arity q 0)) = some r) : r = set.find arity q 0 := by
  split at h
  · rw [isSyzygy_eq, isSyzygyPortable] at h
    split at h
    · exact absurd h (by simp)
    · exact (Option.some.inj h).symm
  · exact (Option.some.inj h).symm

/-- Either insertion path returns the portable insertion when it returns anything. -/
theorem insert_some {c : Bool} {arity : Nat} {set : Syzygies} {q : ByteArray}
    {r : Syzygies × Bool × Nat}
    (h : (if c = true then Native.Signature.addSyzygy arity set q
      else set.insert arity q 0) = some r) : set.insert arity q 0 = some r := by
  split at h
  · rw [addSyzygy_eq, addSyzygyPortable] at h
    split at h
    · exact absurd h (by simp)
    · exact h
  · exact h

namespace State
open Hex.Groebner.Signature Queue

/-- A positive syzygy test names a member of the set of its index dividing the query. -/
theorem isSyzygy_sound {context : Context} {limits : Limits} {state : Signature.State}
    {index : Nat} {q : ByteArray} {s s' : Workspace}
    (h : (state.isSyzygy context limits index q).run.run s = (.ok true, s')) :
    ∃ set, state.syzygies[index]? = some set ∧ set.Covers context.variables (queryVec q 0) := by
  unfold Signature.State.isSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [pure_ok] at h
    exact absurd h.1 (by simp)
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · split at h
      · rename_i found work hr
        obtain ⟨_, _, _, hf⟩ := bind_ok.1 h
        rw [pure_ok] at hf
        obtain rfl := hf.1
        exact ⟨set, rfl, Syzygies.find_sound (by rw [← test_some hr])⟩
      · simp only [throw_ok] at h

/-- A successful syzygy insertion is the portable insertion into the set of its
index, replacing that set when the query is inserted; the table is unchanged. -/
theorem addSyzygy_spec {context : Context} {limits : Limits} {state state' : Signature.State}
    {index : Nat} {q : ByteArray} {s s' : Workspace}
    (h : (state.addSyzygy context limits index q).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ ∃ set set' inserted work, state.syzygies[index]? = some set ∧
      set.valid context.variables = true ∧ q.size = 8 * context.variables ∧
      set.insert context.variables q 0 = some (set', inserted, work) ∧
      state' = if inserted then { state with syzygies := state.syzygies.set! index set' }
        else state := by
  unfold Signature.State.addSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [throw_ok] at h
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · rename_i hg
      split at h
      · rename_i set' inserted work hr
        obtain ⟨_, s₁, hsp, h⟩ := bind_ok.1 h
        obtain ⟨-, rfl⟩ := spend_ok.1 hsp
        have hi := insert_some hr
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne, ne_eq,
          not_or, Bool.not_eq_false, not_not] at hg
        cases inserted
        · simp only [Bool.not_false, ↓reduceIte, pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, set, set', false, work, rfl, hg.1, hg.2, hi, by simp⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, s₂, ha, h⟩ := bind_ok.1 h
          obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
          rw [pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [State.bump, modify_ok] at hb
          subst hb
          exact ⟨(Normalize.allocate_ok ha).1, set, set', true, work, rfl, hg.1, hg.2, hi, by simp⟩
      · simp only [throw_ok] at h

end State

/-! # Screening a pending batch -/

/-- Vector `k` of a packed u32 batch of arity `arity`. -/
def vecAt (arity : Nat) (exps : ByteArray) (k : Nat) : Nat → Nat :=
  fun v => read exps 4 (4 * (arity * k + v))

theorem samePending_iff (arity : Nat) (exps : ByteArray) (j k : Nat) :
    samePending arity exps j k = true ↔
      ∀ v < arity, vecAt arity exps j v = vecAt arity exps k v := by
  unfold samePending
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [Scan.forIn_find]
  cases h : (List.range' 0 arity).find? (fun v => decide ((read exps 4 (4 * (arity * j + v)) !=
      read exps 4 (4 * (arity * k + v))) = true)) with
  | none =>
    simp only [Option.map_none, pure_bind]
    change true = true ↔ _
    simp only [true_iff]
    intro v hv
    have := List.find?_eq_none.mp h v (by simp [List.mem_range'_1]; omega)
    simpa [vecAt] using this
  | some v =>
    simp only [Option.map_some, pure_bind]
    change false = true ↔ _
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_range'_1] at hmem
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
    simp only [Bool.false_eq_true, false_iff, not_forall]
    exact ⟨v, by omega, hp⟩

theorem getElem!_set! (a : Array Nat) (i x t : Nat) :
    (a.set! i x)[t]! = x ∨ (a.set! i x)[t]! = a[t]! := by
  by_cases hit : i = t
  · subst hit
    by_cases hi : i < a.size
    · exact .inl (Array.getElem!_set!_self a i x hi)
    · right
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte]
  · exact .inr (Array.getElem!_set!_ne a i t x hit)

theorem replicate_getElem! (n i : Nat) : (Array.replicate n 0)[i]! = 0 := by
  by_cases hi : i < n
  · rw [getElem!_pos _ i (by simpa using hi)]
    simp
  · rw [getElem!_neg _ i (by simpa using hi)]
    rfl

/-- What byte `k` of a screen result records about copy `k`. -/
def Screened (arity : Nat) (sets : Array Syzygies) (index exps out : ByteArray) : Prop :=
  ∀ k < out.size,
    (out[k]! = 1 → ∃ set, sets[read index 4 (4 * k)]? = some set ∧
      set.Covers arity (vecAt arity exps k)) ∧
    (out[k]! = 2 → ∃ j < k, out[j]! = 0 ∧ read index 4 (4 * j) = read index 4 (4 * k) ∧
      ∀ v < arity, vecAt arity exps j v = vecAt arity exps k v)

/-- Occupied repeat slots name earlier copies of byte `0`. -/
private def Slots (slots : Array Nat) (out : ByteArray) : Prop :=
  ∀ i : Nat, slots[i]! = 0 ∨ (slots[i]! - 1 < out.size ∧ out[slots[i]! - 1]! = 0)

private theorem Screened.push {arity : Nat} {sets : Array Syzygies} {index exps out : ByteArray}
    (h : Screened arity sets index exps out) (b : UInt8)
    (h1 : b = 1 → ∃ set, sets[read index 4 (4 * out.size)]? = some set ∧
      set.Covers arity (vecAt arity exps out.size))
    (h2 : b = 2 → ∃ j < out.size, out[j]! = 0 ∧ read index 4 (4 * j) = read index 4 (4 * out.size) ∧
      ∀ v < arity, vecAt arity exps j v = vecAt arity exps out.size v) :
    Screened arity sets index exps (out.push b) := by
  intro k hk
  rw [ByteArray.size_push] at hk
  rcases Nat.lt_or_ge k out.size with hk' | hk'
  · rw [ByteArray.getElem!_push_lt _ _ _ hk']
    obtain ⟨g1, g2⟩ := h k hk'
    refine ⟨g1, fun h' => ?_⟩
    obtain ⟨j, hj, hj0, hji, hjv⟩ := g2 h'
    exact ⟨j, hj, by rw [ByteArray.getElem!_push_lt _ _ _ (by omega)]; exact hj0, hji, hjv⟩
  · obtain rfl : k = out.size := by omega
    rw [ByteArray.getElem!_push_eq]
    refine ⟨h1, fun h' => ?_⟩
    obtain ⟨j, hj, hj0, hji, hjv⟩ := h2 h'
    exact ⟨j, hj, by rw [ByteArray.getElem!_push_lt _ _ _ hj]; exact hj0, hji, hjv⟩

private theorem Slots.push {slots : Array Nat} {out : ByteArray} (h : Slots slots out) (b : UInt8) :
    Slots slots (out.push b) := fun i => by
  rcases h i with h | ⟨hl, h0⟩
  · exact .inl h
  · exact .inr ⟨by rw [ByteArray.size_push]; omega, by rw [ByteArray.getElem!_push_lt _ _ _ hl]; exact h0⟩

/-- The packed u64 query of copy `k` reads back that copy. -/
private theorem query_spec (arity : Nat) (exps : ByteArray) (k : Nat) :
    ∀ v < arity, queryVec (forIn (List.range' 0 arity) (ByteArray.emptyWithCapacity (8 * arity))
      (fun v (q : ByteArray) => (pure (ForInStep.yield (write (q ++ { data := Array.replicate 8 0 }) 8
        (8 * v) (Native.read exps 4 (4 * (arity * k + v))))) : Id _))).run 0 v =
      vecAt arity exps k v := by
  have := forIn_id (xs := List.range' 0 arity) (init := ByteArray.emptyWithCapacity (8 * arity))
    (f := fun v (q : ByteArray) => (pure (ForInStep.yield (write (q ++ { data := Array.replicate 8 0 }) 8
        (8 * v) (Native.read exps 4 (4 * (arity * k + v))))) : Id _))
    (fun pref (q : ByteArray) => q.size = 8 * pref.length ∧
      ∀ v < pref.length, read q 8 (8 * v) = vecAt arity exps k v) (fun _ => False)
    (fun pref x suff hxs q hq r hr => by
      obtain ⟨rfl, -⟩ := range_split hxs
      subst hr
      obtain ⟨hs, hr⟩ := hq
      have hz : (q ++ { data := Array.replicate 8 0 }).size = 8 * pref.length + 8 := by
        rw [ByteArray.size_append, hs]; rfl
      refine ⟨by rw [MatrixBytes.size_write', hz, List.length_append, List.length_singleton]; ring,
        fun v hv => ?_⟩
      rw [List.length_append, List.length_singleton] at hv
      rcases Nat.lt_or_ge v pref.length with hv' | hv'
      · rw [MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega), read_append_left (by omega)]
        exact hr v hv'
      · obtain rfl : v = pref.length := by omega
        rw [MatrixBytes.read_write_self _ _ _ _ (by omega)]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (MatrixBytes.read_lt _ _ _) (by norm_num)))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rcases this with ⟨-, h⟩ | h
  · intro v hv
    simp only [queryVec, Nat.zero_add]
    exact h v (by simpa using hv)
  · exact h.elim

theorem run_bind_eq {α β : Type} {x : Id α} {f : α → Id β} {r : β} (h : (x >>= f).run = r) :
    ∃ a, a = x.run ∧ (f a).run = r := ⟨_, rfl, h⟩

/-- A repeat found by the probe of copy `k` is an earlier copy of byte `0` with the
same index and vector. -/
private theorem probe_spec {arity cap k : Nat} {index exps out : ByteArray} {slots : Array Nat}
    (hsl : Slots slots out) (init : Nat × Nat × Bool) (hinit : init.2.2 = false)
    {p : Nat × Nat × Bool}
    (hp : p = (forIn (List.range' 0 cap) init (fun _ (c : Nat × Nat × Bool) =>
      (if (slots[c.2.1]! == 0) = true then pure (ForInStep.done (c.1, c.2.1, c.2.2))
      else if (read index 4 (4 * (slots[c.2.1]! - 1)) == read index 4 (4 * k)) = true then
        if samePending arity exps (slots[c.2.1]! - 1) k = true then
          pure (ForInStep.done (c.1 + 1 + arity, c.2.1, true))
        else pure (ForInStep.yield (c.1 + 1 + arity, (c.2.1 + 1) % cap, c.2.2))
      else pure (ForInStep.yield (c.1 + 1, (c.2.1 + 1) % cap, c.2.2)) : Id _))).run) :
    p.2.2 = true → ∃ j < out.size, out[j]! = 0 ∧ read index 4 (4 * j) = read index 4 (4 * k) ∧
      ∀ v < arity, vecAt arity exps j v = vecAt arity exps k v := by
  let Hit : Nat × Nat × Bool → Prop := fun c => c.2.2 = true → ∃ j < out.size, out[j]! = 0 ∧
    read index 4 (4 * j) = read index 4 (4 * k) ∧
      ∀ v < arity, vecAt arity exps j v = vecAt arity exps k v
  subst hp
  refine (forIn_id (I := fun _ c => Hit c) (J := Hit) ?_ ?_).elim id id
  · intro _ _ _ _ c hc r hr
    split_ifs at hr with h1 h2 h3
    all_goals subst hr
    · exact hc
    · intro _
      rcases hsl c.2.1 with h0 | ⟨hl, h0⟩
      · exact absurd (beq_iff_eq.mpr h0) (by simpa using h1)
      · exact ⟨_, hl, h0, beq_iff_eq.mp h2, (samePending_iff _ _ _ _).mp h3⟩
    · exact hc
    · exact hc
  · intro h
    exact absurd h (by simp [hinit])

/-- Screen soundness: byte `1` marks a copy covered by the set of its index;
byte `2` marks a copy equal, in index and vector, to an earlier copy of byte `0`. -/
theorem screenCore_sound {arity : Nat} {sets : Array Syzygies} {index exps out : ByteArray}
    {work : Nat} (h : screenCore arity sets index exps = some (out, work)) :
    out.size = index.size / 4 ∧ Screened arity sets index exps out := by
  unfold screenCore at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · simp at h
  · revert h
    refine forIn_bind (P := fun r => r = some (out, work) →
        out.size = index.size / 4 ∧ Screened arity sets index exps out)
      (I := fun pref b => b.1 = none ∧ b.2.2.1.size = pref.length ∧
        Screened arity sets index exps b.2.2.1 ∧ Slots b.2.1 b.2.2.1)
      (J := fun b => b.1 = some none) ?_
      ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), fun i => .inl (replicate_getElem! _ i)⟩ ?_
    · intro pref k suff hxs b hb r hr
      obtain ⟨rfl, hk⟩ := range_split hxs
      obtain ⟨-, hsz, hscr, hsl⟩ := hb
      rcases hs : sets[read index 4 (4 * pref.length)]? with _ | set
      · rw [hs] at hr
        subst hr
        rfl
      rw [hs] at hr
      obtain ⟨q, hq, hr⟩ := run_bind_eq hr
      have hQ : ∀ v < arity, queryVec q 0 v = vecAt arity exps pref.length v := by
        subst hq; exact query_spec arity exps pref.length
      have hout : (b.2.2.1).size = pref.length := hsz
      by_cases hf : (set.find arity q 0).1 = true
      · simp only [hf, ↓reduceIte] at hr
        subst hr
        refine ⟨rfl, by simp [hsz], hscr.push 1 (fun _ => ⟨set, by rw [hout]; exact hs,
          (Syzygies.find_sound hf).congr fun v hv => by rw [hout]; exact (hQ v hv).symm⟩) (fun h => absurd h (by decide)), hsl.push 1⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨p, hp, hr⟩ := run_bind_eq hr
        have hhit := probe_spec hsl _ rfl hp
        by_cases hp2 : p.2.2 = true
        · simp only [hp2, ↓reduceIte] at hr
          subst hr
          refine ⟨rfl, by simp [hsz], hscr.push 2 (fun h => absurd h (by decide)) (fun _ => ?_),
            hsl.push 2⟩
          obtain ⟨j, hj, hj0, hji, hjv⟩ := hhit hp2
          exact ⟨j, by omega, hj0, by rw [hout]; exact hji, by rw [hout]; exact hjv⟩
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hr
          subst hr
          refine ⟨rfl, by simp [hsz], hscr.push 0 (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)), fun t => ?_⟩
          rcases getElem!_set! b.2.1 p.2.1 (pref.length + 1) t with ht | ht <;> rw [ht]
          · refine .inr ⟨by rw [ByteArray.size_push]; omega, ?_⟩
            rw [Nat.add_sub_cancel, ← hout, ByteArray.getElem!_push_eq]
          · exact hsl.push 0 t
    · intro b hb
      rcases hb with ⟨h1, hsz, hscr, -⟩ | h1
      · simp only [h1]
        intro h
        cases h
        exact ⟨by simpa using hsz, hscr⟩
      · simp only [h1]
        intro h
        cases h

/-- The screen of an aligned batch over well-formed sets, whose every copy has the
index of a set, answers. -/
theorem screenCore_some {arity : Nat} {sets : Array Syzygies} {index exps : ByteArray}
    (hm : index.size % 4 = 0) (he : exps.size = index.size / 4 * 4 * arity)
    (hv : ∀ j < sets.size, sets[j]!.valid arity = true)
    (ha : screenAdmits arity sets (index.size / 4) = true)
    (hix : ∀ k < index.size / 4, read index 4 (4 * k) < sets.size) :
    ∃ r, screenCore arity sets index exps = some r := by
  unfold screenCore
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  split
  · rename_i hc
    exfalso
    have hany : sets.any (fun x => !x.valid arity) = false := by
      rw [Array.any_eq_false]
      intro j hj
      have := hv j hj
      rw [getElem!_pos sets j hj] at this
      simp [this]
    simp [hm, he, hany, ha] at hc
  · refine forIn_bind (P := fun r => ∃ x, r = some x) (I := fun _ b => b.1 = none)
      (J := fun _ => False) ?_ rfl ?_
    · intro pref k suff hxs b hb r hr
      obtain ⟨rfl, hk⟩ := range_split hxs
      rcases hs : sets[read index 4 (4 * pref.length)]? with _ | set
      · exact absurd hs (by rw [Array.getElem?_eq_getElem (hix _ hk)]; simp)
      rw [hs] at hr
      obtain ⟨q, -, hr⟩ := run_bind_eq hr
      by_cases hf : (set.find arity q 0).1 = true
      · simp only [hf, ↓reduceIte] at hr
        subst hr
        rfl
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨p, -, hr⟩ := run_bind_eq hr
        by_cases hp2 : p.2.2 = true
        · simp only [hp2, ↓reduceIte] at hr
          subst hr
          rfl
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hr
          subst hr
          rfl
    · intro b hb
      rcases hb with h1 | h1
      · simp only [h1]
        exact ⟨_, rfl⟩
      · exact h1.elim

/-- The Lean body of the extern screen is `screenPortable`. That the C
implementation agrees with this body is the project's trust assumption. -/
theorem screen_eq (arity : Nat) (sets : Array Syzygies) (index exps : ByteArray) :
    Native.Signature.screen arity sets index exps = screenPortable arity sets index exps := rfl

/-- Either screen path returns `screenCore`'s result when it returns anything. -/
theorem screen_some {c : Bool} {arity : Nat} {sets : Array Syzygies} {index exps : ByteArray}
    {r : ByteArray × Nat}
    (h : (if c = true then Native.Signature.screen arity sets index exps
      else screenCore arity sets index exps) = some r) : screenCore arity sets index exps = some r := by
  split at h
  · rw [screen_eq, screenPortable] at h
    split at h
    · exact absurd h (by simp)
    · exact h
  · exact h

/-- Screen soundness for the labelled state: byte `k` of the result reports
copy `k` of the pending class as in `Screened`. -/
theorem State.screen_sound {context : Context} {limits : Limits} {state : Hex.Groebner.Signature.State}
    {pending : Hex.Groebner.Signature.Pending} {found : ByteArray} {s s' : Workspace}
    (h : (state.screen context limits pending).run.run s = (.ok found, s')) :
    found.size = pending.index.size / 4 ∧
      Screened context.variables state.syzygies pending.index pending.exps found := by
  unfold Hex.Groebner.Signature.State.screen at h
  simp only at h
  split at h
  · rename_i found' work hr
    obtain ⟨_, _, _, hf⟩ := Queue.bind_ok.1 h
    rw [Queue.pure_ok] at hf
    obtain ⟨rfl, -⟩ := hf
    exact screenCore_sound (screen_some hr)
  · simp only [Queue.throw_ok] at h

/-- info: 'HexGroebnerTheory.Refines.Signature.Syzygies.find_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.Syzygies.find_sound

/-- info: 'HexGroebnerTheory.Refines.Signature.Syzygies.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.Syzygies.insert_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.State.isSyzygy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.State.isSyzygy_sound

/-- info: 'HexGroebnerTheory.Refines.Signature.State.addSyzygy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.State.addSyzygy_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.screenCore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.screenCore_sound

/-- info: 'HexGroebnerTheory.Refines.Signature.State.screen_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.State.screen_sound

/-- info: 'HexGroebnerTheory.Refines.Signature.Syzygies.insert_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.Syzygies.insert_removal

end HexGroebnerTheory.Refines.Signature
