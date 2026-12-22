/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Refines.Divides
public import HexGroebnerTheory.Refines.Packed
public import HexGroebnerTheory.Refines.Normalize
public import HexGroebner.Signature.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Signature.Basic
import all HexGroebner.Native
import all HexGroebner.NativeSignature
import all HexGroebner.Signature.Symbolic
import Batteries.Data.Array.QSort
import HexGroebnerTheory.Refines.Ordered.Pack
import HexGroebnerTheory.Refines.MatrixBytes

@[expose] public section

/-! Reducer lookup of signature F4.

`Reducers.build` keeps, for each leading monomial, the element least in `key`
order (rank, then number of terms, then index), lists the kept elements in that
order (`build_spec`), and converts their leading monomials once into a lead
table of their exponent vectors and divisor masks (`leadTableCore_spec`).
`reducersOnCore` is the body of `reducersOnPortable`, the Lean body of the native
lookup `Native.Signature.reducersOn`; it returns for each query the first listed
leading monomial that divides it (`reducersOnCore_spec`): divisor masks are
complete (`divmask_sub`), so the mask filter never skips a divisor. The table is
read through later, larger monomial tables of the round, which keep every
exponent of the leads (`dividesIn_iff_mono`). Together, `Reducers.findAll` and `Reducers.find` return a divisor of
least rank among all elements whose leading monomial divides the query
(`findAll_least`, `findAll_wave`, `find_least`), the property the 1-singular
test and symbolic preprocessing of `prepare` read. -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Native Hex.Groebner.Native.Signature HexGroebnerTheory.Refines.Queue

namespace Lookup

/-! # Bytes -/

theorem read_four (d : ByteArray) (o : Nat) :
    Native.read d 4 o = d[o]!.toNat + 256 * (d[o + 1]!.toNat + 256 * (d[o + 1 + 1]!.toNat +
      256 * (d[o + 1 + 1 + 1]!.toNat + 256 * 0))) := rfl

theorem read_four_congr {d d' : ByteArray} {o o' : Nat}
    (h : ∀ m < 4, d[o + m]! = d'[o' + m]!) : Native.read d 4 o = Native.read d' 4 o' := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [read_four, read_four, show o + 1 + 1 = o + 2 by omega, show o + 2 + 1 = o + 3 by omega,
    show o' + 1 + 1 = o' + 2 by omega, show o' + 2 + 1 = o' + 3 by omega, h0, h1, h2, h3]

theorem read_lt (d : ByteArray) (w o : Nat) : Native.read d w o < 256 ^ w := by
  induction w generalizing o with
  | zero => simp [Native.read]
  | succ w ih =>
    simp only [Native.read]
    have := (d[o]!).toNat_lt
    have := ih (o + 1)
    rw [Nat.pow_succ]
    omega

@[simp] theorem size_push32 (d : ByteArray) (v : Nat) : (push32 d v).size = d.size + 4 := by
  simp [push32]

theorem getElem!_push32_lt (d : ByteArray) (v : Nat) {j : Nat} (hj : j < d.size) :
    (push32 d v)[j]! = d[j]! := by
  simp only [push32, ByteArray.getElem!_push, ByteArray.size_push]
  simp [show j ≠ d.size + 1 + 1 + 1 by omega, show j ≠ d.size + 1 + 1 by omega,
    show j ≠ d.size + 1 by omega, show j ≠ d.size by omega]

theorem read_push32_lt (d : ByteArray) (v : Nat) {o : Nat} (ho : o + 4 ≤ d.size) :
    Native.read (push32 d v) 4 o = Native.read d 4 o :=
  read_four_congr fun m hm => getElem!_push32_lt d v (by omega)

theorem read_push32_self (d : ByteArray) (v : Nat) :
    Native.read (push32 d v) 4 d.size = v % 2 ^ 32 := by
  simp only [Native.read, push32, ByteArray.getElem!_push, ByteArray.size_push]
  simp [UInt8.toNat_ofNat', show d.size ≠ d.size + 1 + 1 + 1 by omega,
    show d.size ≠ d.size + 1 + 1 by omega]
  omega

theorem getElem!_append (a c : ByteArray) (j : Nat) :
    (a ++ c)[j]! = if j < a.size then a[j]! else c[j - a.size]! :=
  Bytes.getElem!_append a c j

theorem read_append_lt (a c : ByteArray) {o : Nat} (ho : o + 4 ≤ a.size) :
    Native.read (a ++ c) 4 o = Native.read a 4 o :=
  read_four_congr fun m hm => by rw [getElem!_append, ite_eq_left (by omega)]

theorem read_append_right (a c : ByteArray) (o : Nat) :
    Native.read (a ++ c) 4 (a.size + o) = Native.read c 4 o :=
  read_four_congr fun m hm => by
    rw [getElem!_append, ite_eq_right (by omega)]
    congr 1
    omega

theorem read_foldl_push32 (l : List Nat) (d : ByteArray) :
    (l.foldl push32 d).size = d.size + 4 * l.length ∧
      (∀ o, o + 4 ≤ d.size → Native.read (l.foldl push32 d) 4 o = Native.read d 4 o) ∧
      ∀ k < l.length, Native.read (l.foldl push32 d) 4 (d.size + 4 * k) = l[k]! % 2 ^ 32 := by
  induction l generalizing d with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hs, hl, hr⟩ := ih (push32 d v)
    simp only [List.foldl_cons, List.length_cons, size_push32] at hs hl hr ⊢
    refine ⟨by omega, fun o ho => ?_, fun k hk => ?_⟩
    · rw [hl o (by omega), read_push32_lt d v ho]
    · rcases k with _ | k
      · rw [hl _ (by omega), Nat.mul_zero, Nat.add_zero, read_push32_self]
        simp
      · rw [show d.size + 4 * (k + 1) = d.size + 4 + 4 * k by omega, hr k (by omega)]
        simp

/-! # Masks -/

open Mask in
theorem fold_or_mono (L : List Nat) (g : Nat → UInt64) (m : UInt64) :
    Submask m (L.foldl (fun m j => m ||| g j) m) := by
  induction L generalizing m with
  | nil => exact UInt64.and_self
  | cons j L ih => exact (sub_or_left m (g j)).trans (ih _)

open Mask in
theorem fold_sub (L : List Nat) (fa fb : UInt64 → Nat → UInt64)
    (step : ∀ i ∈ L, ∀ m m', Submask m m' → Submask (fa m i) (fb m' i)) {m m' : UInt64}
    (h : Submask m m') : Submask (L.foldl fa m) (L.foldl fb m') := by
  induction L generalizing m m' with
  | nil => exact h
  | cons i L ih =>
    exact ih (fun j hj => step j (by simp [hj])) (step i (by simp) m m' h)

open Mask in
theorem or_sub {m m' x y : UInt64} (h : Submask m m') (hx : Submask x y) :
    Submask (m ||| x) (m' ||| y) := by
  unfold Submask at *
  apply UInt64.toBitVec_inj.1; ext i
  have h1 := congrArg (·.toBitVec[i]) h
  have h2 := congrArg (·.toBitVec[i]) hx
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
    at h1 h2 ⊢
  cases hm : m.toBitVec[i] <;> cases hm' : m'.toBitVec[i] <;> cases hx' : x.toBitVec[i] <;>
    cases hy : y.toBitVec[i] <;> simp_all

theorem ite_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep β)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- The mask bits of variable `i` beyond 64 variables. -/
def wideStep (e : ByteArray) (w o : Nat) (m : UInt64) (i : Nat) : UInt64 :=
  if (Native.read e w (o + w * i) != 0) = true then m ||| 1 <<< (i % 64).toUInt64 else m

/-- The mask bits of variable `i` with at most 64 variables. -/
def runStep (arity : Nat) (e : ByteArray) (w o : Nat) (m : UInt64) (i : Nat) : UInt64 :=
  (List.range' 0 (min (Native.read e w (o + w * i)) (64 / arity))).foldl
    (fun b j => b ||| 1 <<< (i * (64 / arity) + j).toUInt64) m

theorem divmask_eq (arity w : Nat) (e : ByteArray) (o : Nat) :
    divmask arity w e o =
      if arity = 0 then 0
      else if arity > 64 then (List.range' 0 arity).foldl (wideStep e w o) 0
      else (List.range' 0 arity).foldl (runStep arity e w o) 0 := by
  unfold divmask
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ite_yield, List.forIn_pure_yield_eq_foldl, pure_bind]
  by_cases h0 : arity = 0
  · subst h0; rfl
  · by_cases h64 : arity > 64
    · simp only [h0, h64, beq_iff_eq, ite_false, ite_true]; rfl
    · simp only [h0, h64, beq_iff_eq, ite_false]; rfl

/-- Divisor masks are complete: a dividing vector's mask is a submask of the
mask of the vector it divides, for any word widths and offsets. -/
theorem divmask_sub {arity wa wb oa ob : Nat} {ea eb : ByteArray}
    (h : ∀ i < arity, Native.read ea wa (oa + wa * i) ≤ Native.read eb wb (ob + wb * i)) :
    divmask arity wa ea oa &&& divmask arity wb eb ob = divmask arity wa ea oa := by
  change Mask.Submask _ _
  rw [divmask_eq, divmask_eq]
  by_cases h0 : arity = 0
  · simp only [h0, ite_true]; exact UInt64.and_self
  by_cases h64 : arity > 64
  · simp only [h0, h64, ite_false, ite_true]
    refine fold_sub _ _ _ (fun i hi m m' hm => ?_) UInt64.and_self
    simp only [List.mem_range'_1] at hi
    have := h i (by omega)
    unfold wideStep
    by_cases ha : Native.read ea wa (oa + wa * i) = 0
    · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ite_false]
      split
      · exact hm.trans (Mask.sub_or_left _ _)
      · exact hm
    · have hb : Native.read eb wb (ob + wb * i) ≠ 0 := by omega
      simp only [bne_iff_ne, ne_eq, ha, hb, not_false_eq_true, ite_true]
      exact hm.or
  · simp only [h0, h64, ite_false]
    refine fold_sub _ _ _ (fun i hi m m' hm => ?_) UInt64.and_self
    simp only [List.mem_range'_1] at hi
    have hle := h i (by omega)
    have hk : min (Native.read ea wa (oa + wa * i)) (64 / arity) ≤
        min (Native.read eb wb (ob + wb * i)) (64 / arity) := by omega
    unfold runStep
    rw [← Nat.add_sub_cancel' hk, ← List.range'_append_1, List.foldl_append]
    refine Mask.Submask.trans ?_ (fold_or_mono _ _ _)
    refine fold_sub _ _ _ (fun j _ x y hxy => ?_) hm
    exact Mask.Submask.or hxy

/-! # Loops -/

/-- Invariant rule for a pure `for` loop over a list. -/
theorem forIn_id {α β : Type} {xs : List α} {f : α → β → Id (ForInStep β)}
    (I : List α → β → Prop)
    (step : ∀ pref x suff, xs = pref ++ x :: suff → ∀ b, I pref b →
      match (f x b).run with
      | .yield b' => I (pref ++ [x]) b'
      | .done b' => I xs b')
    {init : β} (h0 : I [] init) : I xs (forIn xs init f).run := by
  suffices ∀ pref suff, xs = pref ++ suff → ∀ init, I pref init → I xs (forIn suff init f).run from
    this [] xs rfl init h0
  intro pref suff
  induction suff generalizing pref with
  | nil => intro h init hI; simpa [h] using hI
  | cons x suff ih =>
    intro h init hI
    have hs := step pref x suff h init hI
    simp only [List.forIn_cons]
    revert hs
    cases f x init with
    | done b' => intro hs; exact hs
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

theorem dividesAt_iff (arity : Nat) (a : ByteArray) (aw ao : Nat) (b : ByteArray) (bw bo : Nat) :
    dividesAt arity a aw ao b bw bo = true ↔
      ∀ i < arity, Native.read a aw (ao + aw * i) ≤ Native.read b bw (bo + bw * i) := by
  unfold dividesAt
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Scan.forIn_find, pure_bind]
  split <;> rename_i heq
  · rename_i r
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hmem := List.mem_of_find?_eq_some hk
    have hp := List.find?_some hk
    simp only [List.mem_range'_1, decide_eq_true_eq] at hmem hp
    simp only [Id.run_pure, Bool.false_eq_true, false_iff, not_forall, Nat.not_le]
    exact ⟨k, by omega, hp⟩
  · have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp heq)
    simp only [Id.run_pure, true_iff]
    intro i hi
    have := hnone i (by simp [List.mem_range'_1]; omega)
    simpa using this

/-- Coordinates of an arena vector. -/
theorem arenaVector_spec (w arity : Nat) (arena : ByteArray) (id : Nat) :
    (arenaVector w arity arena id).size = 4 * arity ∧
      ∀ i < arity, Native.read (arenaVector w arity arena id) 4 (4 * i) =
        Native.read arena w ((id * arity + i) * w) % 2 ^ 32 := by
  unfold arenaVector
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have key := read_foldl_push32 ((List.range' 0 arity).map fun i => Native.read arena w ((id * arity + i) * w))
    (ByteArray.emptyWithCapacity (4 * arity))
  rw [List.foldl_map] at key
  obtain ⟨hs, -, hr⟩ := key
  have he : (ByteArray.emptyWithCapacity (4 * arity)).size = 0 := rfl
  simp only [he, List.length_map, List.length_range', Nat.zero_add] at hs hr
  refine ⟨hs, fun i hi => ?_⟩
  rw [hr i hi]
  simp [hi]

/-! # Lookup -/

/-- Arena identifier `a` divides `b`: every exponent Native.read at width `w` is at most. -/
def Divides (arena : ByteArray) (w arity a b : Nat) : Prop :=
  ∀ i < arity, Native.read arena w ((a * arity + i) * w) ≤ Native.read arena w ((b * arity + i) * w)

/-- `k` reports the first `l < count` satisfying `P`, plus one, or `0` for none. -/
def First (P : Nat → Prop) (count k : Nat) : Prop :=
  (k = 0 ∧ ∀ l < count, ¬ P l) ∨ (0 < k ∧ k ≤ count ∧ P (k - 1) ∧ ∀ l < k - 1, ¬ P l)

/-! # Reducer lookup -/

theorem vector_read {w arity : Nat} (hw : w ≤ 4) (arena : ByteArray) (id : Nat) {i : Nat}
    (hi : i < arity) :
    Native.read (arenaVector w arity arena id) 4 (4 * i) = Native.read arena w ((id * arity + i) * w) := by
  rw [(arenaVector_spec w arity arena id).2 i hi, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (read_lt _ _ _)
    (Nat.pow_le_pow_right (by omega) hw |>.trans (by norm_num))

/-- The packed leads and their divisor masks after the first `p` leads, the
masks as little-endian u64 words. -/
def Packed (arity w : Nat) (arena leads : ByteArray) (p : Nat) (vectors masks : ByteArray) : Prop :=
  vectors.size = 4 * arity * p ∧ masks.size = 8 * p ∧ ∀ k < p,
    (Native.read masks 8 (8 * k)).toUInt64 =
      divmask arity 4 (arenaVector w arity arena (Native.read leads 4 (4 * k))) 0 ∧
    ∀ i < arity, Native.read vectors 4 (4 * arity * k + 4 * i) =
      Native.read (arenaVector w arity arena (Native.read leads 4 (4 * k))) 4 (4 * i)

theorem Packed.push {arity w : Nat} {arena leads : ByteArray} {p : Nat} {vectors masks : ByteArray}
    (h : Packed arity w arena leads p vectors masks) :
    Packed arity w arena leads (p + 1)
      (vectors ++ arenaVector w arity arena (Native.read leads 4 (4 * p)))
      (pushValue 8 masks
        (divmask arity 4 (arenaVector w arity arena (Native.read leads 4 (4 * p))) 0).toNat) := by
  obtain ⟨hs, hm, hk⟩ := h
  have hv := (arenaVector_spec w arity arena (Native.read leads 4 (4 * p))).1
  rw [Ordered.pushValue_eq]
  refine ⟨by simp [ByteArray.size_append, hs, hv]; ring, by simp [hm]; ring, fun k hk' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
  · obtain ⟨h1, h2⟩ := hk k hk'
    refine ⟨by rw [MatrixBytes.read_push_lt _ _ _ _ _ (by rw [hm]; omega)]; exact h1, fun i hi => ?_⟩
    rw [read_append_lt _ _ (by rw [hs]; nlinarith), h2 i hi]
  · refine ⟨?_, fun i hi => ?_⟩
    · rw [show 8 * k = masks.size by omega, MatrixBytes.read_push_self,
        Nat.mod_eq_of_lt (by have := UInt64.toNat_lt_size (divmask arity 4
          (arenaVector w arity arena (Native.read leads 4 (4 * k))) 0); simpa using this)]
      simp
    · rw [show 4 * arity * k + 4 * i = vectors.size + 4 * i by rw [hs], read_append_right]

/-- Lead `a` of `A` (exponents of width `wa`) divides query `b` of `B`. -/
def DividesIn (A : ByteArray) (wa : Nat) (B : ByteArray) (wb arity a b : Nat) : Prop :=
  ∀ i < arity, Native.read A wa ((a * arity + i) * wa) ≤ Native.read B wb ((b * arity + i) * wb)

theorem dividesIn_vec {wa wb arity : Nat} (ha : wa ≤ 4) (hb : wb ≤ 4) (A B : ByteArray) (a b : Nat) :
    DividesIn A wa B wb arity a b ↔ ∀ i < arity, Native.read (arenaVector wa arity A a) 4 (0 + 4 * i) ≤
      Native.read (arenaVector wb arity B b) 4 (0 + 4 * i) := by
  simp only [Nat.zero_add]
  exact ⟨fun h i hi => by rw [vector_read ha _ _ hi, vector_read hb _ _ hi]; exact h i hi,
    fun h i hi => by have := h i hi; rwa [vector_read ha _ _ hi, vector_read hb _ _ hi] at this⟩

/-- A lead table built from `leads` holds them, one vector and one mask per lead
of `arena`, and every lead names a monomial of `arena`. -/
theorem leadTableCore_spec {width : UInt8} {arity : Nat} {arena leads : ByteArray}
    {t : LeadTable} (h : leadTableCore width arity arena leads = some t) :
    t.ids = leads ∧ width.toNat ≤ 4 ∧ 0 < width.toNat ∧
      Packed arity width.toNat arena leads (leads.size / 4) t.vectors t.masks ∧
      (0 < arity → ∀ k < leads.size / 4,
        Native.read leads 4 (4 * k) < arena.size / (arity * width.toNat)) := by
  unfold leadTableCore at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · simp at h
  rename_i hg
  have hw : width.toNat ≤ 4 ∧ 0 < width.toNat := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      not_or, not_and, Decidable.not_not] at hg
    omega
  rw [Id.run_bind] at h
  generalize hr1 : Id.run (forIn (m := Id) (List.range' 0 (leads.size / 4))
    ((none : Option (Option LeadTable)), (∅ : ByteArray), (∅ : ByteArray)) _) = r1 at h
  have inv1 : (r1.1 = none ∧
      Packed arity width.toNat arena leads (List.range' 0 (leads.size / 4)).length r1.2.1 r1.2.2 ∧
      (0 < arity → ∀ k < (List.range' 0 (leads.size / 4)).length,
        Native.read leads 4 (4 * k) < arena.size / (arity * width.toNat))) ∨
      ((List.range' 0 (leads.size / 4)) = List.range' 0 (leads.size / 4) ∧ r1.1 = some none) := by
    rw [← hr1]
    refine forIn_id (fun pref (b : Option (Option LeadTable) × ByteArray × ByteArray) =>
      (b.1 = none ∧ Packed arity width.toNat arena leads pref.length b.2.1 b.2.2 ∧
        (0 < arity → ∀ k < pref.length,
          Native.read leads 4 (4 * k) < arena.size / (arity * width.toNat))) ∨
      (pref = List.range' 0 (leads.size / 4) ∧ b.1 = some none)) ?_ ?_
    · intro pref x suff hxs b hb
      rcases hb with ⟨-, hb, hid⟩ | ⟨hp, -⟩
      swap
      · rw [hp] at hxs
        have := congrArg List.length hxs
        simp at this
      obtain ⟨rfl, hlt⟩ := range_split hxs
      by_cases hc : (decide (arity > 0) &&
          decide (Native.read leads 4 (4 * pref.length) ≥ arena.size / (arity * width.toNat))) = true
      · simp only [hc, ite_true, Id.run_pure]
        simp
      · simp only [hc, Bool.false_eq_true, ite_false, Id.run_pure]
        have := hb.push
        simp only [List.length_append, List.length_singleton]
        refine .inl ⟨trivial, this, fun ha k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hid ha k hk
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at hc
          exact hc ha
    · exact .inl ⟨rfl, ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  rw [List.length_range'] at inv1
  rcases inv1 with ⟨hr1n, hpk, hid⟩ | ⟨-, hr1n⟩
  swap
  · rw [hr1n] at h
    simp at h
  simp only [hr1n, Id.run_pure, Option.some.injEq] at h
  subst h
  exact ⟨rfl, hw.1, hw.2, hpk, hid⟩

/-- `reducersOnCore` reports, per query, the first lead of the table dividing
it: for a table of the leads of `A`, divisibility of the lead in `A` into the
query in `arena`. -/
theorem reducersOnCore_spec {width : UInt8} {arity : Nat} {arena : ByteArray} {t : LeadTable}
    {leads queries out : ByteArray} {work : Nat} {A : ByteArray} {wa : Nat} (hwa : wa ≤ 4)
    (hpk : Packed arity wa A leads (leads.size / 4) t.vectors t.masks)
    (h : reducersOnCore width arity arena t leads queries = some (out, work)) :
    out.size = 4 * (queries.size / 4) ∧ ∀ j < queries.size / 4,
      First (fun l => DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * l))
        (Native.read queries 4 (4 * j))) (leads.size / 4) (Native.read out 4 (4 * j)) := by
  unfold reducersOnCore at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · simp at h
  rename_i hg
  have hw : width.toNat ≤ 4 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      not_or, not_and, Decidable.not_not] at hg
    omega
  rw [Id.run_bind] at h
  generalize hr2 : Id.run (forIn (m := Id) (List.range' 0 (queries.size / 4))
    ((none : Option (Option (ByteArray × Nat))), (∅ : ByteArray), (0 : Nat)) _) = r2 at h
  have inv2 : (r2.1 = none ∧ r2.2.1.size = 4 * (List.range' 0 (queries.size / 4)).length ∧
      ∀ j < (List.range' 0 (queries.size / 4)).length,
        First (fun l => DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * l))
          (Native.read queries 4 (4 * j))) (leads.size / 4) (Native.read r2.2.1 4 (4 * j))) ∨
      (List.range' 0 (queries.size / 4) = List.range' 0 (queries.size / 4) ∧ r2.1 = some none) := by
    rw [← hr2]
    refine forIn_id (fun pref (b : Option (Option (ByteArray × Nat)) × ByteArray × Nat) =>
      (b.1 = none ∧ b.2.1.size = 4 * pref.length ∧ ∀ j < pref.length,
        First (fun l => DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * l))
          (Native.read queries 4 (4 * j))) (leads.size / 4) (Native.read b.2.1 4 (4 * j))) ∨
      (pref = List.range' 0 (queries.size / 4) ∧ b.1 = some none)) ?_ ?_
    · intro pref x suff hxs b hb
      rcases hb with ⟨-, hsz, hb⟩ | ⟨hp, -⟩
      swap
      · rw [hp] at hxs
        have := congrArg List.length hxs
        simp at this
      obtain ⟨rfl, hlt⟩ := range_split hxs
      by_cases hc : (decide (arity > 0) &&
          decide (Native.read queries 4 (4 * pref.length) ≥ arena.size / (arity * width.toNat))) = true
      · simp only [hc, ite_true, Id.run_pure]
        simp
      · simp only [hc, Bool.false_eq_true, ite_false]
        rw [Id.run_bind]
        generalize hr3 : Id.run (forIn (m := Id) (List.range' 0 (leads.size / 4))
          ((b.2.2 + arity + 1 : Nat), (0 : Nat)) _) = r3
        have inv3 : (r3.2 = 0 ∧ ∀ l < (List.range' 0 (leads.size / 4)).length, ¬ DividesIn A wa arena
              width.toNat arity (Native.read leads 4 (4 * l)) (Native.read queries 4 (4 * pref.length))) ∨
            (List.range' 0 (leads.size / 4) = List.range' 0 (leads.size / 4) ∧
              First (fun l => DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * l))
                (Native.read queries 4 (4 * pref.length))) (leads.size / 4) r3.2) := by
          rw [← hr3]
          refine forIn_id
            (fun pref' (c : Nat × Nat) =>
              (c.2 = 0 ∧ ∀ l < pref'.length, ¬ DividesIn A wa arena width.toNat arity
                (Native.read leads 4 (4 * l)) (Native.read queries 4 (4 * pref.length))) ∨
              (pref' = List.range' 0 (leads.size / 4) ∧ First (fun l => DividesIn A wa arena
                width.toNat arity (Native.read leads 4 (4 * l)) (Native.read queries 4 (4 * pref.length)))
                (leads.size / 4) c.2)) ?_
              (.inl ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero _)⟩)
          intro pref' x' suff' hxs' c hc'
          rcases hc' with ⟨hc0, hcn⟩ | ⟨hp, -⟩
          swap
          · rw [hp] at hxs'
            have := congrArg List.length hxs'
            simp at this
          obtain ⟨rfl, hlt'⟩ := range_split hxs'
          have hP := dividesIn_vec hwa hw A arena (Native.read leads 4 (4 * pref'.length))
            (Native.read queries 4 (4 * pref.length)) (arity := arity)
          obtain ⟨hm1, hm2⟩ := hpk.2.2 pref'.length hlt'
          have hdiv := dividesAt_iff arity t.vectors 4 (4 * arity * pref'.length)
            (arenaVector width.toNat arity arena (Native.read queries 4 (4 * pref.length))) 4 0
          have hiff : dividesAt arity t.vectors 4 (4 * arity * pref'.length)
              (arenaVector width.toNat arity arena (Native.read queries 4 (4 * pref.length))) 4 0 = true ↔
              DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * pref'.length))
                (Native.read queries 4 (4 * pref.length)) := by
            rw [hdiv, hP]
            refine forall_congr' fun i => imp_congr_right fun hi => ?_
            rw [hm2 i hi, Nat.zero_add]
          have hmask : DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * pref'.length))
              (Native.read queries 4 (4 * pref.length)) →
              ((Native.read t.masks 8 (8 * pref'.length)).toUInt64 &&& divmask arity 4
                (arenaVector width.toNat arity arena (Native.read queries 4 (4 * pref.length))) 0 ==
                (Native.read t.masks 8 (8 * pref'.length)).toUInt64) = true := by
            intro hd
            rw [hm1, divmask_sub ((hP.mp hd))]
            exact beq_self_eq_true _
          by_cases c1 : ((Native.read t.masks 8 (8 * pref'.length)).toUInt64 &&& divmask arity 4
              (arenaVector width.toNat arity arena (Native.read queries 4 (4 * pref.length))) 0 ==
              (Native.read t.masks 8 (8 * pref'.length)).toUInt64) = true
          · by_cases c2 : dividesAt arity t.vectors 4 (4 * arity * pref'.length)
                (arenaVector width.toNat arity arena (Native.read queries 4 (4 * pref.length))) 4 0 = true
            · simp only [c1, c2, ite_true, Id.run_pure]
              refine .inr ⟨trivial, .inr ⟨by omega, by simp at hlt' ⊢; omega, ?_, ?_⟩⟩
              · simpa using hiff.mp c2
              · simpa using hcn
            · simp only [c1, c2, ite_true, Bool.false_eq_true, ite_false, Id.run_pure]
              refine .inl ⟨hc0, fun l hl => ?_⟩
              simp only [List.length_append, List.length_singleton] at hl
              rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
              · exact hcn l hl
              · exact fun hd => c2 (hiff.mpr hd)
          · simp only [c1, Bool.false_eq_true, ite_false, Id.run_pure]
            refine .inl ⟨hc0, fun l hl => ?_⟩
            simp only [List.length_append, List.length_singleton] at hl
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
            · exact hcn l hl
            · exact fun hd => c1 (hmask hd)
        have hF : First (fun l => DividesIn A wa arena width.toNat arity (Native.read leads 4 (4 * l))
            (Native.read queries 4 (4 * pref.length))) (leads.size / 4) r3.2 := by
          rcases inv3 with ⟨h0, hn⟩ | ⟨-, hf⟩
          · simp only [List.length_range'] at hn
            exact .inl ⟨h0, hn⟩
          · exact hf
        have hle : r3.2 < 2 ^ 32 := by
          have hnl : leads.size / 4 ≤ 16777216 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
            omega
          rcases hF with ⟨h0, -⟩ | ⟨-, h1, -⟩ <;> omega
        simp only [Id.run_pure]
        refine .inl ⟨trivial, by simp [hsz]; ring, fun j hj => ?_⟩
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [read_push32_lt _ _ (by omega)]
          exact hb j hj
        · have := read_push32_self b.2.1 r3.2
          rw [hsz, Nat.mod_eq_of_lt hle] at this
          rw [this]
          exact hF
    · exact .inl ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  rw [List.length_range'] at inv2
  rcases inv2 with ⟨hr2n, hsz, hf⟩ | ⟨-, hr2n⟩
  · rw [hr2n] at h
    simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hsz, hf⟩
  · rw [hr2n] at h
    simp at h

/-- `leadTableCore` accepts valid geometry, at most `2^24` aligned leads and
leads inside the arena. -/
theorem leadTableCore_some {width : UInt8} {arity : Nat} {arena leads : ByteArray}
    (hw : width.toNat = 1 ∨ width.toNat = 2 ∨ width.toNat = 4)
    (ha : arena.size % (arity * width.toNat) = 0) (hl : leads.size % 4 = 0)
    (hs : leads.size ≤ 4 * 16777216)
    (hid : 0 < arity → ∀ k < leads.size / 4,
      Native.read leads 4 (4 * k) < arena.size / (arity * width.toNat)) :
    ∃ t, leadTableCore width arity arena leads = some t := by
  unfold leadTableCore
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  split
  · rename_i hg
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hg
    omega
  rw [Id.run_bind]
  generalize hr1 : Id.run (forIn (m := Id) (List.range' 0 (leads.size / 4))
    ((none : Option (Option LeadTable)), (∅ : ByteArray), (∅ : ByteArray)) _) = r1
  have inv1 : r1.1 = none := by
    rw [← hr1]
    refine forIn_id (fun _ (b : Option (Option LeadTable) × ByteArray × ByteArray) => b.1 = none)
      ?_ rfl
    intro pref x suff hxs b _
    obtain ⟨rfl, hlt⟩ := range_split hxs
    have hc : (decide (arity > 0) &&
        decide (Native.read leads 4 (4 * pref.length) ≥ arena.size / (arity * width.toNat))) =
        false := by
      by_cases h0 : 0 < arity
      · have := hid h0 _ hlt
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      · simp [h0]
    simp only [hc, Bool.false_eq_true, ite_false, Id.run_pure]
  simp only [inv1, Id.run_pure]
  exact ⟨_, rfl⟩

/-- `reducersOnCore` accepts valid geometry, at most `2^24` aligned leads and
queries, a table of the leads and queries inside the arena. -/
theorem reducersOnCore_some {width : UInt8} {arity : Nat} {arena : ByteArray} {t : LeadTable}
    {leads queries : ByteArray}
    (hw : width.toNat = 1 ∨ width.toNat = 2 ∨ width.toNat = 4)
    (ha : arena.size % (arity * width.toNat) = 0) (hl : leads.size % 4 = 0)
    (hq : queries.size % 4 = 0) (hls : leads.size ≤ 4 * 16777216)
    (hqs : queries.size ≤ 4 * 16777216) (hids : t.ids = leads)
    (hv : t.vectors.size = 4 * arity * (leads.size / 4)) (hm : t.masks.size = 8 * (leads.size / 4))
    (hid : 0 < arity → ∀ j < queries.size / 4,
      Native.read queries 4 (4 * j) < arena.size / (arity * width.toNat)) :
    ∃ r, reducersOnCore width arity arena t leads queries = some r := by
  unfold reducersOnCore
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  split
  · rename_i hg
    subst hids
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      not_true_eq_false] at hg
    simp only [hv, hm, not_true_eq_false, or_false] at hg
    omega
  rw [Id.run_bind]
  generalize hr2 : Id.run (forIn (m := Id) (List.range' 0 (queries.size / 4))
    ((none : Option (Option (ByteArray × Nat))), (∅ : ByteArray), (0 : Nat)) _) = r2
  have inv2 : r2.1 = none := by
    rw [← hr2]
    refine forIn_id (fun _ (b : Option (Option (ByteArray × Nat)) × ByteArray × Nat) =>
      b.1 = none) ?_ rfl
    intro pref x suff hxs b _
    obtain ⟨rfl, hlt⟩ := range_split hxs
    have hc : (decide (arity > 0) &&
        decide (Native.read queries 4 (4 * pref.length) ≥ arena.size / (arity * width.toNat))) =
        false := by
      by_cases h0 : 0 < arity
      · have := hid h0 _ hlt
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      · simp [h0]
    simp only [hc, Bool.false_eq_true, ite_false]
    rw [Id.run_bind]
    simp only [Id.run_pure]
  simp only [inv2, Id.run_pure]
  exact ⟨_, rfl⟩

/-- The order in which `Reducers.build` prefers elements: lexicographic in rank,
number of terms, and index. -/
def key (state : Hex.Groebner.Signature.State) (k : Nat) : Nat ×ₗ Nat ×ₗ Nat :=
  toLex (state.rank[k]!, toLex (state.basis[k]!.polynomial.size, k))

theorem key_rank {state : Hex.Groebner.Signature.State} {a b : Nat}
    (h : key state a ≤ key state b) : state.rank[a]! ≤ state.rank[b]! := by
  simp only [key, Prod.Lex.toLex_le_toLex] at h
  omega

/-- Leading monomials are u32 identifiers. -/
theorem leadingAt_lt (state : Hex.Groebner.Signature.State) (k : Nat) :
    state.leadingAt k < 2 ^ 32 := by
  unfold Hex.Groebner.Signature.State.leadingAt Hex.Groebner.Polynomial.monomial
  rw [read_toNat]
  exact read_lt _ _ _

/-- `s'` differs from `s` at most in `statistics.work` and `statistics.allocatedBytes`. -/
def Charged (s s' : Workspace) : Prop :=
  s' = { s with
    statistics := { s.statistics with
      work := s'.statistics.work
      allocatedBytes := s'.statistics.allocatedBytes } }

theorem Charged.table {s s' : Workspace} (h : Charged s s') : s'.table = s.table := by
  rw [h]

theorem Charged.support {s s' : Workspace} (h : Charged s s') : s'.support = s.support := by
  rw [h]

/-- The table of preferred elements after the first `p` elements: each entry is
`key`-least among the first `p` elements with its leading monomial. -/
def Best (state : Hex.Groebner.Signature.State) (p : Nat) (best : Std.HashMap Nat Nat) : Prop :=
  (∀ lead d, best[lead]? = some d → d < p ∧ state.leadingAt d = lead ∧
    ∀ e < p, state.leadingAt e = lead → key state d ≤ key state e) ∧
  ∀ e < p, ∃ d, best[state.leadingAt e]? = some d

private theorem before_iff {state : Hex.Groebner.Signature.State} {a b : Nat} :
    Hex.Groebner.Signature.Reducers.before state a b = true ↔ key state a < key state b := by
  unfold Hex.Groebner.Signature.Reducers.before
  simp only [key, Prod.Lex.toLex_lt_toLex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]

theorem Best.insert {state : Hex.Groebner.Signature.State} {p : Nat} {best : Std.HashMap Nat Nat}
    (h : Best state p best)
    (hp : ∀ e < p, state.leadingAt e = state.leadingAt p → key state p ≤ key state e) :
    Best state (p + 1) (best.insert (state.leadingAt p) p) := by
  obtain ⟨hA, hB⟩ := h
  refine ⟨fun lead d hd => ?_, fun e he => ?_⟩
  · rw [Std.HashMap.getElem?_insert] at hd
    split at hd
    · rename_i heq
      simp only [beq_iff_eq] at heq
      cases hd
      refine ⟨by omega, heq, fun e he hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hp e he (hl.trans heq.symm)
      · exact le_rfl
    · rename_i heq
      simp only [beq_iff_eq] at heq
      obtain ⟨hd, hl, hm⟩ := hA lead d hd
      refine ⟨by omega, hl, fun e he hle => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hm e he hle
      · exact absurd hle heq
  · by_cases heq : state.leadingAt p = state.leadingAt e
    · exact ⟨p, by simp [heq]⟩
    · have he' : e < p := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact he
        · exact absurd rfl heq
      obtain ⟨d, hd⟩ := hB e he'
      refine ⟨d, ?_⟩
      rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using heq)]
      exact hd

private theorem Best.step {state : Hex.Groebner.Signature.State} {p : Nat} {best : Std.HashMap Nat Nat}
    (h : Best state p best) :
    Best state (p + 1) (match best[state.leadingAt p]? with
      | none => best.insert (state.leadingAt p) p
      | some old => if Hex.Groebner.Signature.Reducers.before state p old = true then
          best.insert (state.leadingAt p) p else best) := by
  rcases hp : best[state.leadingAt p]? with _ | old
  · refine h.insert fun e he hl => ?_
    obtain ⟨d, hd⟩ := h.2 e he
    rw [hl, hp] at hd
    cases hd
  · obtain ⟨-, hold, hmin⟩ := h.1 _ old hp
    by_cases hbef : Hex.Groebner.Signature.Reducers.before state p old = true
    · simp only [hbef, ite_true]
      exact h.insert fun e he hl => le_of_lt (lt_of_lt_of_le (before_iff.1 hbef) (hmin e he hl))
    · simp only [hbef, Bool.false_eq_true, ite_false]
      have hle : key state old ≤ key state p := not_lt.1 (fun h' => hbef (before_iff.2 h'))
      obtain ⟨hA, hB⟩ := h
      refine ⟨fun lead d hd => ?_, fun e he => ?_⟩
      · obtain ⟨hd', hl, hm⟩ := hA lead d hd
        refine ⟨by omega, hl, fun e he hle' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact hm e he hle'
        · rw [← hle', hp] at hd
          cases hd
          exact hle
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact hB e he
        · exact ⟨old, hp⟩

private theorem before_asymm (state : Hex.Groebner.Signature.State) (a b : Nat)
    (h : Hex.Groebner.Signature.Reducers.before state a b = true) :
    ¬ Hex.Groebner.Signature.Reducers.before state b a = true := by
  rw [before_iff] at *
  exact not_lt.2 (le_of_lt h)

private theorem not_before_trans (state : Hex.Groebner.Signature.State) (a b c : Nat)
    (h : ¬ Hex.Groebner.Signature.Reducers.before state a b = true)
    (h' : ¬ Hex.Groebner.Signature.Reducers.before state b c = true) :
    ¬ Hex.Groebner.Signature.Reducers.before state a c = true := by
  rw [before_iff, not_lt] at *
  exact le_trans h' h

theorem read_leads (l : List Nat) {k : Nat} (hk : k < l.length) :
    Native.read (l.foldl push32 ByteArray.empty) 4 (4 * k) = l[k]! % 2 ^ 32 := by
  have := (read_foldl_push32 l ByteArray.empty).2.2 k hk
  simpa using this

/-- `Reducers.build` keeps, for every leading monomial, the `key`-least element
with it, lists the kept elements in `key` order, and packs their leading
monomials. -/
theorem build_spec {context : Context} {limits : Limits} {state : Hex.Groebner.Signature.State}
    {s s' : Workspace} {R : Hex.Groebner.Signature.Reducers}
    (h : (Hex.Groebner.Signature.Reducers.build context limits state).run.run s = (.ok R, s')) :
    Charged s s' ∧
    (∀ d ∈ R.elements, d < state.basis.size) ∧
    (∀ e < state.basis.size, ∃ d ∈ R.elements, state.leadingAt d = state.leadingAt e) ∧
    (∀ d ∈ R.elements, ∀ e < state.basis.size,
      state.leadingAt e = state.leadingAt d → key state d ≤ key state e) ∧
    R.elements.toList.Pairwise (fun a b => state.leadingAt a ≠ state.leadingAt b) ∧
    R.elements.toList.Pairwise (fun a b => key state a ≤ key state b) ∧
    R.leads.size = 4 * R.elements.size ∧
    (∀ k < R.elements.size, Native.read R.leads 4 (4 * k) = state.leadingAt R.elements[k]!) ∧
    leadTableCore s.table.width.bytes.toUInt8 context.variables s.table.exponents R.leads =
      some R.table := by
  unfold Hex.Groebner.Signature.Reducers.build at h
  simp only [bind_ok] at h
  obtain ⟨_, s1, hsp, best, s2, hloop, h⟩ := h
  split at h
  · obtain ⟨_, _, h, _⟩ := bind_ok.1 h
    exact (throw_ok.1 h).elim
  simp only [bind_ok] at h
  obtain ⟨_, s3, halloc, ws, s4, hget, hfin⟩ := h
  obtain ⟨rfl, rfl⟩ := get_ok.1 hget
  split at hfin
  rotate_left
  · change (Except.error _, s3) = (Except.ok R, s') at hfin
    cases hfin
  rename_i table hbt
  have htab : leadTableCore s3.table.width.bytes.toUInt8 context.variables s3.table.exponents
      ((((best.toArray.map (·.2)).qsort (Hex.Groebner.Signature.Reducers.before state)).foldl
        (fun b k => Native.Signature.push32 b (state.leadingAt k)) {})) = some table := by
    split at hbt
    · simp only [leadTable, leadTablePortable] at hbt
      split at hbt
      · cases hbt
      · exact hbt
    · exact hbt
  simp only [pure_ok] at hfin
  obtain ⟨rfl, rfl⟩ := hfin
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hloop
  have inv := forIn_inv (fun pref (b : Std.HashMap Nat Nat) t => t = s1 ∧ Best state pref.length b)
    ?_ ⟨rfl, fun lead d hd => by simp at hd, fun e he => absurd he (Nat.not_lt_zero _)⟩ hloop
  swap
  · intro pref x suff hxs b t r t' ⟨rfl, hb⟩ hbody
    obtain ⟨rfl, -⟩ := range_split hxs
    have hb' := hb.step
    split at hbody
    · simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      rename_i heq
      simp only [heq] at hb'
      simpa using hb'
    · split at hbody
      · simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        rename_i old heq hbef
        simp only [heq, hbef, ite_true] at hb'
        simpa using hb'
      · simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        rename_i old heq hbef
        simp only [heq, hbef, Bool.false_eq_true, ite_false] at hb'
        simpa using hb'
  obtain ⟨rfl, hA, hB⟩ := inv
  simp only [List.length_range'] at hA hB
  obtain ⟨-, rfl⟩ := spend_ok.1 hsp
  rw [Normalize.allocate_run] at halloc
  have hframe : Charged s s3 := by
    split at halloc
    · cases halloc
    · split at halloc
      · cases halloc
      · cases halloc
        rfl
  have mem : ∀ d, d ∈ (best.toArray.map (·.2)).qsort
      (Hex.Groebner.Signature.Reducers.before state) ↔ ∃ lead : Nat, best[lead]? = some d := by
    intro d
    simp only [Array.mem_qsort, Array.mem_map, Std.HashMap.mem_toArray_iff_getElem?_eq_some,
      Prod.exists]
    constructor
    · rintro ⟨lead, d', hd', rfl⟩
      exact ⟨lead, hd'⟩
    · rintro ⟨lead, hd⟩
      exact ⟨lead, d, hd, rfl⟩
  refine ⟨hframe, fun d hd => ?_, fun e he => ?_, fun d hd e he hl => ?_, ?_, ?_, ?_, fun k hk => ?_,
    by rw [← hframe.table]; exact htab⟩
  · obtain ⟨lead, hd'⟩ := (mem d).1 hd
    exact (hA lead d hd').1
  · obtain ⟨d, hd⟩ := hB e he
    exact ⟨d, (mem d).2 ⟨_, hd⟩, (hA _ d hd).2.1⟩
  · obtain ⟨lead, hd'⟩ := (mem d).1 hd
    obtain ⟨-, hl', hm⟩ := hA lead d hd'
    exact hm e he (hl.trans hl')
  · have hperm := (Array.qsort_perm (xs := best.toArray.map (·.2))
      (lt := Hex.Groebner.Signature.Reducers.before state) (lo := 0)
      (hi := (best.toArray.map (·.2)).size - 1)).toList
    refine (hperm.pairwise_iff (fun h h' => h (h'.symm))).2 ?_
    rw [Array.toList_map, Std.HashMap.toList_toArray, List.pairwise_map]
    refine best.distinct_keys_toList.imp_of_mem fun {a b} ha hb hab heq => ?_
    have ha' := (hA a.1 a.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 ha)).2.1
    have hb' := (hA b.1 b.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hb)).2.1
    rw [ha', hb'] at heq
    simp [heq] at hab
  · exact (Array.pairwise_qsort (before_asymm state) (not_before_trans state)).imp
      fun h => not_lt.1 (fun h' => h (before_iff.2 h'))
  · generalize (Array.map _ best.toArray).qsort _ = A
    have := (read_foldl_push32 (A.toList.map state.leadingAt) ByteArray.empty).1
    rw [List.foldl_map] at this
    rw [← Array.foldl_toList]
    simpa using this
  · generalize (Array.map _ best.toArray).qsort _ = A at hk ⊢
    have := (read_foldl_push32 (A.toList.map state.leadingAt) ByteArray.empty).2.2 k (by simpa using hk)
    rw [List.foldl_map] at this
    rw [← Array.foldl_toList, ← Nat.mod_eq_of_lt (leadingAt_lt state A[k]!)]
    simpa [hk] using this

/-- `build_spec` in the form `findAll` reads: every element is covered by a
listed one of no larger rank, and the listed elements are by increasing rank. -/
theorem build_rank {context : Context} {limits : Limits} {state : Hex.Groebner.Signature.State}
    {s s' : Workspace} {R : Hex.Groebner.Signature.Reducers}
    (h : (Hex.Groebner.Signature.Reducers.build context limits state).run.run s = (.ok R, s')) :
    (∀ e < state.basis.size, ∃ d ∈ R.elements,
      state.leadingAt d = state.leadingAt e ∧ state.rank[d]! ≤ state.rank[e]!) ∧
    R.elements.toList.Pairwise (fun a b => state.rank[a]! ≤ state.rank[b]!) := by
  obtain ⟨-, -, hcover, hmin, -, hsort, -⟩ := build_spec h
  refine ⟨fun e he => ?_, hsort.imp key_rank⟩
  obtain ⟨d, hd, hl⟩ := hcover e he
  exact ⟨d, hd, hl, key_rank (hmin d hd e he hl.symm)⟩

/-- Divisibility of arena identifiers through the packed exponents is the order of
their Mathlib exponent functions. -/
theorem divides_iff_mono (T : MonomialTable) {n : Nat} (hT : T.arity = n) (a b : Nat) :
    Divides T.exponents T.width.bytes n a b ↔ mono T n a ≤ mono T n b := by
  rw [mono_le_iff]
  subst hT
  simp only [Divides, Mask.exponent_eq_read]

theorem First.congr {P Q : Nat → Prop} {c k : Nat} (h : ∀ l < c, (P l ↔ Q l))
    (hk : First P c k) : First Q c k := by
  rcases hk with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3⟩
  · exact .inl ⟨h0, fun l hl hq => hn l hl ((h l hl).2 hq)⟩
  · exact .inr ⟨h0, h1, (h _ (by omega)).1 h2, fun l hl hq => h3 l (by omega) ((h l (by omega)).2 hq)⟩

/-- Through an extension `T` of `T0`, a lead `a` of `T0` divides `b` of `T`
exactly when its monomial does in `T`. -/
theorem dividesIn_iff_mono {T0 T : MonomialTable} {n : Nat} (hT : T.arity = n) (hx : Extends T0 T)
    {a : Nat} (ha : 0 < n → a < T0.count) (b : Nat) :
    DividesIn T0.exponents T0.width.bytes T.exponents T.width.bytes n a b ↔
      mono T n a ≤ mono T n b := by
  rw [mono_le_iff]
  have h0 : T0.arity = n := hx.arity ▸ hT
  simp only [DividesIn]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have e1 := Mask.exponent_eq_read T0 a i
  have e2 := Mask.exponent_eq_read T b i
  rw [h0] at e1
  rw [hT] at e2
  rw [e1, e2, hx.exponent a (ha (by omega)) i (by omega)]

/-- `findAll` reports, per query, the first position of `R.leads` whose leading
monomial divides it, as the element at that position of `R.elements`, when the
lead table of `R` was built from a table `T0` that `s.table` extends. The result
is meaningful when `R.leads` packs the leading monomials of `R.elements` in
order, as `build_spec` provides. -/
theorem findAll_spec {context : Context} {limits : Limits} {R : Hex.Groebner.Signature.Reducers}
    {queries : ByteArray} {s s' : Workspace} {r : Array (Option Nat)} {T0 : MonomialTable}
    (hT : s.table.arity = context.variables)
    (hT0 : T0.exponents.size = T0.count * context.variables * T0.width.bytes)
    (hx : Extends T0 s.table)
    (htab : leadTableCore T0.width.bytes.toUInt8 context.variables T0.exponents R.leads = some R.table)
    (h : (Hex.Groebner.Signature.Reducers.findAll context limits R queries).run.run s = (.ok r, s')) :
    WorkOnly s s' ∧ r.size = queries.size / 4 ∧ ∀ j < queries.size / 4, ∃ k,
      First (fun l => mono s.table context.variables (Native.read R.leads 4 (4 * l)) ≤
        mono s.table context.variables (Native.read queries 4 (4 * j))) (R.leads.size / 4) k ∧
      r[j]! = if k = 0 then none else some R.elements[k - 1]! := by
  unfold Hex.Groebner.Signature.Reducers.findAll at h
  obtain ⟨found₀, s₁, hfp, h⟩ := bind_ok.1 h
  rw [pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold Hex.Groebner.Signature.Reducers.findPacked at hfp
  simp only [bind_ok, get_ok] at hfp
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := hfp
  generalize hres : (if (limits.nativeRows && decide (0 < context.variables) &&
      decide (context.variables ≤ maxArity)) = true then
      Native.Signature.reducersOn s.table.width.bytes.toUInt8 context.variables s.table.exponents
        R.table R.leads queries
    else reducersOnCore s.table.width.bytes.toUInt8 context.variables s.table.exponents R.table
      R.leads queries) = res at h
  have hcore : ∀ out w, res = some (out, w) → reducersOnCore s.table.width.bytes.toUInt8
      context.variables s.table.exponents R.table R.leads queries = some (out, w) := by
    intro out w hr
    rw [← hres] at hr
    split at hr
    · simp only [Native.Signature.reducersOn, reducersOnPortable] at hr
      split at hr
      · cases hr
      · exact hr
    · exact hr
  rcases res with _ | ⟨found, work⟩
  · exact nomatch h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨_, t, hsp, rfl, rfl⟩ := h
  obtain ⟨-, hw4, hw0, hpk, hid⟩ := leadTableCore_spec htab
  rw [Scan.bytes_toUInt8] at hw4 hw0 hpk hid
  obtain ⟨hsz, hf⟩ := reducersOnCore_spec hw4 hpk (hcore found work rfl)
  refine ⟨(spend_workOnly hsp).1, by simp, fun j hj => ⟨Native.read found 4 (4 * j), ?_, ?_⟩⟩
  · have := hf j hj
    rw [Scan.bytes_toUInt8] at this
    refine First.congr (fun l hl => dividesIn_iff_mono hT hx (fun hn => ?_) _) this
    have := hid hn l hl
    rwa [hT0, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos hn hw0)] at this
  · simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_range, hj, ite_true, Option.map_some, Option.getD_some,
      Hex.Groebner.Signature.Reducers.entry]
    rw [read_toNat]
    simp only [Width.bytes, Nat.mul_comm j 4, beq_iff_eq]

/-- `r` is an element of least rank among those whose leading monomial divides
`q`, or `none` when no element's does. -/
def Least (state : Hex.Groebner.Signature.State) (T : MonomialTable) (n q : Nat) :
    Option Nat → Prop
  | some d => d < state.basis.size ∧ mono T n (state.leadingAt d) ≤ mono T n q ∧
      ∀ e < state.basis.size, mono T n (state.leadingAt e) ≤ mono T n q →
        state.rank[d]! ≤ state.rank[e]!
  | none => ∀ e < state.basis.size, ¬ mono T n (state.leadingAt e) ≤ mono T n q

/-- The first listed element whose leading monomial divides `q` has least rank. -/
theorem least_of_first {state : Hex.Groebner.Signature.State} {T : MonomialTable} {n q : Nat}
    {R : Hex.Groebner.Signature.Reducers}
    (hmem : ∀ d ∈ R.elements, d < state.basis.size)
    (hcover : ∀ e < state.basis.size, ∃ d ∈ R.elements,
      state.leadingAt d = state.leadingAt e ∧ state.rank[d]! ≤ state.rank[e]!)
    (hsort : R.elements.toList.Pairwise (fun a b => state.rank[a]! ≤ state.rank[b]!))
    (hsize : R.leads.size = 4 * R.elements.size)
    (hread : ∀ k < R.elements.size, Native.read R.leads 4 (4 * k) = state.leadingAt R.elements[k]!)
    {k : Nat}
    (hk : First (fun l => mono T n (Native.read R.leads 4 (4 * l)) ≤ mono T n q) (R.leads.size / 4) k) :
    Least state T n q (if k = 0 then none else some R.elements[k - 1]!) := by
  have hn : R.leads.size / 4 = R.elements.size := by omega
  rw [hn] at hk
  -- Every element is covered by a listed one at some position.
  have pos : ∀ e < state.basis.size, ∃ l < R.elements.size,
      state.leadingAt R.elements[l]! = state.leadingAt e ∧
        state.rank[R.elements[l]!]! ≤ state.rank[e]! := by
    intro e he
    obtain ⟨d, hd, hl, hr⟩ := hcover e he
    obtain ⟨l, hl', rfl⟩ := Array.mem_iff_getElem.mp hd
    exact ⟨l, hl', by rw [getElem!_pos R.elements l hl']; exact hl,
      by rw [getElem!_pos R.elements l hl']; exact hr⟩
  rcases hk with ⟨rfl, hno⟩ | ⟨hk0, hkn, hP, hfirst⟩
  · simp only [ite_true, Least]
    intro e he hdiv
    obtain ⟨l, hl, hle, -⟩ := pos e he
    exact hno l hl (by dsimp only; rw [hread l hl, hle]; exact hdiv)
  · simp only [show k ≠ 0 by omega, ite_false, Least]
    have hk1 : k - 1 < R.elements.size := by omega
    rw [hread _ hk1] at hP
    refine ⟨hmem _ (by rw [getElem!_pos R.elements _ hk1]; exact Array.getElem_mem hk1), hP,
      fun e he hdiv => ?_⟩
    obtain ⟨l, hl, hle, hr⟩ := pos e he
    have hge : k - 1 ≤ l := by
      by_contra hlt
      exact hfirst l (by omega) (by dsimp only; rw [hread l hl, hle]; exact hdiv)
    refine le_trans ?_ hr
    rcases hge.lt_or_eq with hlt | rfl
    · have := List.pairwise_iff_getElem.mp hsort (k - 1) l (by simpa using hk1) (by simpa using hl) hlt
      have e1 : R.elements[k - 1]! = R.elements[k - 1] := getElem!_pos R.elements (k - 1) hk1
      have e2 : R.elements[l]! = R.elements[l] := getElem!_pos R.elements l hl
      rw [e1, e2]
      simpa using this
    · exact le_rfl


/-- The lookup of `prepare`'s 1-singular test and of symbolic preprocessing:
for reducers built from `state` and every query monomial, `findAll` returns an
element of least rank among those whose leading monomial divides it. -/
theorem findAll_least {context : Context} {limits limits₀ : Limits}
    {state : Hex.Groebner.Signature.State}
    {R : Hex.Groebner.Signature.Reducers} {queries : ByteArray} {s₀ s₁ s s' : Workspace}
    {r : Array (Option Nat)}
    (hb : (Hex.Groebner.Signature.Reducers.build context limits₀ state).run.run s₀ = (.ok R, s₁))
    (hT : s.table.arity = context.variables)
    (hT0 : s₀.table.exponents.size = s₀.table.count * context.variables * s₀.table.width.bytes)
    (hx : Extends s₀.table s.table)
    (h : (Hex.Groebner.Signature.Reducers.findAll context limits R queries).run.run s = (.ok r, s')) :
    WorkOnly s s' ∧ r.size = queries.size / 4 ∧ ∀ j < queries.size / 4,
      Least state s.table context.variables (Native.read queries 4 (4 * j)) r[j]! := by
  obtain ⟨-, hmem, -, -, -, -, hsize, hread, htab⟩ := build_spec hb
  obtain ⟨hcover, hsort⟩ := build_rank hb
  obtain ⟨ht, hr, hf⟩ := findAll_spec hT hT0 hx htab h
  refine ⟨ht, hr, fun j hj => ?_⟩
  obtain ⟨k, hk, hrj⟩ := hf j hj
  rw [hrj]
  exact least_of_first hmem hcover hsort hsize hread hk

/-- `prepare`'s batch lookup of a wave of support monomials: `findAll` on the
packed wave returns, for each monomial, an element of least rank among those
whose leading monomial divides it. -/
theorem findAll_wave {context : Context} {limits limits₀ : Limits}
    {state : Hex.Groebner.Signature.State}
    {R : Hex.Groebner.Signature.Reducers} {wave : Array Nat} {s₀ s₁ s s' : Workspace}
    {r : Array (Option Nat)}
    (hb : (Hex.Groebner.Signature.Reducers.build context limits₀ state).run.run s₀ = (.ok R, s₁))
    (hT : s.table.arity = context.variables)
    (hT0 : s₀.table.exponents.size = s₀.table.count * context.variables * s₀.table.width.bytes)
    (hx : Extends s₀.table s.table) (hw : ∀ j < wave.size, wave[j]! < 2 ^ 32)
    (h : (Hex.Groebner.Signature.Reducers.findAll context limits R
      (wave.foldl push32 {})).run.run s = (.ok r, s')) :
    WorkOnly s s' ∧ r.size = wave.size ∧ ∀ j < wave.size,
      Least state s.table context.variables wave[j]! r[j]! := by
  obtain ⟨ht, hr, hl⟩ := findAll_least hb hT hT0 hx h
  have hp := read_foldl_push32 wave.toList ByteArray.empty
  rw [Array.foldl_toList] at hp
  obtain ⟨hsz, -, hread⟩ := hp
  have hsz' : (wave.foldl push32 {}).size / 4 = wave.size := by
    change (wave.foldl push32 ByteArray.empty).size / 4 = _
    rw [hsz]
    simp
  rw [hsz'] at hr hl
  refine ⟨ht, hr, fun j hj => ?_⟩
  have := hl j hj
  have e : Native.read (wave.foldl push32 {}) 4 (4 * j) = wave[j]! := by
    have := hread j (by simpa using hj)
    simp only [ByteArray.size_empty, Nat.zero_add, Array.getElem!_toList] at this
    change Native.read (wave.foldl push32 ByteArray.empty) 4 (4 * j) = _
    rw [this, Nat.mod_eq_of_lt (hw j hj)]
  rwa [e] at this

/-- `prepare`'s batch lookup through the packed result: `findPacked` on the
packed wave names, for each monomial, an element of least rank among those whose
leading monomial divides it (`Reducers.entry`). -/
theorem findPacked_wave {context : Context} {limits limits₀ : Limits}
    {state : Hex.Groebner.Signature.State}
    {R : Hex.Groebner.Signature.Reducers} {wave : Array Nat} {s₀ s₁ s s' : Workspace}
    {found : ByteArray}
    (hb : (Hex.Groebner.Signature.Reducers.build context limits₀ state).run.run s₀ = (.ok R, s₁))
    (hT : s.table.arity = context.variables)
    (hT0 : s₀.table.exponents.size = s₀.table.count * context.variables * s₀.table.width.bytes)
    (hx : Extends s₀.table s.table) (hw : ∀ j < wave.size, wave[j]! < 2 ^ 32)
    (h : (Hex.Groebner.Signature.Reducers.findPacked context limits R
      (wave.foldl push32 {})).run.run s = (.ok found, s')) :
    WorkOnly s s' ∧ ∀ j < wave.size,
      Least state s.table context.variables wave[j]! (R.entry found j) := by
  have hall : (Hex.Groebner.Signature.Reducers.findAll context limits R
      (wave.foldl push32 {})).run.run s =
        (.ok ((Array.range ((wave.foldl push32 {}).size / 4)).map (R.entry found)), s') := by
    unfold Hex.Groebner.Signature.Reducers.findAll
    exact bind_ok.2 ⟨found, s', h, pure_ok.2 ⟨rfl, rfl⟩⟩
  obtain ⟨ht, hr, hl⟩ := findAll_wave hb hT hT0 hx hw hall
  refine ⟨ht, fun j hj => ?_⟩
  have := hl j hj
  have hj' : j < ((Array.range ((wave.foldl push32 {}).size / 4)).map (R.entry found)).size := by
    rw [hr]; exact hj
  rwa [getElem!_pos ((Array.range ((wave.foldl push32 {}).size / 4)).map (R.entry found)) j hj',
    Array.getElem_map, Array.getElem_range] at this

/-- `Reducers.find` returns an element of least rank among those whose leading
monomial divides `monomial`, or `none` when no element's does. -/
theorem find_least {context : Context} {limits limits₀ : Limits}
    {state : Hex.Groebner.Signature.State}
    {R : Hex.Groebner.Signature.Reducers} {monomial : Nat} {s₀ s₁ s s' : Workspace}
    {r : Option Nat}
    (hb : (Hex.Groebner.Signature.Reducers.build context limits₀ state).run.run s₀ = (.ok R, s₁))
    (hT : s.table.arity = context.variables)
    (hT0 : s₀.table.exponents.size = s₀.table.count * context.variables * s₀.table.width.bytes)
    (hx : Extends s₀.table s.table) (hm : monomial < 2 ^ 32)
    (h : (Hex.Groebner.Signature.Reducers.find context limits R monomial).run.run s = (.ok r, s')) :
    WorkOnly s s' ∧ Least state s.table context.variables monomial r := by
  unfold Hex.Groebner.Signature.Reducers.find at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨a, t, hall, rfl, rfl⟩ := h
  obtain ⟨ht, hsz, hl⟩ := findAll_least hb hT hT0 hx hall
  refine ⟨ht, ?_⟩
  have := hl 0 (by simp)
  have e : Native.read (push32 ∅ monomial) 4 0 = monomial := by
    have := read_push32_self (∅ : ByteArray) monomial
    rw [Nat.mod_eq_of_lt hm] at this
    exact this
  rw [Nat.mul_zero, e] at this
  exact this

/-- info: 'HexGroebnerTheory.Refines.Signature.Lookup.divmask_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divmask_sub

/--
info: 'HexGroebnerTheory.Refines.Signature.Lookup.leadTableCore_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms leadTableCore_spec

/--
info: 'HexGroebnerTheory.Refines.Signature.Lookup.reducersOnCore_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms reducersOnCore_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.Lookup.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.Lookup.findAll_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms findAll_least

/-- info: 'HexGroebnerTheory.Refines.Signature.Lookup.findAll_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms findAll_wave

/-- info: 'HexGroebnerTheory.Refines.Signature.Lookup.find_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_least

end Lookup

end HexGroebnerTheory.Refines.Signature
