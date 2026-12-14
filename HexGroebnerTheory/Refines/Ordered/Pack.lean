/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Band
public import HexGroebnerTheory.Refines.MatrixBytes

@[expose] public section

/-! Packed pivots built by ordered elimination: appended scalars, scaled rows,
and the installation of a pivot in the pivot table. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

theorem toUInt8_ofNat (n : Nat) : n.toUInt8 = UInt8.ofNat n := rfl

theorem push_digits (v : Nat) (n a : Nat) (out : ByteArray) :
    (List.range' a n).foldl (fun out b => out.push (UInt8.ofNat (v / 256 ^ b))) out =
      Gather.push n out (v / 256 ^ a) := by
  induction n generalizing a out with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    simp only [Gather.push, toUInt8_ofNat, Nat.div_div_eq_div_mul, pow_succ]

theorem pushValue_eq (w : Nat) (bytes : ByteArray) (v : Nat) :
    Signature.pushValue w bytes v = Gather.push w bytes v := by
  simp only [Signature.pushValue, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl]
  rw [push_digits]
  simp
  rfl

theorem push32_eq (bytes : ByteArray) (v : Nat) : Signature.push32 bytes v = Gather.push 4 bytes v := by
  simp only [Signature.push32, Gather.push, toUInt8_ofNat, Nat.div_div_eq_div_mul]


/-- Appending scalars keeps earlier reads. -/
theorem read_fold_lt (w : Nat) (l : List Nat) (d : ByteArray) (w' o : Nat) (h : o + w' ≤ d.size) :
    read (l.foldl (Gather.push w) d) w' o = read d w' o := by
  induction l generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (by simp; omega), MatrixBytes.read_push_lt w d x w' o h]

theorem size_fold (w : Nat) (l : List Nat) (d : ByteArray) :
    (l.foldl (Gather.push w) d).size = d.size + w * l.length := by
  induction l generalizing d with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp; ring

/-- Scalar `i` of appended scalars below `256^w`. -/
theorem read_fold (w : Nat) (l : List Nat) (hl : ∀ x ∈ l, x < 256 ^ w) (d : ByteArray) {i : Nat}
    (hi : i < l.length) : read (l.foldl (Gather.push w) d) w (d.size + w * i) = l[i] := by
  induction l generalizing d i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, read_fold_lt _ _ _ _ _ (by simp), MatrixBytes.read_push_self,
        Nat.mod_eq_of_lt (hl x (by simp))]
      rfl
    | succ i =>
      have := ih (fun y hy => hl y (by simp [hy])) (Gather.push w d x) (i := i) (by simpa using hi)
      rw [MatrixBytes.size_push] at this
      rw [show d.size + w * (i + 1) = d.size + w + w * i by ring, this]
      rfl

/-- A residue below an admitted modulus fits its width. -/
theorem le_width {p : Nat} (hp : p ≤ 2 ^ 32) : p ≤ 256 ^ width p := by
  unfold width
  split_ifs <;> omega

theorem width_pos (p : Nat) : 0 < width p := by
  unfold width
  split_ifs <;> omega

theorem scale_eq (p w : Nat) (vs : ByteArray) (f : Nat) (hf : f ≠ 1) :
    Signature.scale p w vs f = ((List.range (vs.size / w)).map fun i => read vs w (w * i) * f % p).foldl
      (Gather.push w) (ByteArray.emptyWithCapacity vs.size) := by
  simp only [Signature.scale, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, beq_iff_eq, hf, ite_false, List.foldl_map, ← List.range_eq_range']
  simp only [List.range_eq_range', push_digits, pow_zero, Nat.div_one, pure_bind, bind_pure,
    List.forIn_pure_yield_eq_foldl]
  rfl

@[simp] theorem size_empty (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl

theorem size_scale {p w : Nat} {vs : ByteArray} (f : Nat) (hvs : w ∣ vs.size) :
    (Signature.scale p w vs f).size = vs.size := by
  by_cases hf : f = 1
  · subst hf; rfl
  · rw [scale_eq _ _ _ _ hf, size_fold, size_empty]
    simp [Nat.mul_div_cancel' hvs]

theorem read_scale {p w : Nat} {vs : ByteArray} (f : Nat) (hp : p ≤ 256 ^ w)
    (hv : ∀ i < vs.size / w, read vs w (w * i) < p) {i : Nat} (hi : i < vs.size / w) :
    read (Signature.scale p w vs f) w (w * i) = read vs w (w * i) * f % p := by
  by_cases hf : f = 1
  · subst hf
    rw [Nat.mul_one, Nat.mod_eq_of_lt (hv i hi)]
    rfl
  · rw [scale_eq _ _ _ _ hf]
    have := read_fold w ((List.range (vs.size / w)).map fun i => read vs w (w * i) * f % p)
      (fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (hv i hi))) hp)
      (ByteArray.emptyWithCapacity vs.size) (i := i) (by simpa using hi)
    rw [size_empty, Nat.zero_add] at this
    simpa using this

/-! Scaled rows. -/

theorem Canon.scale {p w columns : Nat} {cs vs : ByteArray} (h : Canon p w columns cs vs) (hw : 0 < w)
    (hp : p ≤ 256 ^ w) {f : Nat} (hf : ∀ i < cs.size / 4, val w vs i * f % p ≠ 0) :
    Canon p w columns cs (Signature.scale p w vs f) ∧
      ∀ i < cs.size / 4, val w (Signature.scale p w vs f) i = val w vs i * f % p := by
  have hn : vs.size / w = cs.size / 4 := by rw [h.size, Nat.mul_div_cancel _ hw]
  have hval : ∀ i < cs.size / 4, val w (Signature.scale p w vs f) i = val w vs i * f % p :=
    fun i hi => read_scale f hp (fun j hj => h.val_lt j (hn ▸ hj)) (hn ▸ hi)
  refine ⟨⟨h.mod, ?_, h.col_lt, fun i hi => ?_, fun i hi => ?_, h.increasing⟩, hval⟩
  · rw [size_scale f (by rw [h.size]; exact Dvd.intro_left _ rfl), h.size]
  · rw [hval i hi]; exact Nat.pos_of_ne_zero (hf i hi)
  · rw [hval i hi]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (h.val_lt i hi))

theorem packedVec_scale {p w : Nat} {cs vs vs' : ByteArray} {f : Nat}
    (hval : ∀ i < cs.size / 4, val w vs' i = val w vs i * f % p) :
    packedVec p w cs vs' = (f : ZMod p) • packedVec p w cs vs := by
  unfold packedVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hval i (Finset.mem_range.mp hi)
  unfold val at this
  rw [this, Finsupp.smul_single, ZMod.natCast_mod, Nat.cast_mul, smul_eq_mul]
  congr 1; ring

/-! Pivots built from remainder entries. -/

@[simp] theorem size_emptyBytes : ({} : ByteArray).size = 0 := rfl

theorem sum_getElem! {M : Type} [AddCommMonoid M] (g : Nat × Nat → M) (l : List (Nat × Nat)) :
    ∑ i ∈ Finset.range l.length, g l[i]! = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

/-- The packed pivot of the entries `l`, residues scaled by `inv`. -/
theorem built {p w columns inv : Nat} (l : List (Nat × Nat)) (hp : p ≤ 256 ^ w)
    (hcol : columns ≤ 2 ^ 32) (hsorted : l.Pairwise fun x y => x.1 < y.1)
    (hlt : ∀ x ∈ l, x.1 < columns) (hval : ∀ x ∈ l, x.2 * inv % p ≠ 0) (hp0 : 0 < p) :
    Canon p w columns ((l.map Prod.fst).foldl (Gather.push 4) {})
        ((l.map fun x => x.2 * inv % p).foldl (Gather.push w) {}) ∧
      ((l.map Prod.fst).foldl (Gather.push 4) {}).size / 4 = l.length ∧
      (∀ i < l.length, col ((l.map Prod.fst).foldl (Gather.push 4) {}) i = l[i]!.1 ∧
        val w ((l.map fun x => x.2 * inv % p).foldl (Gather.push w) {}) i = l[i]!.2 * inv % p) ∧
      packedVec p w ((l.map Prod.fst).foldl (Gather.push 4) {})
          ((l.map fun x => x.2 * inv % p).foldl (Gather.push w) {}) =
        (inv : ZMod p) • entriesVec p l := by
  have hsz : ((l.map Prod.fst).foldl (Gather.push 4) {}).size / 4 = l.length := by
    rw [size_fold]; simp
  have hrd : ∀ i < l.length, col ((l.map Prod.fst).foldl (Gather.push 4) {}) i = l[i]!.1 ∧
      val w ((l.map fun x => x.2 * inv % p).foldl (Gather.push w) {}) i = l[i]!.2 * inv % p := by
    intro i hi
    have h1 := read_fold 4 (l.map Prod.fst) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact lt_of_lt_of_le (hlt y hy) (by simpa using hcol)) {} (i := i) (by simpa using hi)
    have h2 := read_fold w (l.map fun x => x.2 * inv % p) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact lt_of_lt_of_le (Nat.mod_lt _ hp0) hp) {} (i := i) (by simpa using hi)
    rw [size_emptyBytes, Nat.zero_add] at h1 h2
    refine ⟨?_, ?_⟩
    · unfold col; rw [h1]; simp [getElem!_pos l i hi]
    · unfold val; rw [h2]; simp [getElem!_pos l i hi]
  refine ⟨⟨by rw [size_fold]; simp, by rw [size_fold, size_fold]; simp [Nat.mul_comm],
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩, hsz, hrd, ?_⟩
  · rw [hsz] at hi; rw [(hrd i hi).1]
    exact hlt _ (by rw [getElem!_pos l i hi]; exact List.getElem_mem _)
  · rw [hsz] at hi; rw [(hrd i hi).2]
    exact Nat.pos_of_ne_zero (hval _ (by rw [getElem!_pos l i hi]; exact List.getElem_mem _))
  · rw [hsz] at hi; rw [(hrd i hi).2]; exact Nat.mod_lt _ hp0
  · rw [hsz] at hj; rw [(hrd i (by omega)).1, (hrd j hj).1, getElem!_pos l i (by omega), getElem!_pos l j hj]
    exact List.pairwise_iff_getElem.mp hsorted i j (by omega) hj hij
  · unfold packedVec
    rw [hsz, entriesVec, ← sum_getElem!, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hrd i (Finset.mem_range.mp hi)
    unfold col val at this
    rw [this.1, this.2, Finsupp.smul_single, ZMod.natCast_mod, Nat.cast_mul, smul_eq_mul, mul_comm]

/-! The pivot table. -/

theorem push_lt {α : Type} [Inhabited α] (xs : Array α) (x : α) {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp; omega), getElem!_pos xs i h, Array.getElem_push_lt]

theorem push_self {α : Type} [Inhabited α] (xs : Array α) (x : α) : (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]

theorem slot_write {slot : ByteArray} {h c v : Nat} (hc : c ≠ h) :
    slotAt (write slot 4 (4 * h) v) c = slotAt slot c :=
  MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega)

theorem slot_write_self {slot : ByteArray} {h v : Nat} (hh : 4 * h + 4 ≤ slot.size) (hv : v < 2 ^ 32) :
    slotAt (write slot 4 (4 * h) v) h = v := by
  rw [slotAt, MatrixBytes.read_write_self _ _ _ _ hh, Nat.mod_eq_of_lt (by simpa using hv)]

/-- A pivot table with a free column has fewer pivots than columns. -/
theorem Table.size_lt {p w columns : Nat} {ps pvs : Array ByteArray} {slot : ByteArray}
    (T : Table p w columns ps pvs slot) {h : Nat} (hh : h < columns) (hfree : slotAt slot h = 0) :
    ps.size < columns := by
  have hinj : Set.InjOn (fun i => col ps[i]! 0) (Finset.range ps.size : Set Nat) := by
    intro i hi j hj hij
    have h1 := T.slot_lead i (Finset.mem_range.mp hi)
    have h2 := T.slot_lead j (Finset.mem_range.mp hj)
    simp only at hij
    rw [hij] at h1; omega
  have hmaps : ∀ i ∈ Finset.range ps.size, (fun i => col ps[i]! 0) i ∈ (Finset.range columns).erase h := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_range.mpr ((T.canon i hi').col_lt 0 (T.pos i hi'))⟩
    have := T.slot_lead i hi'
    simp only at he
    rw [he, hfree] at this; omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hh), Finset.card_range] at this
  omega

/-- Installing a canonical monic pivot at a free column. -/
theorem Table.install {p w columns : Nat} {ps pvs : Array ByteArray} {slot cs vs : ByteArray}
    (T : Table p w columns ps pvs slot) (hc : Canon p w columns cs vs) (hpos : 0 < cs.size / 4)
    (hmon : val w vs 0 = 1) (hfree : slotAt slot (col cs 0) = 0) (hcol : columns < 2 ^ 32) :
    Table p w columns (ps.push cs) (pvs.push vs) (write slot 4 (4 * col cs 0) (ps.size + 1)) := by
  have hh := hc.col_lt 0 hpos
  have hlt := T.size_lt hh hfree
  have hsl : 4 * col cs 0 + 4 ≤ slot.size := by rw [T.slot_size]; omega
  have hpvs := T.size
  have hne : ∀ i < ps.size, col ps[i]! 0 ≠ col cs 0 := fun i hi he => by
    have := T.slot_lead i hi; rw [he, hfree] at this; omega
  refine ⟨by simp [T.size], by rw [Native.size_write, T.slot_size], fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun c hcc => ?_⟩
  all_goals try (simp only [Array.size_push] at hi)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [push_lt _ _ hi, push_lt _ _ (by omega)]; exact T.canon i hi
    · rw [push_self, ← hpvs, push_self]; exact hc
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [push_lt _ _ hi]; exact T.pos i hi
    · rw [push_self]; exact hpos
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [push_lt _ _ (by omega)]; exact T.monic i hi
    · rw [← hpvs, push_self]; exact hmon
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [push_lt _ _ hi, slot_write (hne i hi)]; exact T.slot_lead i hi
    · rw [push_self, slot_write_self hsl (by omega)]
  · simp only [Array.size_push]
    by_cases he : c = col cs 0
    · subst he
      rw [slot_write_self hsl (by omega), Nat.add_sub_cancel, push_self]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rw [slot_write he]
      obtain ⟨h1, h2⟩ := T.lead_slot c hcc
      refine ⟨by omega, fun h0 => ?_⟩
      rw [push_lt _ _ (by omega)]; exact h2 h0

end HexGroebnerTheory.Refines.Ordered
