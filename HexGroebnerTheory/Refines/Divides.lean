/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Compare
import all HexGroebner.Monomial
import all HexGroebner.Native
import all HexGroebner.Packed
import all HexGroebner.PackedWord
import all HexGroebner.Pairs

public section

/-! Exact divisibility, the support-mask filter and the coprimality test.

For identifiers of a coherent table, `MonomialTable.divides` is pointwise order of the
Mathlib exponent functions (`divides_iff`), through its degree and mask filters, the
native packed scan and the portable fallback. Dividing identifiers have nested support
masks (`mask_and_eq`). The private `coprime` test of `HexGroebner.Pairs` accepts exactly
the pairs whose exponent functions have disjoint supports, `mono a ⊓ mono b = 0`, the
hypothesis of Buchberger's product criterion `RepBelow.coprime`; equivalently the least
common multiple is the product (`sup_eq_add_iff`). That theorem mentions a private
definition, so it is module-private: consumers reach it with `import all`. -/


namespace HexGroebnerTheory.Refines
open Hex Hex.Groebner Scan

namespace Mask

theorem portable_divides (w : Width) (n a b : Nat) (data : ByteArray) :
    Native.Monomial.comparePortable 2 w.bytes.toUInt8 n a b data = 3 ∨
    Native.Monomial.comparePortable 2 w.bytes.toUInt8 n a b data =
      if ∀ k < n, Native.read data w.bytes ((a * n + k) * w.bytes) ≤
          Native.read data w.bytes ((b * n + k) * w.bytes) then 1 else 0 := by
  unfold Native.Monomial.comparePortable
  have h22 : ((2 : UInt8) = 2) = True := by decide
  have h21 : ((2 : UInt8) = 1) = False := by decide
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    beq_self_eq_true, ite_true, ite_false,
    bne_iff_ne, beq_iff_eq, ne_eq, pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, h21,
    bytes_toUInt8, forIn_find]
  split
  · exact .inl rfl
  split
  · subst n; exact .inr (by simp)
  split
  · exact .inl rfl
  refine .inr ?_
  split <;> rename_i heq
  · rename_i r
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hmem := List.mem_of_find?_eq_some hk
    have hp := List.find?_some hk
    simp only [List.mem_range'_1, decide_eq_true_eq] at hmem hp
    split
    · rename_i h; exact absurd (h k (by omega)) (Nat.not_le.mpr hp)
    · rfl
  · have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp heq)
    split
    · rfl
    · rename_i h
      exact absurd (fun k hk => by
        have := hnone k (by simp [List.mem_range'_1]; omega)
        simpa using this) h

theorem native_divides {w : Width} {n a b : Nat} {data : ByteArray} {r : Bool}
    (h : Native.Monomial.divides w.bytes.toUInt8 n a b data = some r) :
    r = true ↔ ∀ k < n, Native.read data w.bytes ((a * n + k) * w.bytes) ≤
      Native.read data w.bytes ((b * n + k) * w.bytes) := by
  unfold Native.Monomial.divides at h
  rw [Native.Monomial.compareCode_eq] at h
  rcases portable_divides w n a b data with h3 | hc
  · rw [h3] at h
    simp only [show ((3 : UInt8) < 2) = False by decide, ite_false, reduceCtorEq] at h
  · rw [hc] at h
    split at h
    · rename_i hle
      simp only [show ((1 : UInt8) < 2) = True by decide, ite_true, Option.some.injEq] at h
      exact ⟨fun _ => hle, fun _ => h ▸ rfl⟩
    · rename_i hle
      simp only [show ((0 : UInt8) < 2) = True by decide, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨fun h => absurd h (by decide), fun h' => absurd h' hle⟩

end Mask

open Mask

/-- Pointwise order on exponent functions is coordinatewise order of the packed exponents. -/
theorem mono_le_iff (T : MonomialTable) (n a b : Nat) :
    mono T n a ≤ mono T n b ↔ ∀ i < n, (T.exponent a i).toNat ≤ (T.exponent b i).toNat := by
  simp only [mono, Finsupp.le_def, HexMvPolyTheory.monoEquiv_apply, vec,
    Hex.Vector.ofFn'_eq_ofFn]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

namespace Mask

/-- Bit inclusion `x ⊆ y` of words. -/
@[expose] def Submask (x y : UInt64) : Prop := x &&& y = x

theorem sub_or_left (x y : UInt64) : Submask x (x ||| y) := by
  apply UInt64.toBitVec_inj.1; ext i; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or,
    BitVec.getElem_and, BitVec.getElem_or]; cases x.toBitVec[i] <;> simp

theorem sub_or_right (x y : UInt64) : Submask y (x ||| y) := by
  apply UInt64.toBitVec_inj.1; ext i; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or,
    BitVec.getElem_and, BitVec.getElem_or]; cases y.toBitVec[i] <;> simp

theorem Submask.trans {x y z : UInt64} (h : Submask x y) (h' : Submask y z) : Submask x z := by
  unfold Submask at *; rw [← h, UInt64.and_assoc, h']

theorem Submask.or {x y s : UInt64} (h : Submask x y) : Submask (x ||| s) (y ||| s) := by
  unfold Submask at *
  have h' := congrArg UInt64.toBitVec h
  apply UInt64.toBitVec_inj.1; ext i
  have hi := congrArg (·[i]) h'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or] at hi ⊢
  cases hx : x.toBitVec[i] <;> cases hy : y.toBitVec[i] <;> simp_all

theorem Submask.and {x y z : UInt64} (h : Submask x y) (h' : Submask x z) : Submask x (y &&& z) := by
  unfold Submask at *; rw [← UInt64.and_assoc, h, h']

/-- Bit `i % 64` of a support mask. -/
@[expose] def bit (i : Nat) : UInt64 := (1 : UInt64) <<< (i % 64).toUInt64

theorem bit_ne_zero (i : Nat) : bit i ≠ 0 := by
  intro h
  have := congrArg UInt64.toNat h
  simp only [bit, UInt64.toNat_shiftLeft, UInt64.toNat_one, Nat.toUInt64, UInt64.toNat_ofNat',
    UInt64.toNat_zero] at this
  have h64 : i % 64 % 2 ^ 64 % 64 = i % 64 := by omega
  rw [h64, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
  exact absurd this (Nat.two_pow_pos _).ne'

/-- One step of the support-mask fold. -/
@[expose] def maskStep {n : Nat} (v : Mono n) (mask : UInt64) (i : Fin n) : UInt64 :=
  if v[i] ≠ 0 then mask ||| bit i.val else mask

theorem maskOf_eq {n : Nat} (v : Mono n) : maskOf v = (List.finRange n).foldl (maskStep v) 0 := rfl

theorem fold_mono {n : Nat} (v : Mono n) (L : List (Fin n)) (m : UInt64) :
    Submask m (L.foldl (maskStep v) m) := by
  induction L generalizing m with
  | nil => exact UInt64.and_self
  | cons i L ih =>
    simp only [List.foldl_cons]
    refine Submask.trans ?_ (ih _)
    unfold maskStep; split
    · exact sub_or_left _ _
    · exact UInt64.and_self

theorem fold_bit {n : Nat} (v : Mono n) (L : List (Fin n)) (m : UInt64) {i : Fin n} (hi : i ∈ L)
    (hv : v[i] ≠ 0) : Submask (bit i.val) (L.foldl (maskStep v) m) := by
  induction L generalizing m with
  | nil => simp at hi
  | cons j L ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hL
    · refine Submask.trans ?_ (fold_mono v L _)
      simp only [maskStep, hv, ne_eq, not_false_eq_true, ite_true]
      exact sub_or_right _ _
    · exact ih _ hL

theorem fold_sub {n : Nat} {v w : Mono n} (hvw : ∀ i : Fin n, v[i] ≤ w[i]) (L : List (Fin n))
    {m m' : UInt64} (h : Submask m m') : Submask (L.foldl (maskStep v) m) (L.foldl (maskStep w) m') := by
  induction L generalizing m m' with
  | nil => exact h
  | cons i L ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold maskStep
    by_cases hv : v[i] = 0
    · simp only [hv, ne_eq, not_true_eq_false, ite_false]
      split
      · exact h.trans (sub_or_left _ _)
      · exact h
    · have hw : w[i] ≠ 0 := by have := hvw i; omega
      simp only [ne_eq, hv, hw, not_false_eq_true, ite_true]
      exact h.or

end Mask

/-- The support-mask filter: a dividing monomial's mask is a submask. -/
theorem maskOf_sub {n : Nat} {v w : Mono n} (hvw : ∀ i : Fin n, v[i] ≤ w[i]) :
    maskOf v &&& maskOf w = maskOf v :=
  fold_sub hvw _ UInt64.and_self

/-- Nonzero coordinates set their mask bit. -/
theorem maskOf_bit {n : Nat} (v : Mono n) {i : Fin n} (hv : v[i] ≠ 0) :
    Submask (bit i.val) (maskOf v) :=
  fold_bit v _ 0 (List.mem_finRange i) hv

/-- Disjoint support masks certify disjoint supports. -/
theorem maskOf_disjoint {n : Nat} {v w : Mono n} (h : maskOf v &&& maskOf w = 0) (i : Fin n) :
    v[i] = 0 ∨ w[i] = 0 := by
  by_contra hc
  simp only [not_or] at hc
  have := (maskOf_bit v hc.1).and (maskOf_bit w hc.2)
  rw [Submask, h, UInt64.and_zero] at this
  exact bit_ne_zero _ this.symm

namespace Mask

theorem sum_map_le {x y : Nat → Nat} (L : List Nat) (h : ∀ i ∈ L, x i ≤ y i) :
    (L.map x).sum ≤ (L.map y).sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h k (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem seg_sum_le {x y : Nat → Nat} {n : Nat} (h : ∀ i < n, x i ≤ y i) :
    (seg x 0 n).sum ≤ (seg y 0 n).sum :=
  sum_map_le _ fun i hi => h i (by simp at hi; omega)

theorem vec_le {T : MonomialTable} {n a b : Nat}
    (h : ∀ i < n, (T.exponent a i).toNat ≤ (T.exponent b i).toNat) :
    ∀ i : Fin n, (vec T n a)[i] ≤ (vec T n b)[i] := by
  intro i
  simpa [vec] using h i.val i.isLt

theorem exponent_eq_read (T : MonomialTable) (a k : Nat) :
    Native.read T.exponents T.width.bytes ((a * T.arity + k) * T.width.bytes) =
      (T.exponent a k).toNat := (read_toNat _ _ _).symm

end Mask

/-- Exact divisibility of arena identifiers is pointwise order of their exponent functions. -/
theorem divides_iff {T : MonomialTable} {n : Nat} (hT : Coherent T n) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) :
    T.divides a b = true ↔ mono T n a ≤ mono T n b := by
  rw [mono_le_iff]
  have hdeg := hT.degree_eq
  have hmask := hT.mask
  obtain rfl := hT.arity
  unfold MonomialTable.divides
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ite_false, Bool.false_eq_true,
    pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, forIn_find,
    show ¬ a ≥ T.count by omega, show ¬ b ≥ T.count by omega, decide_false, Bool.false_or]
  split
  · rename_i hf
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hf
    refine ⟨fun h => absurd h (by decide), fun hle => ?_⟩
    rcases hf with hf | hf
    · rw [hdeg, hdeg] at hf
      exact absurd (seg_sum_le hle) (Nat.not_le.mpr hf)
    · rw [hmask a ha, hmask b hb, maskOf_sub (vec_le hle)] at hf
      exact absurd rfl hf
  · split
    · rename_i r heq
      have := native_divides heq
      simp only [exponent_eq_read] at this
      exact this
    · split <;> rename_i heq
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp heq
        have hmem := List.mem_of_find?_eq_some hk
        have hp := List.find?_some hk
        simp only [List.mem_range'_1, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt] at hmem hp
        exact ⟨fun h => absurd h (by decide), fun h => absurd (h k (by omega)) (Nat.not_le.mpr hp)⟩
      · have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp heq)
        refine ⟨fun _ k hk => ?_, fun _ => rfl⟩
        have := hnone k (by simp [List.mem_range'_1]; omega)
        simpa [UInt64.lt_iff_toNat_lt] using this

/-- The mask filter of `divides`: a dividing identifier's support mask is a submask. -/
theorem mask_and_eq {T : MonomialTable} {n : Nat} (hT : Coherent T n) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) (h : mono T n a ≤ mono T n b) :
    T.mask a &&& T.mask b = T.mask a := by
  rw [hT.mask a ha, hT.mask b hb]
  exact maskOf_sub (vec_le ((mono_le_iff T n a b).mp h))

/-- Pointwise minimum zero is disjointness of supports, for exponent functions. -/
theorem inf_eq_zero_iff {n : Nat} (f g : Fin n →₀ ℕ) : f ⊓ g = 0 ↔ ∀ i, f i = 0 ∨ g i = 0 := by
  simp only [Finsupp.ext_iff, Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact forall_congr' fun i => by omega

/-- Disjoint supports are exactly the pairs whose least common multiple is the product. -/
theorem sup_eq_add_iff {n : Nat} (f g : Fin n →₀ ℕ) : f ⊔ g = f + g ↔ f ⊓ g = 0 := by
  rw [inf_eq_zero_iff]
  simp only [Finsupp.ext_iff, Finsupp.sup_apply, Finsupp.coe_add, Pi.add_apply]
  exact forall_congr' fun i => by omega

theorem mono_inf_iff (T : MonomialTable) (n a b : Nat) :
    mono T n a ⊓ mono T n b = 0 ↔
      ∀ i < n, (T.exponent a i).toNat = 0 ∨ (T.exponent b i).toNat = 0 := by
  rw [inf_eq_zero_iff]
  simp only [mono, HexMvPolyTheory.monoEquiv_apply, vec, Hex.Vector.ofFn'_eq_ofFn]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩



/-- info: 'HexGroebnerTheory.Refines.divides_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divides_iff

/-- info: 'HexGroebnerTheory.Refines.mask_and_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mask_and_eq

/-- info: 'HexGroebnerTheory.Refines.sup_eq_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_eq_add_iff

end HexGroebnerTheory.Refines

end

/-! The private `coprime` test of `HexGroebner.Pairs` is visible only through `import all`,
so its characterization is a module-private theorem; consumers import this module with
`import all`. -/

namespace HexGroebnerTheory.Refines
open Hex Hex.Groebner Scan Mask

/-- Buchberger's product-criterion test on arena identifiers: `coprime` accepts exactly
the pairs of monomials with disjoint supports. -/
theorem coprime_iff {T : MonomialTable} {n : Nat} (hT : Coherent T n) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) :
    PairQueue.coprime T a b = true ↔ mono T n a ⊓ mono T n b = 0 := by
  rw [mono_inf_iff]
  have hmask := hT.mask
  obtain rfl := hT.arity
  unfold PairQueue.coprime
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    beq_iff_eq, pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, forIn_find]
  split
  · rename_i h
    rw [hmask a ha, hmask b hb] at h
    refine ⟨fun _ i hi => ?_, fun _ => rfl⟩
    have := maskOf_disjoint h ⟨i, hi⟩
    simpa [vec] using this
  · split <;> rename_i heq
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp heq
      have hmem := List.mem_of_find?_eq_some hk
      have hp := List.find?_some hk
      simp only [List.mem_range'_1, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        ← UInt64.toNat_inj, UInt64.toNat_zero] at hmem hp
      exact ⟨fun h => absurd h (by decide), fun h => by
        rcases h k (by omega) with h | h
        · exact absurd h hp.1
        · exact absurd h hp.2⟩
    · have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp heq)
      refine ⟨fun _ k hk => ?_, fun _ => rfl⟩
      have := hnone k (by simp [List.mem_range'_1]; omega)
      simp only [decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, ← UInt64.toNat_inj,
        UInt64.toNat_zero] at this
      omega

/--
info: '_private.HexGroebnerTheory.Refines.Divides.0.HexGroebnerTheory.Refines.coprime_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms coprime_iff

end HexGroebnerTheory.Refines
