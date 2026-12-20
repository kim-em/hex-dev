/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Search
import all HexGroebner.Monomial
import all HexGroebner.Native
import all HexGroebner.MonomialIndex
import all HexGroebnerTheory.Refines.TableCombine
import all HexGroebnerTheory.Refines.Settle.Prims.Intern

/-! LCMs, products and quotients in a monomial arena do not depend on the work
they start from.

`combine_shift`: on a valid arena, `MonomialTable.combineOwned` on either
backend, started from work `W` under limits that fit its requirement
(`CombineFit`), returns the outcome started from zero work under any other
fitting limits, shifted by `W`; that outcome is settled. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle.Arena
open Hex.Groebner

/-- A sufficient byte bound for the packed route: one append with a prepared
workspace. -/
def packedPeak (T : MonomialTable) : Nat := appendPeak T + (T.arity * 4 + 28)

/-- A sufficient work bound for `combineOwned`: validation, preparation, a
probe past at most `count` occupied slots and one append. -/
def combineWork (T : MonomialTable) : Nat := T.arity + internWork T

/-- Allowances under which `combineOwned` exhausts nothing, from cumulative work `W`. -/
structure CombineFit (T : MonomialTable) (W maxCount maxBytes maxWork : Nat) : Prop where
  count : T.count < maxCount
  bytes : T.bytes ≤ maxBytes
  peak : packedPeak T ≤ maxBytes
  work : W + combineWork T ≤ maxWork

private theorem mask_with (T : MonomialTable) (X : ByteArray) (Y : Nat) :
    ({ T with workspace := X, work := Y } : MonomialTable).mask = T.mask := by rfl
private theorem hashAt_with (T : MonomialTable) (X : ByteArray) (Y : Nat) :
    ({ T with workspace := X, work := Y } : MonomialTable).hashAt = T.hashAt := by rfl

/-- Invariant of the probes of two packed runs after `i` iterations; the probe
has passed `count + 1 - remaining` occupied slots. -/
private def packInv (T : MonomialTable) (W : Nat) (key : UInt64) (i : Nat)
    (x y : Option InternResult × Nat × Nat × Bool × Nat) : Prop :=
  x.1 = none ∧ y.1 = none ∧ x.2.1 = y.2.1 + W ∧ x.2.2 = y.2.2 ∧ y.2.2.2.1 = false ∧
    y.2.1 ≤ 2 * T.arity + (T.count + 1 - y.2.2.2.2) * (1 + T.arity) ∧
    Table.Walk T key y.2.2.1 (T.count + 1 - y.2.2.2.2) ∧ y.2.2.2.2 ≤ T.count + 1 ∧
    ((i = 0 ∧ y.2.2.2.2 = T.count + 1) ∨ (1 ≤ y.2.2.2.2 ∧ y.2.2.2.2 + i ≤ T.count + 1))

/-- Results of the probes of two packed runs. -/
private def packRel (T : MonomialTable) (W : Nat) (x y : Option InternResult × Nat × Nat × Bool × Nat) :
    Prop :=
  x.1 = y.1.map (shift W) ∧ (∀ r ∈ y.1, Settled r) ∧
    (y.1 = none → x.2.1 = y.2.1 + W ∧ x.2.2.2.1 = true ∧ y.2.2.2.1 = true ∧
      y.2.1 ≤ 2 * T.arity + T.count * (1 + T.arity))

set_option maxHeartbeats 4000000 in
private theorem packed_shift {T : MonomialTable} (hT : TableValid T T.arity) (op : MonomialTable.Operation)
    {a b : Nat} (ha : a < T.count) (hb : b < T.count) (hn0 : 0 < T.arity) (hn4 : T.arity ≤ 4096)
    {W mc mb mw mc' mb' mw' : Nat} (h₁ : CombineFit T W mc mb mw) (h₂ : CombineFit T 0 mc' mb' mw') :
    Shifted W (MonomialTable.combinePacked { T with work := W } op a b mc mb mw (W + T.arity))
      (MonomialTable.combinePacked (zero T) op a b mc' mb' mw' T.arity) := by
  obtain ⟨hc, hby, hp, hw⟩ := h₁
  obtain ⟨hc', hby', hp', hw'⟩ := h₂
  have hiw : 2 ≤ T.index.work T.count := by
    unfold MonomialIndex.work; dsimp only; split <;> omega
  simp only [combineWork, internWork, appendWork, packedPeak] at hw hw' hp hp'
  unfold MonomialTable.combinePacked
  simp only [Id.run, mask_with, hashAt_with]
  generalize hws : (if (T.workspace.size == T.arity * 4 + 28) = true then T.workspace
    else MonomialTable.zeros (T.arity * 4 + 28)) = ws
  split
  rotate_left
  · refine ⟨?_, Or.inr (Or.inl rfl)⟩
    simp [shift, Loop.pure_id, Except.mapError, Nat.add_comm]
  rename_i prepared hprep
  have hp0 := Table.prepared_fill hT op ha hb hn4 (by cases op <;> rfl) hprep
  generalize hP : (if (op == MonomialTable.Operation.product) = true then (_ : Id ByteArray)
    else prepared : Id ByteArray) = P
  have hPs : P.size = T.arity * 4 + 28 := by
    rw [← hP]
    split
    · simp only [Loop.pure_id]; split <;> simp [Native.size_write, hp0.size]
    · exact hp0.size
  clear hP hp0 hprep hws
  have e1 : ¬ W + T.arity + T.arity > mw := by omega
  have e2 : ¬ T.arity + T.arity > mw' := by omega
  simp only [e1, e2, ite_false]
  rw [show @Native.Monomial.search = @Native.Monomial.searchPortable from rfl]
  by_cases hbits : T.hashBits < 64 <;>
    [(rw [ite_eq_left hbits, ite_eq_left hbits]
      generalize Packed.read64 P ((T.arity + 4) * 4) &&& 1 <<< T.hashBits.toUInt64 - 1 = key);
     (rw [ite_eq_right hbits, ite_eq_right hbits]; generalize Packed.read64 P ((T.arity + 4) * 4) = key)]
  all_goals
  · refine Loop.bind_rel (packRel T W) (Shifted W) (Loop.rel (packInv T W key) (packRel T W)
      (Nat.zero_le _) _ _ (by
        refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_, Nat.le_refl _, Or.inl ⟨rfl, rfl⟩⟩ <;> dsimp only <;>
          (try simp only [Nat.sub_self, Nat.zero_mul]) <;> first | omega | exact Table.Walk.start T key) ?_ ?_) ?_
    · rintro i - hi ⟨ox, wx, lx, mx, rx⟩ ⟨oy, wy, ly, my, ry⟩ ⟨hx, hy, hw1, hl, hm, hb1, hwalk, hr, hcase⟩
      simp only [Prod.mk.injEq] at hx hy hw1 hl hm hb1 hwalk hr hcase
      obtain ⟨rfl, rfl, rfl⟩ := hl
      subst hx hy hw1 hm
      dsimp only
      have hdiv : 1 ≤ 4096 / T.arity := (Nat.le_div_iff_mul_le hn0).mpr (by omega)
      have hr1 : 1 ≤ rx := by omega
      have hq1 : min rx (4096 / T.arity) ≤ rx := Nat.min_le_left _ _
      have hq2 : min rx (4096 / T.arity) * T.arity ≤ 4096 :=
        (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
      have hq3 : min rx (4096 / T.arity) ≤ 4096 := by
        have := Nat.min_le_right rx (4096 / T.arity); have := Nat.div_le_self 4096 T.arity; omega
      have hq4 : 1 ≤ min rx (4096 / T.arity) := Nat.le_min.mpr ⟨hr1, hdiv⟩
      generalize min rx (4096 / T.arity) = q at hq1 hq2 hq3 hq4 ⊢
      have hd' : (T.count + 1 - (rx - q)) * (1 + T.arity) =
          (T.count + 1 - rx) * (1 + T.arity) + q * (1 + T.arity) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hroom : (T.count + 1 - rx) * (1 + T.arity) + q * (1 + T.arity) ≤
          T.count * (1 + T.arity) + (1 + T.arity) := by
        rw [← Nat.add_mul, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨heq, j, hj, hk, hwk, hst⟩ := search_eq hT hn0 hn4 (by omega) hwalk hq2 hq3 hPs
        (tag := MonomialIndex.tag key) (A := mw - (wy + W)) (A' := mw' - wy) (by omega) (by omega)
      have hkj : (T.count + 1 - rx) * (1 + T.arity) + j * (1 + T.arity) ≤ T.count * (1 + T.arity) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hk
      simp only [heq] at hwk hst ⊢
      generalize Native.Monomial.searchPortable _ _ _ _ _ _ _ _ _ (mw' - wy) = r at hwk hst ⊢
      have s21 : ((2 : UInt8) == 1) = false := by decide
      have s01 : ((0 : UInt8) == 1) = false := by decide
      have s02 : ((0 : UInt8) == 2) = false := by decide
      have s03 : ((0 : UInt8) == 3) = false := by decide
      have s04 : ((0 : UInt8) == 4) = false := by decide
      rcases hst with h | h | ⟨h, rfl, h'⟩
      · simp only [h, beq_self_eq_true, ite_true, Loop.step_pure, Loop.step_done, packRel]
        refine ⟨?_, fun r hr => by cases hr; trivial, fun h => by cases h⟩
        simp only [Option.map_some, shift, Except.mapError, Option.some.injEq, InternResult.mk.injEq,
          MonomialTable.mk.injEq, true_and]
        omega
      · simp only [h, s21, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false, Loop.step_pure,
          Loop.step_done]
        exact ⟨rfl, (fun r hr => by cases hr), fun _ => ⟨by dsimp only; omega, rfl, rfl, by dsimp only; omega⟩⟩
      · simp only [h, s01, s02, s03, s04, Bool.false_eq_true, ite_false]
        have h0 : ¬ rx - j = 0 := by omega
        have h0' : (rx - j == 0) = false := by simpa using h0
        simp only [h0', Bool.false_eq_true, ite_false, Loop.step_pure, Loop.step_yield]
        have : T.count + 1 - rx + j = T.count + 1 - (rx - j) := by omega
        rw [this] at h'
        refine ⟨rfl, rfl, by dsimp only; omega, rfl, rfl, ?_, h', by dsimp only; omega,
          Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        dsimp only
        omega
    · rintro ⟨ox, wx, lx, mx, rx⟩ ⟨oy, wy, ly, my, ry⟩ ⟨-, -, -, -, -, -, -, -, hcase⟩
      simp at hcase
      omega
    · rintro ⟨oa, wa', la, ma, ra⟩ ⟨ob, wb, lb, mb', rb⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      cases ob with
      | some r => subst h1; exact ⟨rfl, h2 r rfl⟩
      | none =>
        obtain ⟨rfl, rfl, rfl, hb2⟩ := h3 rfl
        subst h1
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have := append_shift { T with workspace := P } (if Packed.read Width.u32 P (T.arity + 6) > 65535 then
            Width.u32 else if (decide (Packed.read Width.u32 P (T.arity + 6) > 255) && T.width == Width.u8) = true
            then Width.u16 else T.width) (Packed.read64 P (T.arity * 4)) (Packed.read64 P ((T.arity + 2) * 4)) key
          (fun i => Packed.read Width.u32 P i) T.arity W wb mc mb mw mc' mb' mw' hc hc'
          (by simp only [appendPeak] at hp ⊢; rw [hPs]; omega) (by simp only [appendPeak] at hp' ⊢; rw [hPs]; omega)
          (by simp only [appendWork]; omega) (by simp only [appendWork]; omega)
        rw [show W + T.arity = T.arity + W from Nat.add_comm _ _]
        exact this

theorem exponent_work (T : MonomialTable) (W : Nat) :
    ({ T with work := W } : MonomialTable).exponent = T.exponent := by rfl

/-- Results of the coordinate loops of two portable runs. -/
private def valuesRel (W n : Nat) (x y : Option InternResult × Array UInt64) : Prop :=
  x.1 = y.1.map (shift W) ∧ (∀ r ∈ y.1, Settled r) ∧ (y.1 = none → x.2 = y.2 ∧ y.2.size = n)

set_option maxHeartbeats 1000000 in
private theorem portable_shift {T : MonomialTable} (hT : TableValid T T.arity) (op : MonomialTable.Operation)
    (a b : Nat) {W mc mb mw mc' mb' mw' : Nat} (h₁ : CombineFit T W mc mb mw) (h₂ : CombineFit T 0 mc' mb' mw') :
    Shifted W (MonomialTable.combinePortable { T with work := W } op a b mc mb mw (W + T.arity))
      (MonomialTable.combinePortable (zero T) op a b mc' mb' mw' T.arity) := by
  obtain ⟨hc, hby, hp, hw⟩ := h₁
  obtain ⟨hc', hby', hp', hw'⟩ := h₂
  simp only [combineWork, packedPeak] at hw hw' hp hp'
  unfold MonomialTable.combinePortable
  simp only [Id.run, exponent_work]
  refine Loop.bind_rel (valuesRel W T.arity) (Shifted W) (Loop.rel (fun i x y => x = y ∧ x.1 = none ∧ x.2.size = i)
    (valuesRel W T.arity) (Nat.zero_le _) _ _ ⟨rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro i - - ⟨ox, vx⟩ y ⟨rfl, hx, hs⟩
    simp only at hx hs
    subst hx
    split_ifs
    all_goals first
      | (refine ⟨?_, fun r hr => ?_, fun h => by cases h⟩
         · simp [shift, Except.mapError, Nat.add_comm]
         · cases hr; exact Or.inr (Or.inl rfl))
      | exact ⟨rfl, rfl, by simp [hs]⟩
  · rintro ⟨ox, vx⟩ y ⟨rfl, hx, hs⟩
    simp only at hx hs
    subst hx
    exact ⟨rfl, (fun r hr => by cases hr), fun _ => ⟨rfl, hs⟩⟩
  · rintro ⟨ox, vx⟩ ⟨oy, vy⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    cases oy with
    | some r => subst h1; exact ⟨rfl, h2 r rfl⟩
    | none =>
      obtain ⟨rfl, hsz⟩ := h3 rfl
      subst h1
      have k₀ := intern_shift hT hsz (W := T.arity + W) (mc := mc) (mb := mb) (mw := mw) (mc' := mc')
        (mb' := mb') (mw' := mw') ⟨hc, hby, by omega, by omega⟩ ⟨hc', hby', by omega, by omega⟩
      have k₁ := intern_shift hT hsz (W := T.arity) (mc := mc') (mb := mb') (mw := mw') (mc' := mc')
        (mb' := mb') (mw' := mw') ⟨hc', hby', by omega, by omega⟩ ⟨hc', hby', by omega, by omega⟩
      rw [show W + T.arity = T.arity + W from Nat.add_comm _ _]
      exact Shifted.compose k₀ k₁

private theorem shape_with (T : MonomialTable) (W : Nat) : ({ T with work := W }).shape = T.shape := rfl

/-- **`combineOwned` from two work counters.** Under fitting allowances the
outcome from work `W` is the outcome from zero work shifted by `W`, and it is a
success or a hard representation cap. -/
theorem combine_shift {T : MonomialTable} (hT : TableValid T T.arity) (op : MonomialTable.Operation)
    (a b : Nat) (native : Bool) {W mc mb mw mc' mb' mw' : Nat} (h₁ : CombineFit T W mc mb mw)
    (h₂ : CombineFit T 0 mc' mb' mw') :
    Shifted W (MonomialTable.combineOwned { T with work := W } op a b mc mb mw native)
      (MonomialTable.combineOwned (zero T) op a b mc' mb' mw' native) := by
  have hshape : T.shape = true := TableValid.shape hT
  rw [MonomialTable.combineOwned_spec, MonomialTable.combineOwned_spec]
  unfold MonomialTable.combineReference MonomialTable.packedReference
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨hc, hby, hp, hw⟩ := h₁'
  obtain ⟨hc', hby', hp', hw'⟩ := h₂'
  simp only [combineWork, packedPeak] at hw hw' hp hp'
  simp only [shape_with, hshape, bytes_work, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hab : (a ≥ T.count || b ≥ T.count) = true
  · simp only [hab, ite_true]
    exact ⟨by simp [shift, Except.mapError], Or.inl rfl⟩
  simp only [hab, Bool.false_eq_true, ite_false]
  have e1 : ¬ W + T.arity > mw := by omega
  have e3 : ¬ T.bytes > mb := by omega
  have e4 : ¬ T.bytes > mb' := by omega
  have e5 : ¬ T.arity > mw' := by omega
  simp only [e1, e3, e4, ite_false, Nat.zero_add, e5]
  by_cases hu : T.bytes ≥ USize.size
  · simp only [hu, ite_true]
    exact ⟨by simp [shift, Except.mapError, Nat.add_comm], Or.inr (Or.inr (Or.inr rfl))⟩
  simp only [hu, ite_false]
  have hab' : a < T.count ∧ b < T.count := by simp at hab; omega
  split
  · rename_i hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    exact packed_shift hT op hab'.1 hab'.2 hn.1.1.2 hn.1.2 h₁ h₂
  · exact portable_shift hT op a b h₁ h₂

end HexGroebnerTheory.Refines.Settle.Arena
