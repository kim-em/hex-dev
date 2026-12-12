/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Loop
public import HexGroebnerTheory.Refines.Table
import all HexGroebner.Monomial
import all HexGroebnerTheory.Refines.Table

/-! Interning into a monomial arena does not depend on the work it starts from.

`intern_shift`: on a valid arena, `MonomialTable.internOwned` started from work
`W` under limits that fit its requirement (`InternFit`) returns the outcome started
from zero work under any other fitting limits, shifted by `W` (`Shifted`); that
outcome is a success or a hard representation failure (`Settled`). -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle.Arena
open Hex.Groebner

/-- Add `W` to the work recorded by an arena outcome. -/
def shift (W : Nat) (r : InternResult) : InternResult :=
  ⟨r.result.mapError fun f => { f with work := f.work + W }, { r.table with work := r.table.work + W }⟩

/-- The arena with zero cumulative work. -/
abbrev zero (T : MonomialTable) : MonomialTable := { T with work := 0 }

theorem width_le (w : Width) : w.bytes ≤ 4 := by cases w <;> decide

/-- A sufficient byte bound for one append: its largest transient peak, with
widening and rehashing. -/
def appendPeak (T : MonomialTable) : Nat :=
  (T.count + 1) * T.arity * 4 + (T.count + 1) * 24 + T.workspace.size + (T.arity * 4 + 28) +
    T.index.peak T.count + T.exponents.size

/-- A sufficient work bound for one append, including widening and
rehashing. -/
def appendWork (T : MonomialTable) : Nat :=
  T.arity + T.index.work T.count + T.count * T.arity

/-- An arena outcome that is a success or a hard representation cap. -/
def Settled (r : InternResult) : Prop :=
  match r.result with
  | .ok _ => True
  | .error f => f.error = .index ∨ f.error = .exponent ∨ f.error = .degree ∨ f.error = .address

/-- `r₁` is `r₂` with `W` more work, and `r₂` settles. -/
def Shifted (W : Nat) (r₁ r₂ : InternResult) : Prop := r₁ = shift W r₂ ∧ Settled r₂

theorem bind_shifted {β₁ β₂ : Type} {W : Nat} {x₁ : Id β₁} {x₂ : Id β₂} {K₁ : β₁ → Id InternResult}
    {K₂ : β₂ → Id InternResult} (D : β₁ → β₂ → Prop) (hx : D x₁ x₂)
    (hK : ∀ a b, D a b → Shifted W (K₁ a) (K₂ b)) : Shifted W (x₁ >>= K₁) (x₂ >>= K₂) := hK _ _ hx

private theorem widen_work (T : MonomialTable) (W : Nat) (w : Width) :
    MonomialTable.widen { T with work := W } w = { (zero T).widen w with work := W } := rfl

private theorem widened_work (T : MonomialTable) (W : Nat) (w : Width) :
    (if (w == T.width) = true then { T with work := W } else MonomialTable.widen { T with work := W } w) =
      { (if (w == T.width) = true then zero T else (zero T).widen w) with work := W } := by
  split
  · rfl
  · exact widen_work T W w

private theorem append_shift (T : MonomialTable) (width : Width) (degree mask hash : UInt64)
    (coordinate : Nat → UInt64) (t W work mc mb mw mc' mb' mw' : Nat)
    (hc : T.count < mc) (hc' : T.count < mc') (hb : appendPeak T ≤ mb) (hb' : appendPeak T ≤ mb')
    (hw : W + work + appendWork T ≤ mw) (hw' : work + appendWork T ≤ mw') :
    Shifted W (MonomialTable.append { T with work := t + W } width degree mask hash coordinate (work + W) mc mb mw)
      (MonomialTable.append { T with work := t } width degree mask hash coordinate work mc' mb' mw') := by
  have hwb := width_le width
  have hwb' := width_le T.width
  unfold MonomialTable.append
  simp only [Id.run, appendPeak, appendWork] at *
  have e1 : ¬ (T.count ≥ mc) := by omega
  have e2 : ¬ (T.count ≥ mc') := by omega
  simp only [e1, e2, ite_false]
  rw [widened_work T (t + W), widened_work T t]
  generalize (if (width == T.width) = true then zero T else (zero T).widen width) = T'
  have hp : (T.count + 1) * T.arity * width.bytes + (T.count + 1) * 24 +
      max T.workspace.size (MonomialTable.reserve T.arity) + T.index.peak T.count +
      (if (width != T.width) = true then T.exponents.size else 0) ≤
      (T.count + 1) * T.arity * 4 + (T.count + 1) * 24 + (T.workspace.size + (T.arity * 4 + 28)) +
        T.index.peak T.count + T.exponents.size := by
    have : (T.count + 1) * T.arity * width.bytes ≤ (T.count + 1) * T.arity * 4 :=
      Nat.mul_le_mul_left _ hwb
    have : max T.workspace.size (MonomialTable.reserve T.arity) ≤ T.workspace.size + (T.arity * 4 + 28) := by
      unfold MonomialTable.reserve; split <;> omega
    split <;> omega
  have hq : (if (width != T.width) = true then T.count * T.arity else 0) ≤ T.count * T.arity := by
    split <;> omega
  simp only []
  generalize ((T.count + 1) * T.arity * width.bytes + (T.count + 1) * 24 +
      max T.workspace.size (MonomialTable.reserve T.arity) + T.index.peak T.count +
      (if (width != T.width) = true then T.exponents.size else 0)) = P at *
  generalize (if (width != T.width) = true then T.count * T.arity else 0) = Q at *
  have b1 : ¬ P > mb := by omega
  have b2 : ¬ P > mb' := by omega
  have w1 : ¬ work + W + T.arity + T.index.work T.count + Q > mw := by omega
  have w2 : ¬ work + T.arity + T.index.work T.count + Q > mw' := by omega
  simp only [b1, b2, w1, w2, ite_false]
  by_cases hi : T.count + 1 > 4294967295
  · simp only [hi, ite_true, Shifted, shift, pure, Except.mapError]
    refine ⟨?_, ?_⟩ <;> simp [Settled]
  by_cases ha : P ≥ USize.size
  · simp only [hi, ha, ite_true, ite_false, Shifted, shift, pure, Except.mapError]
    refine ⟨?_, ?_⟩ <;> simp [Settled]
  simp only [hi, ha, ite_false, Shifted, shift, pure, bind, Except.mapError]
  refine ⟨?_, trivial⟩
  rw [show work + W + T.arity + T.index.work T.count + Q = work + T.arity + T.index.work T.count + Q + W by
    omega]

/-- The bucket test of a chain walk for `hash`. -/
def inBucket (T : MonomialTable) (hash : UInt64) (j : Nat) : Bool :=
  Index.bucket (T.hashAt j) T.index.capacity == Index.bucket hash T.index.capacity

/-- A bucket-chain walk for `hash` after `i` steps: the current link is the
chain entry below some `m` with `m + i ≤ count`. -/
def Walk (T : MonomialTable) (hash : UInt64) (link i : Nat) : Prop :=
  ∃ m, link = Index.top (inBucket T hash) m ∧ m + i ≤ T.count

theorem Walk.start {T : MonomialTable} {n : Nat} (h : TableValid T n) (hash : UInt64) :
    Walk T hash (T.index.head hash) 0 :=
  ⟨T.count, h.index.head_eq hash, by omega⟩

theorem Walk.lt {T : MonomialTable} {hash : UInt64} {link i : Nat} (hw : Walk T hash link i)
    (h0 : link ≠ 0) : link - 1 < T.count := by
  obtain ⟨m, rfl, hm⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, Index.top (inBucket T hash) m = j + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
  have := (Index.top_succ hj).1
  omega

theorem Walk.next {T : MonomialTable} {n : Nat} (h : TableValid T n) {hash : UInt64} {link i : Nat}
    (hw : Walk T hash link i) (h0 : link ≠ 0) : Walk T hash (T.index.next (link - 1)) (i + 1) := by
  obtain ⟨m, rfl, hm⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, Index.top (inBucket T hash) m = j + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
  obtain ⟨hjm, hpj, -⟩ := Index.top_succ hj
  refine ⟨j, ?_, by omega⟩
  rw [hj, Nat.add_sub_cancel, h.index.next_eq (by omega)]
  apply Index.top_congr
  intro k _
  simp only [inBucket] at hpj ⊢
  rw [beq_iff_eq.mp hpj]

theorem Walk.done {T : MonomialTable} {hash : UInt64} {link : Nat} (hw : Walk T hash link T.count) :
    link = 0 := by
  obtain ⟨m, rfl, hm⟩ := hw
  have : m = 0 := by omega
  subst this; have := Index.top_le (inBucket T hash) 0; omega

/-- A sufficient work bound for `internOwned`: validation, a full chain walk and
one append (reuse ends the walk early and skips the append). -/
def internWork (T : MonomialTable) : Nat :=
  T.arity + T.count * (1 + T.arity) + appendWork T

/-- Allowances under which `internOwned` exhausts nothing, from cumulative work `W`. -/
structure InternFit (T : MonomialTable) (W maxCount maxBytes maxWork : Nat) : Prop where
  count : T.count < maxCount
  bytes : T.bytes ≤ maxBytes
  peak : appendPeak T ≤ maxBytes
  work : W + internWork T ≤ maxWork

theorem shift_shift (a b : Nat) (r : InternResult) : shift a (shift b r) = shift (b + a) r := by
  rcases r with ⟨_ | _, T⟩ <;> simp [shift, Except.mapError, Nat.add_assoc]

theorem settled_shift (W : Nat) (r : InternResult) : Settled (shift W r) ↔ Settled r := by
  rcases r with ⟨_ | _, T⟩ <;> simp [shift, Except.mapError, Settled]

/-- Shifts from a common base compose. -/
theorem Shifted.compose {t W : Nat} {r₀ r₁ r₂ : InternResult} (h₁ : Shifted (t + W) r₁ r₀) (h₂ : Shifted t r₂ r₀) :
    Shifted W r₁ r₂ := by
  refine ⟨?_, ?_⟩
  · rw [h₁.1, h₂.1, shift_shift]
  · rw [h₂.1, settled_shift]; exact h₂.2

private theorem shape_work (T : MonomialTable) (W : Nat) : ({ T with work := W }).shape = T.shape := rfl
private theorem hashAt_work (T : MonomialTable) (W : Nat) : ({ T with work := W }).hashAt = T.hashAt := rfl
private theorem equal_work (T : MonomialTable) (W : Nat) : ({ T with work := W }).equal = T.equal := rfl
theorem bytes_work (T : MonomialTable) (W : Nat) : ({ T with work := W }).bytes = T.bytes := by rfl

/-- Invariant of the chain walks of two `internOwned` runs after `i` steps. -/
private def walkInv (T : MonomialTable) (W n : Nat) (key : UInt64) (i : Nat) (x y : Option InternResult × Nat × Nat) :
    Prop :=
  x.1 = none ∧ y.1 = none ∧ x.2.1 = y.2.1 + W ∧ x.2.2 = y.2.2 ∧ y.2.1 ≤ n + i * (1 + n) ∧
    Walk T key y.2.2 i

/-- Results of the chain walks of two `internOwned` runs. -/
private def walkRel (T : MonomialTable) (W n : Nat) (x y : Option InternResult × Nat × Nat) : Prop :=
  x.1 = y.1.map (shift W) ∧ (∀ r ∈ y.1, Settled r) ∧
    (y.1 = none → x.2.1 = y.2.1 + W ∧ x.2.2 = 0 ∧ y.2.2 = 0 ∧ y.2.1 ≤ n + T.count * (1 + n))

/-- Results of the coordinate scans of two `internOwned` runs. -/
private def scanRel (W : Nat) (x y : Option InternResult × Width × Nat × UInt64 × UInt64) : Prop :=
  x.2 = y.2 ∧ x.1 = y.1.map (shift W) ∧ ∀ r ∈ y.1, Settled r

set_option maxHeartbeats 1000000 in
theorem intern_shift {T : MonomialTable} {n : Nat} (hT : TableValid T n) {values : Array UInt64}
    (hs : values.size = n) {W mc mb mw mc' mb' mw' : Nat}
    (h₁ : InternFit T W mc mb mw) (h₂ : InternFit T 0 mc' mb' mw') :
    Shifted W (MonomialTable.internOwned { T with work := W } values mc mb mw)
      (MonomialTable.internOwned (zero T) values mc' mb' mw') := by
  have hshape : T.shape = true := TableValid.shape hT
  obtain rfl := hT.arity
  obtain ⟨hc, hb, hp, hw⟩ := h₁
  obtain ⟨hc', hb', hp', hw'⟩ := h₂
  simp only [internWork, appendWork] at hw hw'
  unfold MonomialTable.internOwned
  simp only [Id.run]
  have e1 : (values.size != T.arity) = false := by simp [hs]
  have e2 : ¬ W + values.size > mw := by omega
  have e3 : ¬ 0 + values.size > mw' := by omega
  have e4 : ¬ T.bytes > mb := by omega
  have e5 : ¬ T.bytes > mb' := by omega
  simp only [e1, shape_work, bytes_work, hshape, e2, e3, e4, e5, Bool.not_true, Bool.false_eq_true,
    ite_false]
  refine bind_shifted (scanRel W) (Loop.rel (fun _ x y => x = y ∧ x.1 = none) (scanRel W)
      (Nat.zero_le _) _ _ ⟨rfl, rfl⟩ ?_ ?_) ?_
  · intro i _ _ x y ⟨rfl, hx⟩
    split_ifs <;> simp_all [shift, Settled, scanRel, Except.mapError, Nat.add_comm]
  · intro x y ⟨rfl, hx⟩
    simp_all [scanRel]
  rintro ⟨oa, wa, da, ma, ha'⟩ ⟨ob, w, d, m, h⟩ ⟨e, e', hset⟩
  simp only [Prod.mk.injEq] at e e'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  subst e'
  cases ob with
  | some r => exact ⟨rfl, hset r rfl⟩
  | none =>
  simp only [Option.map_none]
  by_cases hd : da ≥ 2 ^ 64
  · simp only [hd, ite_true]
    refine ⟨?_, ?_⟩ <;> simp [Settled, shift, Loop.pure_id, Except.mapError, Nat.add_comm]
  simp only [hd, ite_false, hs]
  clear hset
  by_cases hbits : T.hashBits < 64 <;>
    [(rw [ite_eq_left hbits, ite_eq_left hbits]; generalize ha' &&& 1 <<< T.hashBits.toUInt64 - 1 = key);
     (rw [ite_eq_right hbits, ite_eq_right hbits]; generalize ha' = key)]
  all_goals
  · refine bind_shifted (walkRel T W T.arity) (Loop.rel (walkInv T W T.arity key) (walkRel T W T.arity)
      (Nat.zero_le _) _ _ ⟨rfl, rfl, by simp [Nat.add_comm], rfl, by simp, Walk.start hT key⟩ ?_ ?_) ?_
    · rintro i - hi ⟨ox, wx, lx⟩ ⟨oy, wy, ly⟩ ⟨hx, hy, hw1, hl, hb1, hwalk⟩
      simp only at hx hy hw1 hl hb1 hwalk
      subst hx hy hw1 hl
      have m1 : (i + 1) * (1 + T.arity) ≤ T.count * (1 + T.arity) := Nat.mul_le_mul_right _ hi
      simp only [Nat.add_mul, Nat.one_mul] at m1
      simp only [hashAt_work, equal_work]
      by_cases h0 : lx = 0
      · simp only [h0, beq_self_eq_true, ite_true, Loop.step_pure, Loop.step_done, walkRel]
        simp only [Option.map_none, Option.mem_def, reduceCtorEq, false_implies, implies_true,
          true_and, forall_const]
        omega
      have hn := hwalk.next hT h0
      have hl := hwalk.lt h0
      have h0' : (lx == 0) = false := by simpa using h0
      have f1 : ¬ wy + W + 1 > mw := by omega
      have f2 : ¬ wy + 1 > mw' := by omega
      have f3 : ¬ wy + W + 1 + T.arity > mw := by omega
      have f4 : ¬ wy + 1 + T.arity > mw' := by omega
      have f5 : ¬ lx - 1 ≥ T.count := by omega
      simp only [h0', Bool.false_eq_true, ite_false, f1, f2, f3, f4, f5]
      split_ifs
      all_goals first
        | omega
        | (simp_all [walkInv, walkRel, Settled, shift, Except.mapError, Nat.add_mul]; done)
        | (simp_all [walkInv, walkRel, Settled, shift, Except.mapError, Nat.add_mul]; omega)
    · rintro ⟨ox, wx, lx⟩ ⟨oy, wy, ly⟩ ⟨hx, hy, hw1, hl, hb1, hwalk⟩
      simp only at hx hy hw1 hl hb1 hwalk
      have := hwalk.done
      simp_all [walkRel]
    · rintro ⟨oa, wa', la⟩ ⟨ob, wb, lb⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      cases ob with
      | some r => subst h1; exact ⟨rfl, h2 r rfl⟩
      | none =>
        obtain ⟨rfl, rfl, rfl, hb2⟩ := h3 rfl
        subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        have := append_shift T wa da.toUInt64 ma key (fun i => values[i]!) 0 W wb mc mb mw mc' mb' mw'
          hc hc' hp hp' (by simp only [appendWork]; omega) (by simp only [appendWork]; omega)
        simp only [Nat.zero_add] at this
        exact this

end HexGroebnerTheory.Refines.Settle.Arena
