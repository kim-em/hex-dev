/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Intern
public import HexGroebnerTheory.Refines.TableCombine
import all HexGroebner.Monomial
import all HexGroebner.Native
import all HexGroebner.MonomialIndex

@[expose] public section

/-! The bounded probe `Native.Monomial.searchPortable` on a valid arena uses
its allowance only to stop: with an allowance covering every visit of the
quantum it never stops for work or storage, and its result does not depend on
the allowance. -/

namespace HexGroebnerTheory.Refines.Settle.Arena
open Hex.Groebner

/-- The search state after `i` visits from probe step `k`. -/
private def searchInv (T : MonomialTable) (key : UInt64) (n k : Nat) (i : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ x.1 = none ∧ x.2.2 ≤ i * (1 + n) ∧ Table.Walk T key x.2.1 (k + i)

/-- A finished search passed `j ≤ q` occupied slots after step `k`, charging
at most `1 + n` per slot. -/
private def Visited (T : MonomialTable) (n k q : Nat) (r : Native.Monomial.SearchResult) : Prop :=
  ∃ j ≤ q, k + j ≤ T.count ∧ r.work ≤ j * (1 + n)

/-- The search result: equal, and a hit, an empty slot, or a probe position
`q` visits further. -/
private def searchRel (T : MonomialTable) (key : UInt64) (n k q : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ (∀ r ∈ x.1, Visited T n k q r ∧ (r.status = 1 ∨ r.status = 2)) ∧
    (x.1 = none → x.2.2 ≤ q * (1 + n) ∧ Table.Walk T key x.2.1 (k + q))

/-- Two search results: equal, and a hit or an empty slot after `j ≤ q`
occupied slots, or a probe position `q` visits further. -/
def SearchOut (T : MonomialTable) (key : UInt64) (n k q : Nat) (r r' : Native.Monomial.SearchResult) :
    Prop :=
  r = r' ∧ ∃ j ≤ q, k + j ≤ T.count ∧ r.work ≤ j * (1 + n) ∧
    (r.status = 1 ∨ r.status = 2 ∨ (r.status = 0 ∧ j = q ∧ Table.Walk T key r.pos (k + q)))

set_option maxHeartbeats 1000000 in
theorem search_eq {T : MonomialTable} {n : Nat} (hT : TableValid T n) (hn0 : 0 < n) (hn4 : n ≤ 4096)
    (hc0 : 0 < T.count) {key tag : UInt64} {pos k q : Nat} (hw : Table.Walk T key pos k) (hq : q * n ≤ 4096)
    (hq' : q ≤ 4096) {P : ByteArray} (hP : P.size = n * 4 + 28) {A A' : Nat} (hA : q * (1 + n) ≤ A)
    (hA' : q * (1 + n) ≤ A') :
    SearchOut T key n k q
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 tag
        pos.toUInt64 q.toUInt64 T.exponents T.index.slots P A)
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 tag
        pos.toUInt64 q.toUInt64 T.exponents T.index.slots P A') := by
  have hc := hT.count
  have hwb : T.width.bytes = 1 ∨ T.width.bytes = 2 ∨ T.width.bytes = 4 := by
    cases T.width <;> simp [Width.bytes]
  have e1 : T.width.bytes.toUInt8.toNat = T.width.bytes := by
    rcases hwb with h | h | h <;> rw [h] <;> rfl
  have e2 : n.toUInt64.toNat = n := Table.toNat_toUInt64 (by omega)
  have e3 : T.count.toUInt64.toNat = T.count := Table.toNat_toUInt64 (by omega)
  have e4 : pos.toUInt64.toNat = pos := Table.toNat_toUInt64 (hw.lt hT)
  have e5 : q.toUInt64.toNat = q := Table.toNat_toUInt64 (by omega)
  have hcap : 0 < T.index.capacity := by have := (hT.index.capacity hc0).1; omega
  have hsz : T.index.slots.size % 8 = 0 := by rw [hT.index.size, Nat.mul_mod_right]
  have hpos := hw.slot hT hc0
  unfold Native.Monomial.searchPortable
  simp only [Id.run, e1, e2, e3, e4, e5]
  have hval : ((T.width.bytes != 1 && T.width.bytes != 2 && T.width.bytes != 4) || n == 0 ||
      decide (n > 4096) || decide (T.count > 4294967295) || T.index.slots.size % 8 != 0 ||
      decide (pos ≥ T.index.slots.size / 8) || decide (q > 4096) || decide (q * n > 4096) ||
      T.exponents.size != T.count * n * T.width.bytes || P.size != n * 4 + 28) = false := by
    have : pos < T.index.slots.size / 8 := hpos
    rw [hT.exponents, hP, hsz]
    rcases hwb with h | h | h <;> simp [h] <;> omega
  simp only [hval, Bool.false_eq_true, ite_false]
  refine Loop.bind_rel (searchRel T key n k q) _ (Loop.rel (searchInv T key n k) (searchRel T key n k q)
    (Nat.zero_le _) _ _ ⟨rfl, rfl, by simp, by simpa using hw⟩ ?_ ?_) ?_
  · rintro i - hi ⟨ox, px, wx⟩ y ⟨rfl, hx, hb, hwalk⟩
    simp only at hx hb hwalk
    subst hx
    have m1 : (i + 1) * (1 + n) ≤ q * (1 + n) := Nat.mul_le_mul_right _ hi
    have m2 : (i + 1) * (1 + n) = i * (1 + n) + (1 + n) := by ring
    have hpx := hwalk.slot hT hc0
    rw [Table.read_entry T hpx]
    by_cases h0 : T.index.entry px = 0
    · simp only [h0, beq_self_eq_true, ite_true, Loop.step_pure, Loop.step_done, searchRel]
      refine ⟨trivial, ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact ⟨⟨i, by omega, hwalk.le hT, by dsimp only; omega⟩, by simp⟩
    have hn := hwalk.next h0
    have hle := hn.le hT
    have hl := Table.entry_lt hT h0
    have h0' : (T.index.entry px == 0) = false := by simpa using h0
    have f1 : ¬ wx + 1 > A := by omega
    have f2 : ¬ wx + 1 > A' := by omega
    have f3 : ¬ wx + 1 + n > A := by omega
    have f4 : ¬ wx + 1 + n > A' := by omega
    have f5 : ¬ T.index.entry px - 1 ≥ T.count := by omega
    simp only [h0', Bool.false_eq_true, ite_false, f1, f2, f3, f4, f5]
    split
    · exact ⟨rfl, rfl, by dsimp only; omega, by rw [← Nat.add_assoc]; exact hn⟩
    split
    · exact ⟨rfl, fun r hr => by cases hr; exact ⟨⟨i + 1, hi, by omega, by dsimp only; omega⟩, Or.inl rfl⟩,
        fun h => by cases h⟩
    · exact ⟨rfl, rfl, by dsimp only; omega, by rw [← Nat.add_assoc]; exact hn⟩
  · rintro ⟨ox, px, wx⟩ y ⟨rfl, hx, hb, hwalk⟩
    simp_all [searchRel]
  · rintro ⟨ox, px, wx⟩ y ⟨rfl, h1, h2⟩
    cases ox with
    | some r =>
      obtain ⟨⟨j, hj, hk, hwk⟩, b⟩ := h1 r rfl
      simp only [Loop.pure_id]
      exact ⟨rfl, j, hj, hk, hwk, b.elim Or.inl (fun b => Or.inr (Or.inl b))⟩
    | none =>
      obtain ⟨h3, h4⟩ := h2 rfl
      simp only [Loop.pure_id]
      exact ⟨rfl, q, Nat.le_refl _, h4.le hT, h3, Or.inr (Or.inr ⟨rfl, rfl, h4⟩)⟩

end HexGroebnerTheory.Refines.Settle.Arena
