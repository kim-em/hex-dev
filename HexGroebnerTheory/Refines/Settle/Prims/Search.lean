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

/-! The bounded probe search `Native.Monomial.searchPortable` on a valid arena
uses its allowance only to stop: with an allowance covering every visit of the
quantum it never stops for work or storage, and its result does not depend on
the allowance. -/

namespace HexGroebnerTheory.Refines.Settle.Arena
open Hex.Groebner

private theorem capacity_eq (T : MonomialTable) : T.index.capacity = T.index.size / 8 := rfl

/-- The search state after `i` visits from walk position `k`. -/
private def searchInv (T : MonomialTable) (key : UInt64) (n k : Nat) (i : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ x.1 = none ∧ x.2.2 ≤ i * (1 + n) ∧ Walk T key x.2.1 (k + i)

/-- The search result: equal, and a hit, an empty bucket, or a walk position
`q` visits further. -/
private def searchRel (T : MonomialTable) (key : UInt64) (n k q : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ (∀ r ∈ x.1, r.work ≤ q * (1 + n) ∧ (r.status = 1 ∨ r.status = 2)) ∧
    (x.1 = none → x.2.2 ≤ q * (1 + n) ∧ Walk T key x.2.1 (k + q))

/-- Two search results: equal, within the quantum's work, and a hit, an empty
bucket, or a walk position `q` visits further. -/
def SearchOut (T : MonomialTable) (key : UInt64) (n k q : Nat) (r r' : Native.Monomial.SearchResult) :
    Prop :=
  r = r' ∧ r.work ≤ q * (1 + n) ∧
    (r.status = 1 ∨ r.status = 2 ∨ (r.status = 0 ∧ Walk T key r.link (k + q)))

/-- Bucket positions of a valid arena fit a machine word. -/
theorem cursor_lt64 {T : MonomialTable} {n : Nat} (h : TableValid T n) {b : Nat}
    (hb : b < T.index.capacity) : b < 2 ^ 64 := by
  have := h.index.bound
  have := h.count
  omega

set_option maxHeartbeats 1000000 in
theorem search_eq {T : MonomialTable} {n : Nat} (hT : TableValid T n) (hn0 : 0 < n) (hn4 : n ≤ 4096)
    (hcap : 0 < T.index.capacity) {key : UInt64} {link k q : Nat} (hw : Walk T key link k)
    (hq : q * n ≤ 4096) (hq' : q ≤ 4096)
    {P : ByteArray} (hP : P.size = n * 4 + 28) {A A' : Nat} (hA : q * (1 + n) ≤ A)
    (hA' : q * (1 + n) ≤ A') :
    SearchOut T key n k q
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 key
        link.toUInt64 q.toUInt64 T.exponents T.index P A)
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 key
        link.toUInt64 q.toUInt64 T.exponents T.index P A') := by
  have hc := hT.count
  have hc0 := count_pos hT hcap
  obtain ⟨hle, k2, hk2⟩ := hT.index.capacity hc0
  have hl : link < T.index.capacity := by
    obtain ⟨rfl, -⟩ := hw hcap; exact Index.pos_lt key hcap k
  have hwb : T.width.bytes = 1 ∨ T.width.bytes = 2 ∨ T.width.bytes = 4 := by
    cases T.width <;> simp [Width.bytes]
  have e1 : T.width.bytes.toUInt8.toNat = T.width.bytes := by
    rcases hwb with h | h | h <;> rw [h] <;> rfl
  have e2 : n.toUInt64.toNat = n := Table.toNat_toUInt64 (by omega)
  have e3 : T.count.toUInt64.toNat = T.count := Table.toNat_toUInt64 (by omega)
  have e4 : link.toUInt64.toNat = link := Table.toNat_toUInt64 (cursor_lt64 hT hl)
  have e5 : q.toUInt64.toNat = q := Table.toNat_toUInt64 (by omega)
  have hpow : T.index.capacity &&& (T.index.capacity - 1) = 0 := by
    rw [hk2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  rw [capacity_eq] at hcap hle hl hpow
  unfold Native.Monomial.searchPortable
  simp only [Id.run, e1, e2, e3, e4, e5]
  have hval : ((T.width.bytes != 1 && T.width.bytes != 2 && T.width.bytes != 4) || n == 0 ||
      decide (n > 4096) || T.count == 0 || decide (T.count > 4294967295) ||
      decide (q > 4096) || decide (q * n > 4096) ||
      T.exponents.size != T.count * n * T.width.bytes || T.index.size % 8 != 0 ||
      decide (T.index.size / 8 < T.count * 2) ||
      T.index.size / 8 &&& T.index.size / 8 - 1 != 0 || decide (link ≥ T.index.size / 8) ||
      P.size != n * 4 + 28) = false := by
    rw [hT.exponents, hP, hT.index.aligned, hpow]
    rcases hwb with h | h | h <;> simp [h] <;> omega
  simp only [hval, Bool.false_eq_true, ite_false]
  refine Loop.bind_rel (searchRel T key n k q) _ (Loop.rel (searchInv T key n k) (searchRel T key n k q)
    (Nat.zero_le _) _ _ ⟨rfl, rfl, by simp, by simpa using hw⟩ ?_ ?_) ?_
  · rintro i - hi ⟨ox, lx, wx⟩ y ⟨rfl, hx, hb, hwalk⟩
    simp only at hx hb hwalk
    subst hx
    have m1 : (i + 1) * (1 + n) ≤ q * (1 + n) := Nat.mul_le_mul_right _ hi
    have m2 : (i + 1) * (1 + n) = i * (1 + n) + (1 + n) := by ring
    have f1 : ¬ wx + 1 > A := by omega
    have f2 : ¬ wx + 1 > A' := by omega
    simp only [f1, f2, ite_false]
    by_cases h0 : T.index.entry lx = 0
    · have h0' : (Native.read T.index 4 (lx * 8) == 0) = true := by
        rw [← Index.entry_eq_read]; simpa using h0
      simp only [h0', ite_true, Loop.step_pure, Loop.step_done, searchRel]
      refine ⟨trivial, ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact ⟨by omega, by simp⟩
    rw [← capacity_eq] at hcap
    have hn := hwalk.next hT hcap h0
    have hlt := hwalk.lt hT hcap h0
    rw [Index.entry_eq_read] at h0 hlt
    have h0' : (Native.read T.index 4 (lx * 8) == 0) = false := by simpa using h0
    have f3 : ¬ wx + 1 + n > A := by omega
    have f4 : ¬ wx + 1 + n > A' := by omega
    have f5 : ¬ Native.read T.index 4 (lx * 8) - 1 ≥ T.count := by omega
    simp only [h0', Bool.false_eq_true, ite_false, f3, f4, f5]
    rw [capacity_eq] at hn
    split
    · exact ⟨rfl, rfl, by dsimp only; omega, by rw [← Nat.add_assoc]; exact hn⟩
    split
    · exact ⟨rfl, fun r hr => by cases hr; exact ⟨by dsimp only; omega, Or.inl rfl⟩, fun h => by cases h⟩
    · exact ⟨rfl, rfl, by dsimp only; omega, by rw [← Nat.add_assoc]; exact hn⟩
  · rintro ⟨ox, lx, wx⟩ y ⟨rfl, hx, hb, hwalk⟩
    simp_all [searchRel]
  · rintro ⟨ox, lx, wx⟩ y ⟨rfl, h1, h2⟩
    cases ox with
    | some r =>
      obtain ⟨a, b⟩ := h1 r rfl
      simp only [Loop.pure_id]
      exact ⟨rfl, a, b.elim Or.inl (fun b => Or.inr (Or.inl b))⟩
    | none =>
      obtain ⟨h3, h4⟩ := h2 rfl
      simp_all [SearchOut, Loop.pure_id]

end HexGroebnerTheory.Refines.Settle.Arena
