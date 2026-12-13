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

@[expose] public section

/-! The bounded chain search `Native.Monomial.searchPortable` on a valid arena
uses its allowance only to stop: with an allowance covering every visit of the
quantum it never stops for work or storage, and its result does not depend on
the allowance. -/

namespace HexGroebnerTheory.Refines.Settle.Arena
open Hex.Groebner

/-- The search state after `i` visits from walk position `k`. -/
private def searchInv (T : MonomialTable) (key : UInt64) (n k : Nat) (i : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ x.1 = none ∧ x.2.2 ≤ i * (1 + n) ∧ Walk T key x.2.1 (k + i)

/-- The search result: equal, and a hit, the end of the chain, or a walk
position `q` visits further. -/
private def searchRel (T : MonomialTable) (key : UInt64) (n k q : Nat)
    (x y : Option Native.Monomial.SearchResult × Nat × Nat) : Prop :=
  x = y ∧ (∀ r ∈ x.1, r.work ≤ q * (1 + n) ∧ (r.status = 1 ∨ (r.status = 2 ∧ r.link = 0))) ∧
    (x.1 = none → x.2.2 ≤ q * (1 + n) ∧ Walk T key x.2.1 (k + q))

/-- Two search results: equal, within the quantum's work, and a hit, the end
of the chain, or a walk position `q` visits further. -/
def SearchOut (T : MonomialTable) (key : UInt64) (n k q : Nat) (r r' : Native.Monomial.SearchResult) :
    Prop :=
  r = r' ∧ r.work ≤ q * (1 + n) ∧
    (r.status = 1 ∨ (r.status = 2 ∧ r.link = 0) ∨ (r.status = 0 ∧ Walk T key r.link (k + q)))

set_option maxHeartbeats 1000000 in
theorem search_eq {T : MonomialTable} {n : Nat} (hT : TableValid T n) (hn0 : 0 < n) (hn4 : n ≤ 4096)
    {key : UInt64} {link k q : Nat} (hw : Walk T key link k) (hq : q * n ≤ 4096) (hq' : q ≤ 4096)
    {P : ByteArray} (hP : P.size = n * 4 + 28) {A A' : Nat} (hA : q * (1 + n) ≤ A)
    (hA' : q * (1 + n) ≤ A') :
    SearchOut T key n k q
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 key
        link.toUInt64 q.toUInt64 T.exponents T.metadata T.index.links P A)
      (Native.Monomial.searchPortable T.width.bytes.toUInt8 n.toUInt64 T.count.toUInt64 key
        link.toUInt64 q.toUInt64 T.exponents T.metadata T.index.links P A') := by
  have hc := hT.count
  have hl : link ≤ T.count := by
    obtain ⟨m, rfl, hm⟩ := hw; have := Index.top_le (inBucket T key) m; omega
  have hwb : T.width.bytes = 1 ∨ T.width.bytes = 2 ∨ T.width.bytes = 4 := by
    cases T.width <;> simp [Width.bytes]
  have e1 : T.width.bytes.toUInt8.toNat = T.width.bytes := by
    rcases hwb with h | h | h <;> rw [h] <;> rfl
  have e2 : n.toUInt64.toNat = n := Table.toNat_toUInt64 (by omega)
  have e3 : T.count.toUInt64.toNat = T.count := Table.toNat_toUInt64 (by omega)
  have e4 : link.toUInt64.toNat = link := Table.toNat_toUInt64 (by omega)
  have e5 : q.toUInt64.toNat = q := Table.toNat_toUInt64 (by omega)
  have hlinks : T.index.links.size = T.count * 4 := by rw [hT.index.links]; omega
  unfold Native.Monomial.searchPortable
  simp only [Id.run, e1, e2, e3, e4, e5]
  have hval : ((T.width.bytes != 1 && T.width.bytes != 2 && T.width.bytes != 4) || n == 0 ||
      decide (n > 4096) || decide (T.count > 4294967295) || decide (link > 4294967295) ||
      decide (q > 4096) || decide (q * n > 4096) ||
      T.exponents.size != T.count * n * T.width.bytes || T.metadata.size != T.count * 24 ||
      T.index.links.size != T.count * 4 || P.size != n * 4 + 28) = false := by
    rw [hT.exponents, hT.metadata, hlinks, hP]
    rcases hwb with h | h | h <;> simp [h] <;> omega
  simp only [hval, Bool.false_eq_true, ite_false]
  refine Loop.bind_rel (searchRel T key n k q) _ (Loop.rel (searchInv T key n k) (searchRel T key n k q)
    (Nat.zero_le _) _ _ ⟨rfl, rfl, by simp, by simpa using hw⟩ ?_ ?_) ?_
  · rintro i - hi ⟨ox, lx, wx⟩ y ⟨rfl, hx, hb, hwalk⟩
    simp only at hx hb hwalk
    subst hx
    have m1 : (i + 1) * (1 + n) ≤ q * (1 + n) := Nat.mul_le_mul_right _ hi
    have m2 : (i + 1) * (1 + n) = i * (1 + n) + (1 + n) := by ring
    by_cases h0 : lx = 0
    · simp only [h0, beq_self_eq_true, ite_true, Loop.step_pure, Loop.step_done, searchRel]
      refine ⟨trivial, ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact ⟨by omega, by simp⟩
    have hn := hwalk.next hT h0
    have hl := hwalk.lt h0
    have h0' : (lx == 0) = false := by simpa using h0
    have f1 : ¬ wx + 1 > A := by omega
    have f2 : ¬ wx + 1 > A' := by omega
    have f3 : ¬ wx + 1 + n > A := by omega
    have f4 : ¬ wx + 1 + n > A' := by omega
    have f5 : ¬ lx - 1 ≥ T.count := by omega
    simp only [h0', Bool.false_eq_true, ite_false, f1, f2, f3, f4, f5, Table.next_eq]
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
