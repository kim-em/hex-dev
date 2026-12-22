/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebner.Signature.Symbolic
import all HexGroebner.Signature.Symbolic
import all HexGroebner.Signature.Basic

@[expose] public section

/-! The rewrite criterion of `prepare`: `rewriter` returns a member of the
index of the signature whose Schreyer monomial divides it, of maximal rank
among those members (`rewriter_spec`). -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Refines.Queue

section Scan
open Native.Rewrite

variable {table : MonomialTable} {order : TermOrder} {schreyer : ByteArray} {rank : Array ℕ}
  {target : ℕ}

/-- The scan's choice after the members `pref`: a member of largest rank among
those whose Schreyer monomial divides the target, or `none` when there is none. -/
private def Inv (table : MonomialTable) (schreyer : ByteArray) (rank : Array ℕ) (target : ℕ)
    (pref : List ℕ) (r : Option ℕ) : Prop :=
  let D := fun x => table.divides (Packed.read .u32 schreyer x).toNat target = true
  (∀ k, r = some k → k ∈ pref ∧ D k ∧ ∀ y ∈ pref, D y → rank[y]! ≤ rank[k]!) ∧
    (r = none → ∀ y ∈ pref, ¬ D y)

private theorem step_inv {pref : List ℕ} {r : Option ℕ} (x : ℕ)
    (h : Inv table schreyer rank target pref r) :
    Inv table schreyer rank target (pref ++ [x]) (step table order schreyer rank target r x) := by
  obtain ⟨hsome, hnone⟩ := h
  by_cases hd : table.divides (Packed.read .u32 schreyer x).toNat target = true
  · rcases r with _ | old
    · have e : step table order schreyer rank target none x = some x := by
        simp [step, hd]
      rw [e]
      refine ⟨fun k hk => ?_, fun h0 => by simp at h0⟩
      simp only [Option.some.injEq] at hk; subst hk
      refine ⟨by simp, hd, fun y hy hdy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact absurd hdy (hnone rfl y hy)
      · simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
    · obtain ⟨ho1, ho2, ho3⟩ := hsome old rfl
      by_cases hgt : (rank[x]! > rank[old]! || (rank[x]! == rank[old]! &&
          table.compare order (Packed.read .u32 schreyer x).toNat
            (Packed.read .u32 schreyer old).toNat == .gt)) = true
      · have e : step table order schreyer rank target (some old) x = some x := by
          unfold step; simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [hgt, ↓reduceIte]
        rw [e]
        have hge : rank[old]! ≤ rank[x]! := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hgt
          omega
        refine ⟨fun k hk => ?_, fun h0 => by simp at h0⟩
        simp only [Option.some.injEq] at hk; subst hk
        refine ⟨by simp, hd, fun y hy hdy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact (ho3 y hy hdy).trans hge
        · simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
      · have e : step table order schreyer rank target (some old) x = some old := by
          unfold step; simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        rw [e]
        have hle : rank[x]! ≤ rank[old]! := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
            not_and] at hgt
          omega
        refine ⟨fun k hk => ?_, fun h0 => by simp at h0⟩
        simp only [Option.some.injEq] at hk; subst hk
        refine ⟨List.mem_append_left _ ho1, ho2, fun y hy hdy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact ho3 y hy hdy
        · simp only [List.mem_singleton] at hy; subst hy; exact hle
  · have e : step table order schreyer rank target r x = r := by
      simp [step, hd]
    rw [e]
    refine ⟨fun k hk => ?_, fun h0 y hy => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hsome k hk
      refine ⟨List.mem_append_left _ h1, h2, fun y hy hdy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact h3 y hy hdy
      · simp only [List.mem_singleton] at hy; subst hy; exact absurd hdy hd
    · rcases List.mem_append.1 hy with hy | hy
      · exact hnone h0 y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hd

private theorem foldl_inv (l : List ℕ) : ∀ (pref : List ℕ) (r : Option ℕ),
    Inv table schreyer rank target pref r →
    Inv table schreyer rank target (pref ++ l) (l.foldl (step table order schreyer rank target) r) := by
  induction l with
  | nil => intro pref r h; simpa using h
  | cons x l ih =>
    intro pref r h
    have := ih (pref ++ [x]) _ (step_inv (order := order) x h)
    simpa using this

/-- A member returned by the scan has a Schreyer monomial dividing the target
and the largest rank among the members whose Schreyer monomials divide it. -/
theorem scan_spec {members : Array ℕ} {k : ℕ}
    (h : scan table order members schreyer rank target = some k) :
    k ∈ members ∧ table.divides (Packed.read .u32 schreyer k).toNat target = true ∧
      ∀ x ∈ members, table.divides (Packed.read .u32 schreyer x).toNat target = true →
        rank[x]! ≤ rank[k]! := by
  unfold scan scanPortable at h
  rw [← Array.foldl_toList] at h
  obtain ⟨hsome, -⟩ := foldl_inv (order := order) (schreyer := schreyer) (rank := rank)
    (target := target) (table := table) members.toList [] none ⟨by simp, by simp⟩
  obtain ⟨h1, h2, h3⟩ := hsome k (by simpa using h)
  exact ⟨by simpa using h1, h2, fun x hx => h3 x (by simpa using hx)⟩

/-- The scan returns a member when some member's Schreyer monomial divides the
target. -/
theorem scan_some {members : Array ℕ}
    (h : ∃ x ∈ members, table.divides (Packed.read .u32 schreyer x).toNat target = true) :
    ∃ k, scan table order members schreyer rank target = some k := by
  unfold scan scanPortable
  rw [← Array.foldl_toList]
  obtain ⟨-, hnone⟩ := foldl_inv (order := order) (schreyer := schreyer) (rank := rank)
    (target := target) (table := table) members.toList [] none ⟨by simp, by simp⟩
  cases hr : List.foldl (step table order schreyer rank target) none members.toList with
  | none =>
    obtain ⟨x, hx, hd⟩ := h
    exact absurd hd (hnone hr x (by simpa using hx))
  | some k => exact ⟨k, rfl⟩

end Scan

theorem rewriter_spec {context : Context} {limits : Limits} {state : State} {a : Sig}
    {w w' : Workspace} {k : ℕ}
    (h : (rewriter context limits state a).run.run w = (.ok k, w')) :
    WorkOnly w w' ∧ ∃ members, state.members[a.index]? = some members ∧ k ∈ members ∧
      w.table.divides (state.labels.schreyerAt k) a.schreyer = true ∧
      ∀ x ∈ members, w.table.divides (state.labels.schreyerAt x) a.schreyer = true →
        state.rank[x]! ≤ state.rank[k]! := by
  unfold rewriter at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  rcases hm : state.members[a.index]? with _ | members
  · rw [hm] at h; exact nomatch h
  rw [hm] at h
  simp only [bind_ok] at h
  obtain ⟨_, w1, hsp, h⟩ := h
  split at h
  · rename_i k' hk
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(spend_workOnly hsp).1, members, rfl, by simpa only [Labels.schreyerAt] using scan_spec hk⟩
  · exact nomatch h

end HexGroebnerTheory.Refines.Signature
