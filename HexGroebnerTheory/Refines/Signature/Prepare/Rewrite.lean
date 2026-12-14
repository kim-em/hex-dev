/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Queue
public import HexGroebner.Signature.Symbolic
import all HexGroebner.Signature.Symbolic

@[expose] public section

/-! The rewrite criterion of `prepare`: `rewriter` returns a member of the
index of the signature whose Schreyer monomial divides it, of maximal rank
among those members (`rewriter_spec`). -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Refines.Queue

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
  obtain ⟨_, w1, hsp, res, w2, hloop, h⟩ := h
  rw [← Array.forIn_toList] at hloop
  have inv := forIn_inv (fun pref (r : Option ℕ) t => t = w1 ∧
      (∀ k, r = some k → k ∈ pref ∧
        w.table.divides (state.labels.schreyerAt k) a.schreyer = true ∧
        ∀ x ∈ pref, w.table.divides (state.labels.schreyerAt x) a.schreyer = true →
          state.rank[x]! ≤ state.rank[k]!) ∧
      (r = none → ∀ x ∈ pref, w.table.divides (state.labels.schreyerAt x) a.schreyer ≠ true))
    ?_ ⟨rfl, by simp, by simp⟩ hloop
  · obtain ⟨rfl, hsome, -⟩ := inv
    rcases res with _ | k'
    · exact nomatch h
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hk, hd, hmax⟩ := hsome _ rfl
    exact ⟨(spend_workOnly hsp).1, members, rfl, Array.mem_toList_iff.1 hk, hd,
      fun x hx => hmax x (Array.mem_toList_iff.2 hx)⟩
  intro pref x suff _ r t r' t' ⟨rfl, hsome, hnone⟩ hbody
  split at hbody
  · rename_i hnd
    simp only [pure_ok] at hbody
    obtain ⟨rfl, rfl⟩ := hbody
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hnd
    refine ⟨rfl, fun k hk => ?_, fun h0 y hy => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hsome k hk
      refine ⟨List.mem_append_left _ h1, h2, fun y hy hdy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact h3 y hy hdy
      · simp only [List.mem_singleton] at hy; subst hy; simp [hnd] at hdy
    · rcases List.mem_append.1 hy with hy | hy
      · exact hnone h0 y hy
      · simp only [List.mem_singleton] at hy; subst hy; simp [hnd]
  · rename_i hdx
    have hdx : w.table.divides (state.labels.schreyerAt x) a.schreyer = true := by
      simpa using hdx
    rcases r with _ | old
    · have hr : (none : Option ℕ) = none := rfl
      simp only [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨rfl, fun k hk => ?_, fun h0 => by simp at h0⟩
      simp only [Option.some.injEq] at hk; subst hk
      refine ⟨by simp, hdx, fun y hy hdy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact absurd hdy (hnone hr y hy)
      · simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
    · have hr : some old = some old := rfl
      obtain ⟨ho1, ho2, ho3⟩ := hsome old hr
      dsimp only at hbody
      split at hbody
      · rename_i hgt
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        have hge : state.rank[old]! ≤ state.rank[x]! := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hgt
          omega
        refine ⟨rfl, fun k hk => ?_, fun h0 => by simp at h0⟩
        simp only [Option.some.injEq] at hk; subst hk
        refine ⟨by simp, hdx, fun y hy hdy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact (ho3 y hy hdy).trans hge
        · simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
      · rename_i hgt
        simp only [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        have hle : state.rank[x]! ≤ state.rank[old]! := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
            not_and] at hgt
          omega
        refine ⟨rfl, fun k hk => ?_, fun h0 => by simp at h0⟩
        simp only [Option.some.injEq] at hk; subst hk
        refine ⟨List.mem_append_left _ ho1, ho2, fun y hy hdy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact ho3 y hy hdy
        · simp only [List.mem_singleton] at hy; subst hy; exact hle

end HexGroebnerTheory.Refines.Signature
