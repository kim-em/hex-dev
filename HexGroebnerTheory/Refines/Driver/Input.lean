/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Driver.Labelled
public import HexGroebnerTheory.Refines.Round.Input
public import HexGroebnerTheory.Refines.Round.Append
import all HexGroebner.Signature.F4
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Input

@[expose] public section

/-! The input exits of the labelled phase (`PLAN-refines-signature.md` §2.5,
E2).

`Signature.F4.input` normalizes the generators and eliminates them into the
reduced row echelon form, exactly as plain F4's input normalization does
(`echelon_holds`). It then returns the unit basis (`Round.Unit`), hands the
echelon form to plain F4 (`Driver.Handover`, from `Signature.F4.direct`), or
builds the labelled state at `.rounds`. `input_exit` states that every
successful labelled input step ends at `.rounds` or at an exit of
`Driver.Exit`; the `.rounds` case is `Contract.input`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner Computation Solve Refines.Round
open scoped Solve

variable {context : Context}

private theorem degree_frame {limits : Limits} {p : Hex.Groebner.Polynomial} {s : Workspace} :
    Holds ((Signature.F4.degree limits p).run s) (fun _ s' => Frame s s') (fun _ _ => True) := by
  unfold Signature.F4.degree
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  rw [Solve.holds_get_bind]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [holds_bind]
  refine holds_mono (holds_forIn' _ _ _ (fun _ _ w => w = s₁) (fun _ w => w = s₁) (fun _ _ => True)
    (fun _ _ _ w hw => by simp only [holds_pure]; exact hw) (fun _ _ h => h) s₁ rfl)
    (fun _ w hw => hw ▸ hf) (fun _ _ _ => trivial)

/-- `Signature.F4.direct` charges work only. -/
private theorem direct_frame {limits : Limits} {echelon : Array BasisElement} {s : Workspace} :
    Holds ((Signature.F4.direct context limits echelon).run s) (fun _ s' => Frame s s')
      (fun _ _ => True) := by
  unfold Signature.F4.direct
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  rw [Solve.holds_ite]
  split
  · exact hf
  rw [Solve.holds_get_bind]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [holds_bind]
  refine holds_mono (holds_forIn' _ _ _ (fun _ _ w => Frame s w) (fun _ w => Frame s w)
    (fun _ _ => True) (fun i _ b w hw => ?_) (fun _ _ h => h) s₁ hf) (fun r w hw => ?_)
    (fun _ _ _ => trivial)
  · rw [holds_bind]
    refine holds_mono (holds_forIn' _ _ _ (fun _ _ v => Frame s v) (fun _ v => Frame s v)
      (fun _ _ => True) (fun j _ c v hv => ?_) (fun _ _ h => h) w hw) (fun r v hv => ?_)
      (fun _ _ _ => trivial)
    · refine holds_spend_bind _ _ _ _ (fun v₁ hf₁ => ?_) (fun _ _ => trivial)
      rw [Solve.holds_ite]
      split <;> exact hf₁.trans hv
    · split <;> exact hv
  · split <;> exact hw

/-- **The echelon prefix.** Normalization, preprocessing and elimination of
the raw generators, as `Signature.F4.input` runs them, give a valid arena and
scratch and a basis spanning the input ideal, before the continuation `k`. -/
private theorem echelon_holds {α : Type} {limits : Limits} {raw : Array RawPolynomial}
    {s : Workspace} {Q : α → Workspace → Prop} (k : Array BasisElement → Hex.Groebner.Computation α)
    (hraw : ∀ r ∈ raw, RawValid context r)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (hk : ∀ echelon s', TableValid s'.table context.variables → Support.SupportValid s'.support →
      Basis context s'.table echelon →
      Ideal.span {x | x ∈ denotes context s'.table echelon} =
        Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)} →
      Holds ((k echelon).run s') Q (fun _ _ => True)) :
    Holds ((do
        spend limits raw.size
        let mut inputs := #[]
        for i in [:raw.size] do
          let p ← Polynomial.normalize context limits i raw[i]!
          let sugar ← Signature.F4.degree limits p
          if p.size != 0 then inputs := inputs.push ⟨p, sugar⟩
        let matrix ← SymbolicMatrix.prepare context limits #[] inputs
        let echelon ← matrix.eliminate context limits
        k echelon : Hex.Groebner.Computation α).run s) Q (fun _ _ => True) := by
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [holds_bind]
  refine holds_mono (Q := fun (st : Array BasisElement) w =>
      TableValid w.table context.variables ∧ w.support = s.support ∧
      (∀ t ∈ st, Canonical context w.table t.polynomial) ∧
      Ideal.span {x | x ∈ denotes context w.table st} =
        Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)})
    (holds_forIn' _ _ _ (fun xs (st : Array BasisElement) w =>
      ∃ k, xs = List.range' k (raw.size - k) ∧ k ≤ raw.size ∧
      TableValid w.table context.variables ∧ w.support = s.support ∧
      (∀ t ∈ st, Canonical context w.table t.polynomial) ∧
      Ideal.span {x | x ∈ denotes context w.table st} =
        Ideal.span {f | f ∈ (raw.toList.take k).map (denoteRaw context)}) _ (fun _ _ => True)
      ?_ ?_ s₁ ⟨0, rfl, Nat.zero_le _, hf.1 ▸ hT, hf.2, by simp, by simp [denotes]⟩) ?_
      (fun _ _ _ => trivial)
  · rintro x xs st w ⟨k, hk, hkr, hTw, hSw, hC, hI⟩
    have hlt : k < raw.size := by
      rcases Nat.lt_or_ge k raw.size with h | h
      · exact h
      · rw [Nat.sub_eq_zero_of_le h] at hk; simp at hk
    obtain ⟨rfl, rfl⟩ : x = k ∧ xs = List.range' (k + 1) (raw.size - (k + 1)) := by
      rw [show raw.size - k = (raw.size - (k + 1)) + 1 by omega, List.range'_succ] at hk
      simp only [List.cons.injEq] at hk
      exact ⟨hk.1, hk.2⟩
    rw [holds_bind]
    rcases hn : (Polynomial.normalize context limits x raw[x]!).run w with ⟨_ | p, w₁⟩
    · trivial
    have hrx : raw[x]! = raw[x] := getElem!_pos raw x hlt
    obtain ⟨hT₁, hx₁, hS₁, hp, hden⟩ := normalize_ok hTw (hrx ▸ hraw _ (Array.getElem_mem hlt)) hn
    rw [Solve.holds_ok, holds_bind]
    refine holds_mono degree_frame (fun sugar w₂ hf₂ => ?_) (fun _ _ _ => trivial)
    have hT₂ : w₂.table = w₁.table := hf₂.1
    have htake : (raw.toList.take (x + 1)).map (denoteRaw context) =
        (raw.toList.take x).map (denoteRaw context) ++ [denoteRaw context raw[x]] := by
      rw [List.take_add_one, List.map_append]; simp [hlt]
    have hold : denotes context w₂.table st = denotes context w.table st := by
      rw [hT₂]; exact denotes_extend hTw.arity hx₁ hC
    rw [Solve.holds_ite]
    split
    · refine ⟨x + 1, rfl, hlt, hT₂ ▸ hT₁, hf₂.2.trans (hS₁.trans hSw), fun t ht => ?_, ?_⟩
      · rcases Array.mem_push.mp ht with ht | rfl
        · exact hT₂ ▸ (hC t ht).extend hTw.arity hx₁
        · exact hT₂ ▸ hp
      · have e1 : denotes context w₂.table (st.push ⟨p, sugar⟩) =
            denotes context w.table st ++ [denoteRaw context raw[x]] := by
          rw [← hold]
          simp only [denotes, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          rw [hT₂, hden, hrx]
        rw [e1, htake, span_snoc, span_snoc, Ideal.span_insert, Ideal.span_insert, hI]
    · rename_i hz
      have hz : p.size = 0 := by simpa using hz
      refine ⟨x + 1, rfl, hlt, hT₂ ▸ hT₁, hf₂.2.trans (hS₁.trans hSw),
        fun t ht => hT₂ ▸ (hC t ht).extend hTw.arity hx₁, ?_⟩
      rw [hold, htake, span_snoc, ← hrx, ← hden, denotePoly_of_size context _ hz,
        Ideal.span_insert_zero, hI]
  · rintro st w ⟨k, hk, hkr, hTw, hSw, hC, hI⟩
    have : k = raw.size := by
      rcases Nat.lt_or_ge k raw.size with h | h
      · rw [show raw.size - k = (raw.size - (k + 1)) + 1 by omega, List.range'_succ] at hk; simp at hk
      · omega
    subst this
    refine ⟨hTw, hSw, hC, ?_⟩
    rw [hI, List.take_of_length_le (by simp)]
  rintro st w₂ ⟨hT₂, hS₂, hC₂, hI₂⟩
  rw [holds_bind]
  rcases hpr : (SymbolicMatrix.prepare context limits #[] st).run w₂ with ⟨_ | M, w₃⟩
  · trivial
  have hP := Preprocess.prepare_spec hT₂ (hS₂ ▸ hS) (by simp) hC₂ hpr
  rw [Solve.holds_ok]
  refine Refines.Round.holds_bind_ok fun out w₄ hel => ?_
  obtain ⟨hf₄, hE⟩ := eliminate_spec hP.valid hel
  have hA := hP.table.arity
  have hred : reducerPolys context w₃.table M = [] := by
    unfold reducerPolys
    rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro r hr
    have := (hP.reducer r (Array.mem_toList_iff.mp hr)).lt
    simp at this
  refine hk out w₄ (hf₄.1 ▸ hP.table) (hf₄.2 ▸ hP.support) (hf₄.1 ▸ hE.basis hA) ?_
  have hspan := hE.span
  rw [hred, List.nil_append, List.nil_append, hP.targets] at hspan
  rw [hf₄.1, ideal_eq_of_span hspan, denotes_extend hT₂.arity hP.extend hC₂, hI₂]

/-- `Signature.F4.input` ends at `.rounds`, or at the unit or handover exit. -/
private theorem input_spec {limits : Limits} {generators : Array RawPolynomial}
    {I : Workspace → Signature.Checkpoint → Prop} {s s' : Workspace} {policy : Bool}
    {cp : Signature.Checkpoint} (hraw : ∀ r ∈ generators, RawValid context r)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (h : (Signature.F4.input context limits generators policy).run s = (.ok cp, s')) :
    cp.phase = .rounds ∨ Exit context (generators.toList.map (denoteRaw context)) I s' cp := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp s' => cp.phase = .rounds ∨
    Exit context (generators.toList.map (denoteRaw context)) I s' cp) ?_ h
  unfold Signature.F4.input
  apply echelon_holds _ hraw hT hS
  intro echelon s₃ hT₃ hS₃ hB hI
  rw [Solve.holds_get_bind]
  split
  · rename_i g hg
    dsimp only
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · right
      show Round.Unit context _ s₃ #[g]
      have hm := Array.mem_of_find?_eq_some hg
      have hp := Array.find?_some hg
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
      have hc := hB.canonical g hm
      have hg0 : 0 < g.polynomial.size := Nat.pos_of_ne_zero hp.1
      have h1 := one_of_unit hT₃.coherent hc hg0 (hB.monic g hm) hp.2
      refine ⟨g, rfl, hT₃, hS₃, hc, hg0, h1, ?_⟩
      rw [← hI, ← h1]
      exact Ideal.subset_span (List.mem_map_of_mem (f := fun x : BasisElement =>
        denotePoly context s₃.table x.polynomial) (Array.mem_toList_iff.mpr hm))
  · dsimp only
    split
    · rw [holds_bind]
      refine holds_mono direct_frame (fun r s₄ hf₄ => ?_) (fun _ _ _ => trivial)
      split
      · rw [holds_bind]
        refine holds_modify (fun t => ⟨rfl, rfl⟩) (fun s₅ hf₅ => ?_)
        rw [holds_pure]
        right
        show Handover context _ s₅ echelon
        have hf := hf₅.trans hf₄
        exact ⟨hf.1 ▸ hT₃, hf.2 ▸ hS₃, hf.1 ▸ hB, fun _ => hf.1 ▸ hI⟩
      · repeat refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
        exact .inl rfl
    · repeat refine Refines.Round.holds_bind_ok fun _ _ _ => ?_
      exact .inl rfl

/-- **Labelled input exits.** A successful labelled step at `.input`, from a
valid arena and scratch, ends at `.rounds` or at an exit: the unit basis at
`.complete`, or the echelon form at `.handover`. -/
theorem input_exit {limits : Limits} {generators : Array RawPolynomial}
    {I : Workspace → Signature.Checkpoint → Prop} {s s' : Workspace}
    {cp cp' : Signature.Checkpoint} (hraw : ∀ r ∈ generators, RawValid context r)
    (hp : cp.phase = .input) (hT : TableValid s.table context.variables)
    (hS : Support.SupportValid s.support)
    (h : (Signature.F4.step context limits generators cp).run s = (.ok cp', s')) :
    cp'.phase = .rounds ∨ Exit context (generators.toList.map (denoteRaw context)) I s' cp' := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .rounds ∨
    Exit context (generators.toList.map (denoteRaw context)) I s' cp') ?_ h
  unfold Signature.F4.step
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  rw [hp]
  simp only []
  refine Refines.Round.holds_bind_ok fun cp₁ s₂ hin => ?_
  rw [holds_pure]
  have h := input_spec (I := I) hraw (hf.1 ▸ hT) (hf.2 ▸ hS) hin
  unfold Exit at h ⊢
  dsimp only
  cases hq : cp₁.phase <;> rw [hq] at h <;> simp only [] at h ⊢
  all_goals rcases h with h | h <;> first | exact .inl h | exact .inr h | simp

end HexGroebnerTheory.Refines.Driver

/--
info: 'HexGroebnerTheory.Refines.Driver.input_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Driver.input_exit
