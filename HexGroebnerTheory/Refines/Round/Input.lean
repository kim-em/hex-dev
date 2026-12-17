/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Commit
public import HexGroebnerTheory.Refines.Preprocess
import all HexGroebner.F4
import all HexGroebnerTheory.Refines.Round.Basic
import all HexGroebnerTheory.Refines.Round.Install

@[expose] public section

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Solve
open scoped Solve

variable {context : Context}

/-- A list inside the `K`-span of another generates a smaller ideal. -/
theorem ideal_le_of_mem {L L' : List (Poly context)}
    (h : ∀ x ∈ L, x ∈ HexGroebnerTheory.span L') :
    Ideal.span {x | x ∈ L} ≤ Ideal.span {x | x ∈ L'} := by
  rw [Ideal.span_le]
  intro x hx
  refine (Submodule.span_le (p := (Ideal.span {x | x ∈ L'}).restrictScalars (Rows.K context.field))).mpr
    ?_ (h x hx)
  intro y hy
  exact Ideal.subset_span hy

/-- Equal `K`-spans generate equal ideals. -/
theorem ideal_eq_of_span {L L' : List (Poly context)}
    (h : HexGroebnerTheory.span L = HexGroebnerTheory.span L') :
    Ideal.span {x | x ∈ L} = Ideal.span {x | x ∈ L'} :=
  le_antisymm (ideal_le_of_mem fun _ hx => h ▸ Submodule.subset_span hx)
    (ideal_le_of_mem fun _ hx => h.symm ▸ Submodule.subset_span hx)

theorem span_snoc (L : List (Poly context)) (a : Poly context) :
    Ideal.span {x | x ∈ L ++ [a]} = Ideal.span (insert a {x | x ∈ L}) := by
  congr 1; ext x; simp [or_comm]

/-- The new rows of an elimination have pairwise distinct leading identifiers. -/
theorem _root_.HexGroebnerTheory.Refines.Solve.Eliminated.distinct {T : MonomialTable} {M : SymbolicMatrix} {out : Array BasisElement}
    (h : Eliminated context T M out) (hT : T.arity = context.variables) :
    ∀ i < out.size, ∀ j < out.size, Index.lead out i = Index.lead out j → i = j := by
  have hp := (h.echelon.distinct.sublist (List.sublist_append_right _ _))
  unfold denotes at hp
  rw [List.pairwise_map] at hp
  have key : ∀ i j (hi : i < out.size) (hj : j < out.size), i < j →
      Index.lead out i ≠ Index.lead out j := by
    intro i j hi hj hij he
    have := List.pairwise_iff_getElem.mp hp i j (by simpa using hi) (by simpa using hj) hij
    simp only [Array.getElem_toList] at this
    apply this
    have ci := h.canonical _ (Array.getElem_mem hi)
    have cj := h.canonical _ (Array.getElem_mem hj)
    rw [ci.degree hT (h.nonzero _ (Array.getElem_mem hi)), cj.degree hT (h.nonzero _ (Array.getElem_mem hj))]
    unfold Index.lead at he
    rw [getElem!_pos out i hi, getElem!_pos out j hj] at he
    rw [he]
  intro i hi j hj he
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd he (key i j hi hj hij)
  · rfl
  · exact absurd he.symm (key j i hj hi hij)

/-- The new rows of an elimination form a basis in the sense of the driver invariant. -/
theorem _root_.HexGroebnerTheory.Refines.Solve.Eliminated.basis {T : MonomialTable} {M : SymbolicMatrix} {out : Array BasisElement}
    (h : Eliminated context T M out) (hT : T.arity = context.variables) : Basis context T out :=
  ⟨h.canonical, h.nonzero, h.monic, h.distinct hT⟩

private theorem degree_spec {limits : Limits} {p : Hex.Groebner.Polynomial} {s : Workspace} :
    Holds ((F4.degree limits p).run s) (fun _ s' => Frame s s') (fun _ _ => True) := by
  unfold F4.degree
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  rw [Solve.holds_get_bind]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [holds_bind]
  refine holds_mono (holds_forIn' _ _ _ (fun _ _ w => w = s₁) (fun _ w => w = s₁) (fun _ _ => True)
    (fun _ _ _ w hw => by simp only [holds_pure]; exact hw) (fun _ _ h => h) s₁ rfl) (fun _ w hw => hw ▸ hf) (fun _ _ _ => trivial)

private theorem reduceInput_spec {limits : Limits} {raw : Array RawPolynomial} {s s' : Workspace}
    {out : Array Hex.Groebner.Polynomial × Array BasisElement}
    (hraw : ∀ r ∈ raw, RawValid context r) (hT : TableValid s.table context.variables)
    (hS : Support.SupportValid s.support)
    (h : (F4.reduceInput context limits raw).run s = (.ok out, s')) :
    TableValid s'.table context.variables ∧ Support.SupportValid s'.support ∧
      Basis context s'.table out.2 ∧
      Ideal.span {x | x ∈ denotes context s'.table out.2} =
        Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)} := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun out s' => TableValid s'.table context.variables ∧
    Support.SupportValid s'.support ∧ Basis context s'.table out.2 ∧
      Ideal.span {x | x ∈ denotes context s'.table out.2} =
        Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)}) ?_ h
  unfold F4.reduceInput
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [holds_bind]
  refine holds_mono (Q := fun (st : Array Hex.Groebner.Polynomial × Array BasisElement) w =>
      TableValid w.table context.variables ∧ w.support = s.support ∧
      (∀ t ∈ st.2, Canonical context w.table t.polynomial) ∧
      Ideal.span {x | x ∈ denotes context w.table st.2} =
        Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)})
    (holds_forIn' _ _ _ (fun xs (st : Array Hex.Groebner.Polynomial × Array BasisElement) w =>
      ∃ k, xs = List.range' k (raw.size - k) ∧ k ≤ raw.size ∧
      TableValid w.table context.variables ∧ w.support = s.support ∧
      (∀ t ∈ st.2, Canonical context w.table t.polynomial) ∧
      Ideal.span {x | x ∈ denotes context w.table st.2} =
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
    refine holds_mono degree_spec (fun sugar w₂ hf₂ => ?_) (fun _ _ _ => trivial)
    have hT₂ : w₂.table = w₁.table := hf₂.1
    have htake : (raw.toList.take (x + 1)).map (denoteRaw context) =
        (raw.toList.take x).map (denoteRaw context) ++ [denoteRaw context raw[x]] := by
      rw [List.take_add_one, List.map_append]; simp [hlt]
    have hold : denotes context w₂.table st.2 = denotes context w.table st.2 := by
      rw [hT₂]; exact denotes_extend hTw.arity hx₁ hC
    rw [Solve.holds_ite]
    split
    · rename_i hne
      refine ⟨x + 1, rfl, hlt, hT₂ ▸ hT₁, hf₂.2.trans (hS₁.trans hSw), fun t ht => ?_, ?_⟩
      · rcases Array.mem_push.mp ht with ht | rfl
        · exact hT₂ ▸ (hC t ht).extend hTw.arity hx₁
        · exact hT₂ ▸ hp
      · have e1 : denotes context w₂.table (st.2.push ⟨p, sugar⟩) =
            denotes context w.table st.2 ++ [denoteRaw context raw[x]] := by
          rw [← hold]
          simp only [denotes, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          rw [hT₂, hden, hrx]
        rw [e1, htake, span_snoc, span_snoc, Ideal.span_insert, Ideal.span_insert, hI]
    · rename_i hz
      have hz : p.size = 0 := by simpa using hz
      refine ⟨x + 1, rfl, hlt, hT₂ ▸ hT₁, hf₂.2.trans (hS₁.trans hSw),
        fun t ht => hT₂ ▸ (hC t ht).extend hTw.arity hx₁, ?_⟩
      rw [hold, htake, span_snoc, ← hrx, ← hden, denotePoly_of_size context _ hz, Ideal.span_insert_zero, hI]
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
  rcases hpr : (SymbolicMatrix.prepare context limits #[] st.2).run w₂ with ⟨_ | M, w₃⟩
  · trivial
  have hP := Preprocess.prepare_spec hT₂ (hS₂ ▸ hS) (by simp) hC₂ hpr
  rw [Solve.holds_ok, holds_bind]
  rcases hel : (SymbolicMatrix.eliminate context limits M).run w₃ with ⟨_ | out, w₄⟩
  · trivial
  obtain ⟨hf₄, hE⟩ := eliminate_spec hP.valid hel
  rw [Solve.holds_ok]
  have hA := hP.table.arity
  have hred : reducerPolys context w₃.table M = [] := by
    unfold reducerPolys
    rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro r hr
    have := (hP.reducer r (Array.mem_toList_iff.mp hr)).lt
    simp at this
  rw [holds_pure, hf₄.1, hf₄.2]
  refine ⟨hP.table, hP.support, hE.basis hA, ?_⟩
  have hspan := hE.span
  rw [hred, List.nil_append, List.nil_append, hP.targets] at hspan
  rw [ideal_eq_of_span hspan, denotes_extend hT₂.arity hP.extend hC₂, hI₂]

/-- The initial workspace of `computeWith` has a valid empty arena and valid scratch. -/
theorem initial_valid (statistics : Statistics) :
    TableValid ({ table := { arity := context.variables }, statistics } : Workspace).table context.variables ∧
      Support.SupportValid ({ table := { arity := context.variables }, statistics } : Workspace).support :=
  ⟨TableValid.empty _, Support.valid_empty⟩

/-- **Start from an autoreduced basis.** From a valid arena and support
scratch and a basis spanning `Ideal.span F`, a successful `F4.restart` (that is,
`F4.start`) returns either a `.pairs` checkpoint satisfying the driver invariant
or the unit exit, with an empty reducer cache. -/
theorem restart_spec {limits : Limits} {F : List (Poly context)} {basis : Array BasisElement}
    {s s' : Workspace} {cp : F4.Checkpoint}
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (hB : Basis context s.table basis)
    (hI : Ideal.span {x | x ∈ denotes context s.table basis} = Ideal.span {f | f ∈ F})
    (h : (F4.restart context limits basis).run s = (.ok cp, s')) :
    cp.cache = .empty ∧
      ((cp.phase = .pairs ∧ Inv context F s' cp) ∨
        (cp.phase = .complete ∧ Unit context F s' cp.basis)) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp s' => cp.cache = .empty ∧
      ((cp.phase = .pairs ∧ Inv context F s' cp) ∨
        (cp.phase = .complete ∧ Unit context F s' cp.basis))) ?_ h
  have hA := hT.arity
  unfold F4.restart F4.start
  rw [holds_bind]
  refine holds_mono (unit_spec (limits := limits) (basis := basis) (s := s)) ?_ (fun _ _ _ => trivial)
  rintro r s₂ ⟨hf₂, hr⟩
  cases r with
  | some g =>
    obtain ⟨hg, hg0, hdeg⟩ := hr g rfl
    simp only []
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
      have hc := hB.canonical g hg
      have h1 := one_of_unit hT.coherent hc hg0 (hB.monic g hg) hdeg
      refine ⟨g, rfl, hf₂.1 ▸ hT, hf₂.2 ▸ hS, hf₂.1 ▸ hc, hg0, hf₂.1 ▸ h1, ?_⟩
      rw [← hI, ← h1]
      exact Ideal.subset_span (List.mem_map_of_mem (f := fun x : BasisElement =>
        denotePoly context s.table x.polynomial) (Array.mem_toList_iff.mpr hg))
  | none =>
    simp only []
    rw [holds_bind]
    rcases hi : (F4.install context limits basis {} 0).run s₂ with ⟨_ | Q, s₃⟩
    · trivial
    have hT₂ : s₂.table = s.table := hf₂.1
    have hc := install_spec (s := s₂) hT hB (Nat.zero_le _) ⟨hT₂ ▸ hT, hT₂ ▸ Extends.refl _, rfl,
      ⟨fun _ _ => 0, Coverage.inv_empty _ _ _⟩, by simp [PairHeap.toMultiset], by simp, by simp⟩ hi
    refine ⟨rfl, .inl ⟨rfl, ?_⟩⟩
    obtain ⟨lev', hcov'⟩ := hc.queue
    have hx := hc.extend
    have hlm : ∀ i < basis.size, lm context s₃.table basis i = lm context s.table basis i :=
      fun i hi => lm_extend hB hA hx hi
    refine ⟨hc.table, hc.support ▸ hf₂.2 ▸ hS, Cache.Valid.empty _ _, hB.extend hA hx,
      fun p hp => ?_, ?_, fun k hk => ?_, ⟨lev', hcov'.congr hlm⟩, hc.leads⟩
    · obtain ⟨hl, hr⟩ := hcov'.heap p hp
      obtain ⟨h1, h2⟩ := hc.lcm p hp
      exact ⟨h1, by rw [hlm _ (by omega), hlm _ hr]; exact h2⟩
    · simp only []
      rw [denotes_extend hA hx hB.canonical, hI]
    · obtain ⟨h1, h2⟩ := hcov'.resolved k hk
      exact Resolved.extend hA hx hB.canonical (Nat.lt_trans h1 h2) h2 (hc.resolved k hk)

/-- **Input normalization.** From valid raw generators and a workspace with a
valid arena and support scratch, a successful `F4.inputBasis` returns either a
`.pairs` checkpoint satisfying the driver invariant or the unit exit, with an
empty reducer cache: `reduceInput_spec`, then `restart_spec`. -/
private theorem input_spec {limits : Limits} {generators : Array RawPolynomial} {s s' : Workspace}
    {cp : F4.Checkpoint} (hraw : ∀ r ∈ generators, RawValid context r)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (h : (F4.inputBasis context limits generators).run s = (.ok cp, s')) :
    cp.cache = .empty ∧
      ((cp.phase = .pairs ∧ Inv context (generators.toList.map (denoteRaw context)) s' cp) ∨
        (cp.phase = .complete ∧ Unit context (generators.toList.map (denoteRaw context)) s' cp.basis)) := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp s' => cp.cache = .empty ∧
      ((cp.phase = .pairs ∧ Inv context (generators.toList.map (denoteRaw context)) s' cp) ∨
        (cp.phase = .complete ∧ Unit context (generators.toList.map (denoteRaw context)) s' cp.basis))) ?_ h
  unfold F4.inputBasis
  rw [holds_bind]
  rcases hr : (F4.reduceInput context limits generators).run s with ⟨_ | out, s₁⟩
  · trivial
  obtain ⟨hT₁, hS₁, hB, hI⟩ := reduceInput_spec hraw hT hS hr
  rw [Solve.holds_ok]
  refine Final.holds_of_ok fun cp s' hrun => restart_spec hT₁ hS₁ hB hI hrun

end HexGroebnerTheory.Refines.Round
/--
info: '_private.HexGroebnerTheory.Refines.Round.Input.0.HexGroebnerTheory.Refines.Round.input_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.input_spec
/-- info: 'HexGroebnerTheory.Refines.Round.initial_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.initial_valid
/-- info: 'HexGroebnerTheory.Refines.Round.restart_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.restart_spec
