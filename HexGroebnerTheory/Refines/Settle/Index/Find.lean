/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Basic
public import HexGroebnerTheory.Refines.Index
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.Reducer
import all HexGroebner.Monomial
import all HexGroebner.NativeTrie
import all HexGroebnerTheory.Refines.Index

/-! Stability of `ReducerIndex.find`.

With at least `32768` remaining work the native lookup receives the fixed
allowance `32768`; under that allowance it never reports exhaustion (status 2)
and charges at most `32768`. When it declines (status 3) the portable traversal
visits at most `|nodes|` nodes, each charging one unit plus its edge count, so
`32768 + |nodes| · (edgeCount + 1)` remaining work fixes the result and the
charge (`find_stable`). The postcondition carries the merged correctness
`Index.find_answer`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Index Index.Lookup

/-- Exit condition of a packed lookup run with the full quantum. -/
private def Settles (r : Native.Trie.Result) : Prop := r.status ≠ 2 ∧ (r.status ≠ 3 → r.work ≤ 32768)

private theorem lookup_settles (v : Native.Trie.View) (width : UInt8) (count monomial : UInt64)
    (arena metadata : ByteArray) (seed priority since : UInt64) :
    Settles (Native.Trie.lookupFromPortable v width count monomial arena metadata (32768 : Nat).toUInt64
      seed priority since) := by
  have hr : ((32768 : Nat).toUInt64).toNat = 32768 := rfl
  unfold Native.Trie.lookupFromPortable
  dsimp only
  refine post_ite (P := Settles) (fun _ => ⟨by decide, fun h => absurd rfl h⟩) (fun hok => ?_)
  clear hok
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply forIn_bind Settles
    (I := fun _ b => b.1 = none ∧ b.2.2.1.status = 1 ∧ b.2.2.1.work ≤ 32768)
    (D := fun b => (b.1 = none ∧ b.2.2.1.status = 1 ∧ b.2.2.1.work ≤ 32768) ∨
      ∃ r, b.1 = some r ∧ Settles r)
  · exact ⟨rfl, rfl, Nat.zero_le _⟩
  · rintro k x ⟨o, P, out, best⟩ ⟨ho, hs, hw⟩
    dsimp only at ho hs hw
    subst ho
    dsimp only
    rw [hr]
    by_cases h1 : P.isEmpty = true
    · rw [if_pos h1]; exact Or.inl ⟨rfl, hs, hw⟩
    rw [if_neg h1]
    by_cases h2 : out.work ≥ 32768
    · rw [if_pos h2]; exact Or.inr ⟨_, rfl, by decide, fun h => absurd rfl h⟩
    rw [if_neg h2, if_neg (show ¬ out.work + 1 > 32768 by omega)]
    repeat' split
    all_goals simp_all [Step, Id.run, Settles, pure]
    all_goals first | omega | exact ⟨rfl, rfl, by omega⟩
  · rintro ⟨o, P, out, best⟩ h
    rcases h with ⟨ho, hs, hw⟩ | ⟨ho, hs, hw⟩ | ⟨r, ho, hr⟩
    · dsimp only at ho hs hw; subst ho; exact ⟨by simp only [Id.run, pure, hs]; decide, fun _ => hw⟩
    · dsimp only at ho hs hw; subst ho; exact ⟨by simp only [Id.run, pure, hs]; decide, fun _ => hw⟩
    · dsimp only at ho; subst ho; exact hr

open Scan

/-- Shift of an exit value `(result, work)`. -/
private def shiftWork {β : Type} (w : Nat) (r : β × Nat) : β × Nat := (r.1, w + r.2)

private theorem id_bind {α β : Type} (x : Id α) (g : α → Id β) : x >>= g = g x := rfl

private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

set_option maxHeartbeats 2000000 in
private theorem findPortable_shift (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (table : MonomialTable) (monomial : Nat) (prune : Bool) (d M : Nat)
    (hM : d + index.nodes.size * (edgeCount index + 1) ≤ M) :
    ReducerIndex.findPortable context index basis table monomial d M prune =
        shiftWork d (ReducerIndex.findPortable context index basis table monomial 0
          (index.nodes.size * (edgeCount index + 1)) prune) ∧
      (fun F => (∃ r, F.1 = .ok r) ∧ F.2 ≤ index.nodes.size * (edgeCount index + 1))
        (ReducerIndex.findPortable context index basis table monomial 0
          (index.nodes.size * (edgeCount index + 1)) prune) := by
  unfold ReducerIndex.findPortable
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_post shiftWork _ _ (edgeCount index + 1) (index.nodes.size * (edgeCount index + 1)) d
    (fun p : Except ComputeError (Option Nat) × Nat => (∃ r, p.1 = .ok r) ∧
      p.2 ≤ index.nodes.size * (edgeCount index + 1)) ?_ _ _ ?_ _ shiftWork
    (fun F : Except ComputeError (Option Nat) × Nat => (∃ r, F.1 = .ok r) ∧
      F.2 ≤ index.nodes.size * (edgeCount index + 1)) ?_ ?_
  · rintro x a ⟨pending, result, best⟩ ha
    have hE := edges_le_edgeCount index pending.back!
    dsimp only
    by_cases hp : pending.isEmpty = true
    · simp [hp, id_pure, shiftStep, shiftState, Bounded]
    simp only [hp, show ¬ d + a + 1 > M by omega, show ¬ a + 1 > index.nodes.size * (edgeCount index + 1) by omega,
      show ¬ d + a + 1 + index.nodes[pending.back!]!.edges.size / 8 > M by omega,
      show ¬ a + 1 + index.nodes[pending.back!]!.edges.size / 8 > index.nodes.size * (edgeCount index + 1) by omega,
      ite_false, Bool.false_eq_true]
    rcases hred : (index.nodes[pending.back!]!).reducer with _ | cand <;>
      rcases result with _ | old <;> simp only <;> split_ifs <;> refine ⟨?_, ?_⟩
    all_goals simp only [id_bind, id_pure, shiftStep, shiftState, Option.map_none, Option.map_some,
      shiftWork, Nat.add_assoc, Bounded]
    all_goals first | omega | exact ⟨trivial, (by omega), (by omega)⟩ |
      exact ⟨fun h => (by cases h), fun p hp => by cases hp; exact ⟨⟨_, rfl⟩, show a + 1 ≤ _ by omega⟩⟩
  · simp [Std.Legacy.Range.size]
  · rintro ⟨_ | ⟨e, w⟩, w', p, r, b⟩ <;> rfl
  · rintro ⟨_ | ⟨e, w⟩, w', p, r, b⟩ h1 h2
    · exact ⟨⟨r, rfl⟩, show w' ≤ _ by simpa [Std.Legacy.Range.size] using h1 rfl⟩
    · exact h2 _ rfl

private theorem findPortable_work (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (t : MonomialTable) (w : Nat) (monomial i M : Nat) (prune : Bool) :
    ReducerIndex.findPortable context index basis { t with work := w } monomial i M prune =
      ReducerIndex.findPortable context index basis t monomial i M prune := by
  unfold ReducerIndex.findPortable; rfl

variable {f : Flags} {P : Workspace → Prop}

/-- The portable traversal from a workspace with values `v`. -/
private theorem portable_eq (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (monomial : Nat) (s : Workspace) (M : Nat)
    (hM : s.statistics.work + index.nodes.size * (edgeCount index + 1) ≤ M) :
    let F := ReducerIndex.findPortable context index basis (values s).table monomial 0
      (index.nodes.size * (edgeCount index + 1)) true
    ReducerIndex.findPortable context index basis s.table monomial s.statistics.work M true =
      (F.1, s.statistics.work + F.2) ∧ (∃ r, F.1 = .ok r) ∧ F.2 ≤ index.nodes.size * (edgeCount index + 1) := by
  obtain ⟨h1, h2⟩ := findPortable_shift context index basis s.table monomial true _ M hM
  simp only [values, findPortable_work]
  exact ⟨h1, h2⟩

/-- `find` changes only the work counter. -/
private theorem find_eq {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {monomial hint : Nat} {s s' : Workspace}
    {r : Except ComputeError (Option Nat)}
    (h : (ReducerIndex.find context limits index basis monomial hint).run s = (r, s')) :
    s' = { s with statistics.work := s'.statistics.work } := by
  rw [Index.find_run] at h
  dsimp only at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl

private theorem divides_work (T : MonomialTable) (W : Nat) :
    MonomialTable.divides { T with work := W } = MonomialTable.divides T := by
  funext a b; unfold MonomialTable.divides; rfl

private theorem seed_work (context : Context) (index : ReducerIndex) (t : MonomialTable) (w : Nat)
    (monomial hint : Nat) :
    index.seed context { t with work := w } monomial hint = index.seed context t monomial hint := by
  unfold ReducerIndex.seed; simp only [divides_work]

private theorem seed_le (context : Context) (index : ReducerIndex) (t : MonomialTable)
    (monomial hint : Nat) : (index.seed context t monomial hint).2 ≤ context.variables + 2 := by
  unfold ReducerIndex.seed
  split
  · simp
  split
  · simp
  dsimp only
  split
  · simp
  split <;> simp

private theorem stable (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (monomial hint : Nat) :
    Stable f P (fun L => ReducerIndex.find context L index basis monomial hint) (fun _ _ => True) := by
  intro v
  let K := context.variables + 2 + 32768 + index.nodes.size * (edgeCount index + 1)
  have close : ∀ (s : Workspace) (x : Option Nat) (k : Nat), k ≤ K →
      Returns s { work := K } (fun _ _ => True)
        (.ok (x, values s)) (.ok x, { s with statistics.work := s.statistics.work + k }) :=
    fun s x k hk => ⟨rfl, rfl, ⟨by simp; omega, by simp [packedUsage], by simp, by simp, by simp, by simp⟩, trivial⟩
  let sd := index.seed context v.table monomial hint
  have hsd : ∀ s : Workspace, values s = v → index.seed context s.table monomial hint = sd := by
    intro s hv; subst hv; simp only [sd, values, seed_work]
  have hc : sd.2 ≤ context.variables + 2 := seed_le ..
  have hcharge : ∀ (s : Workspace) (L : Limits), Fits L s { work := K } →
      (sd.2 != 0 && s.statistics.work + sd.2 > L.work) = false := fun s L hf => by
    have hw := hf.work
    simp only at hw
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    right; omega
  obtain ⟨-, ⟨r, hr⟩, hFw⟩ := findPortable_shift context index basis v.table monomial true 0
    (index.nodes.size * (edgeCount index + 1)) (by omega)
  have portable : ∀ s : Workspace, values s = v → ∀ L : Limits, Fits L s { work := K } →
      Returns s { work := K } (fun _ _ => True) (.ok (r, v))
        ((ReducerIndex.findPortable context index basis s.table monomial
            (s.statistics.work + sd.2) L.work).1,
          { s with statistics.work := (ReducerIndex.findPortable context index basis s.table monomial
            (s.statistics.work + sd.2) L.work).2 }) := by
    intro s hv L hf
    subst hv
    have hw := hf.work
    simp only at hw
    obtain ⟨h1, -⟩ := findPortable_shift context index basis s.table monomial true
      (s.statistics.work + sd.2) L.work (by omega)
    rw [h1]
    simp only [values, findPortable_work] at hr hFw
    simp only [shiftWork, hr]
    rw [Nat.add_assoc]
    exact close s _ _ (by omega)
  rcases hp : index.packed with _ | view
  · have hk : sd.1 = 0 := by simp only [sd, ReducerIndex.seed, hp]
    refine ⟨{ work := K }, .ok (r, v), fun s hv _ L _ hf => ?_⟩
    rw [Index.find_run]
    simp only [hsd s hv, hcharge s L hf, Bool.false_eq_true, ite_false, hp, hk, bne_self_eq_false]
    exact portable s hv L hf
  · let N : Native.Trie.Result := if sd.1 != 0 then { reducer := some (sd.1.toNat - 1), status := 1 }
      else if v.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupFromPortable view v.table.width.bytes.toUInt8 v.table.count.toUInt64
          monomial.toUInt64 v.table.exponents v.table.metadata (32768 : Nat).toUInt64 0 0 0
      else { status := 3 }
    have hN : Settles N := by
      dsimp only [N]
      split
      · exact ⟨by simp, fun _ => by simp⟩
      split
      · exact lookup_settles ..
      · exact ⟨by decide, fun h => absurd rfl h⟩
    have native : ∀ s : Workspace, values s = v →
        (if sd.1 != 0 then { reducer := some (sd.1.toNat - 1), status := 1 }
          else if s.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
            Native.Trie.lookupFromPortable view s.table.width.bytes.toUInt8 s.table.count.toUInt64
              monomial.toUInt64 s.table.exponents s.table.metadata (32768 : Nat).toUInt64 0 0 0
          else { status := 3 } : Native.Trie.Result) = N := by
      intro s hv
      subst hv
      rfl
    have hmin : ∀ (s : Workspace) (L : Limits), Fits L s { work := K } →
        min (L.work - (s.statistics.work + sd.2)) 32768 = 32768 := fun s L hf => by
      have hw := hf.work
      simp only at hw
      exact Nat.min_eq_right (by omega)
    by_cases h3 : (N.status == (3 : UInt8)) = true
    · refine ⟨{ work := K }, .ok (r, v), fun s hv _ L _ hf => ?_⟩
      rw [Index.find_run]
      dsimp only
      simp only [hsd s hv, hcharge s L hf, Bool.false_eq_true, ite_false, hp, hmin s L hf]
      rw [native s hv]
      simp only [h3, ite_true]
      exact portable s hv L hf
    · have h2 : ¬ (N.status == (2 : UInt8)) = true := by simpa using hN.1
      have hk : N.work ≤ 32768 := hN.2 (by simpa using h3)
      refine ⟨{ work := K }, .ok (N.reducer, v), fun s hv _ L _ hf => ?_⟩
      rw [Index.find_run]
      dsimp only
      simp only [hsd s hv, hcharge s L hf, Bool.false_eq_true, ite_false, hp, hmin s L hf]
      rw [native s hv]
      simp only [h3, h2, Bool.false_eq_true, ite_false]
      subst hv
      rw [Nat.add_assoc]
      exact close s N.reducer _ (by omega)

@[expose] public section

/-- `find` is stable. It changes only the work counter, and on an index of a
basis over a table extended by the workspace table it returns a reducer answer
for the monomial (`Index.find_answer`). -/
theorem find_stable (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (monomial : Nat) (hint : Nat := 0) :
    Stable f P (fun L => ReducerIndex.find context L index basis monomial hint) (fun x s' => ∃ s, P s ∧
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {T : MonomialTable} {n : Nat}, Indexes index T n basis → context.variables = n →
        Coherent T n → Coherent s.table n → Extends T s.table → Leads T basis →
        monomial < s.table.count →
        Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
          Answer s.table n basis monomial x) :=
  ((stable (P := P) context index basis monomial hint).and_run (R := fun s x s' =>
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {T : MonomialTable} {n : Nat}, Indexes index T n basis → context.variables = n →
        Coherent T n → Coherent s.table n → Extends T s.table → Leads T basis →
        monomial < s.table.count →
        Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
          Answer s.table n basis monomial x)
    fun L s _ _ _ _ h => ⟨find_eq h, fun {_ _} hidx hn hT hT' hext hL hm =>
      let ⟨h1, h2, h3⟩ := find_answer hidx hn hT hT' hext hL hm h
      ⟨h1, h2, h3 _ rfl⟩⟩).weaken (fun _ h => h) fun _ _ h => h.2

end

private theorem choose_stable₀ (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (monomial hint : Nat) :
    Stable f P (fun L => ReducerIndex.choose context L index basis choices monomial hint)
      (fun _ _ => True) := by
  unfold ReducerIndex.choose
  generalize (if choices.isEmpty then none else choices[monomial]?) = o
  cases o with
  | none => exact stable context index basis monomial hint
  | some b =>
    refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
    refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
    · have hd := congrArg (fun v : Values => MonomialTable.divides v.table) hv
      simp only [values, divides_work] at hd
      simp only [hd]
    exact Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial)
      fun _ => stable context index basis monomial hint

/-- `choose` changes only the work counter. -/
private theorem choose_eq {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {choices : Std.HashMap Nat Nat} {monomial hint : Nat}
    {s s' : Workspace} {r : Except ComputeError (Option Nat)}
    (h : (ReducerIndex.choose context limits index basis choices monomial hint).run s = (r, s')) :
    s' = { s with statistics.work := s'.statistics.work } := by
  have find_eq : ∀ t t' r', (ReducerIndex.find context limits index basis monomial hint).run t = (r', t') →
      t' = { t with statistics.work := t'.statistics.work } := fun _ _ _ h' => find_eq h'
  unfold ReducerIndex.choose at h
  split at h
  · rw [Index.run_bind] at h
    cases h1 : (Computation.spend limits (context.variables + 1)).run s with
    | mk r1 s1 =>
    rw [h1] at h
    have e1 : s1 = { s with statistics.work := s1.statistics.work } := by
      unfold Computation.spend at h1
      rw [Index.run_bind, Index.run_get] at h1
      simp only at h1
      split at h1 <;> cases h1 <;> rfl
    cases r1 with
    | error e => cases h; exact e1
    | ok u =>
      simp only at h
      rw [Index.run_bind, Index.run_get] at h
      simp only at h
      split at h
      · cases h; exact e1
      · rw [find_eq _ _ _ h, e1]
  · exact find_eq _ _ _ h

@[expose] public section

/-- `choose` is stable with the postcondition of `find_stable`: it changes only
the work counter and returns a reducer answer (`Index.choose_answer`). -/
theorem choose_stable (context : Context) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (monomial : Nat) (hint : Nat := 0) :
    Stable f P (fun L => ReducerIndex.choose context L index basis choices monomial hint)
      (fun x s' => ∃ s, P s ∧
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {T : MonomialTable} {n : Nat}, Indexes index T n basis → context.variables = n →
        Coherent T n → Coherent s.table n → Extends T s.table → Leads T basis →
        monomial < s.table.count →
        Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
          Answer s.table n basis monomial x) :=
  ((choose_stable₀ (P := P) context index basis choices monomial hint).and_run (R := fun s x s' =>
      s' = { s with statistics.work := s'.statistics.work } ∧
      ∀ {T : MonomialTable} {n : Nat}, Indexes index T n basis → context.variables = n →
        Coherent T n → Coherent s.table n → Extends T s.table → Leads T basis →
        monomial < s.table.count →
        Index.Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
          Answer s.table n basis monomial x)
    fun _ _ _ _ _ _ h => ⟨choose_eq h, fun {_ _} hidx hn hT hT' hext hL hm =>
      let ⟨h1, h2, h3⟩ := choose_answer hidx hn hT hT' hext hL hm h
      ⟨h1, h2, h3 _ rfl⟩⟩).weaken (fun _ h => h) fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.find_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.find_stable

/--
info: 'HexGroebnerTheory.Refines.Settle.choose_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.choose_stable
