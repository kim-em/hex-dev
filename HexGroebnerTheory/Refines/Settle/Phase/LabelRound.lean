/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Phase.Label
public import HexGroebnerTheory.Refines.Settle.Ordered
public import HexGroebnerTheory.Refines.Signature.Round
import all HexGroebnerTheory.Refines.Settle.Phase.Label
import all HexGroebnerTheory.Refines.Signature.Select
import all HexGroebnerTheory.Refines.Signature.Classify
import all HexGroebner.Signature.F4
import all HexGroebner.Signature.Basic

@[expose] public section

/-! Stability of a labelled round (`Signature.F4.round`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner Computation Grow
open scoped Solve

variable {context : Context} {f : Flags}

theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} {c : Prop} [Decidable c]
    (a b : m α) (g : α → m β) :
    ((if c then a else b) >>= g) = if c then a >>= g else b >>= g := by
  split <;> rfl

/-- A labelled round from `cp` that stays at `.rounds` keeps the handover
policy and commits one more round, at most `Signature.F4.roundCap` of them. -/
def Commits (cp r : Signature.Checkpoint) : Prop :=
  r.phase = .rounds → r.policy = cp.policy ∧ cp.ordinal < r.ordinal ∧
    r.ordinal ≤ Signature.F4.roundCap

theorem Commits.of_ne {cp r : Signature.Checkpoint} (h : r.phase ≠ .rounds) : Commits cp r :=
  fun h' => absurd h' h

/-- A handover is stable once the result forgets the batch cap. -/
private theorem handOver_stable (cp : Signature.Checkpoint) (reason : Handover) {P : Workspace → Prop}
    (hP : ∀ s st, P s → P { s with statistics := st }) :
    Stable f P (fun L => Signature.F4.handOver { cp with batchSize := L.batchSize } reason >>=
      fun r => pure (forget r)) (fun r s => P s ∧ r.phase = .handover) := by
  unfold Signature.F4.handOver Signature.F4.bump
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine Stable.bind (Q := fun _ => P) (Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun s h => hP s _ h) fun _ => ?_
  refine Stable.bind (Q := fun _ => P) (Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun s h => hP s _ h) fun _ => ?_
  exact Stable.congr (Stable.pure (forget
    { phase := .handover, policy := cp.policy, ordinal := cp.ordinal + 1, echelon := cp.echelon })
    fun _ h => ⟨h, rfl⟩) fun _ _ => rfl

/-- The labelled invariant reads the workspace only through its arena and
support scratch. -/
theorem inv_frame {F : List (Solve.Poly context)} {cp : Signature.Checkpoint} {s s' : Workspace}
    (ht : s'.table = s.table) (hs : s'.support = s.support)
    (h : Refines.Signature.Inv context F s cp) : Refines.Signature.Inv context F s' cp := by
  obtain ⟨t', st', sp'⟩ := s'
  obtain ⟨t, st, sp⟩ := s
  dsimp only at ht hs
  subst ht hs
  exact ⟨h.1, h.2, h.3, ⟨h.4.1, h.4.2, h.4.3, h.4.4⟩, h.5⟩

/-- The round allowance check and the round count. -/
private theorem rounds_stable {α : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {K : Limits → Hex.Groebner.Computation α}
    (hP : ∀ s st, P s → P { s with statistics := st })
    (h : Stable f P K Q) :
    Stable f P (fun L => (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun x =>
      if x.statistics.rounds ≥ L.rounds then
        (throw (ComputeError.exhausted .rounds) : Hex.Groebner.Computation PUnit) >>= fun _ =>
          set { x with statistics := { x.statistics with rounds := x.statistics.rounds + 1 } } >>=
            fun _ => K L
      else set { x with statistics := { x.statistics with rounds := x.statistics.rounds + 1 } } >>=
        fun _ => K L) Q := by
  refine Stable.guard (fun _ => { rounds := 1 }) (y := fun L =>
    (modify fun x => { x with statistics := { x.statistics with
      rounds := x.statistics.rounds + 1 } } : Hex.Groebner.Computation PUnit) >>= fun _ => K L)
    (Stable.bind (Q := fun _ => P) (Stable.modify (fun x => { x with statistics :=
      { x.statistics with rounds := x.statistics.rounds + 1 } }) id (fun _ => { rounds := 1 })
      (fun _ _ => rfl)
      (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
      fun s h => hP s _ h) fun _ => h) fun s L _ _ hfit => ?_
  have hr : ¬ s.statistics.rounds ≥ L.rounds := by have := hfit.rounds; simp at this; omega
  have hg : ExceptT.run (MonadState.get : Hex.Groebner.Computation Workspace) s = (.ok s, s) := rfl
  simp only [run_bind, hg]
  simp only [hr, ite_false]
  rfl


open HexGroebnerTheory.Refines.Signature (Valid Gens) in
variable (context) in
/-- What a round knows after selection: the arena and scratch, the cache of the
checkpoint, and a labelled state `st` over the arena whose generators index
the selected signatures, which are interned and distinct. -/
def Picked (cp : Signature.Checkpoint) (sel : Array Signature.Sig) (st : Signature.State)
    (s : Workspace) : Prop :=
  ArenaValid context s ∧ Cache.Valid s.table context.variables cp.cache ∧
    (∀ a ∈ sel, a.index < st.syzygies.size) ∧ ∃ (r : ℕ) (fl : Fin r → Solve.Poly context)
      (lab : ℕ → HexGroebnerTheory.Signature.Label (order context) fl),
      Gens context fl lab st.basis.size ∧ Valid context s.table fl lab st ∧
      (∀ a ∈ sel, a.schreyer < s.table.count) ∧
      (∀ a ∈ sel, ∃ u : HexGroebnerTheory.Signature.Term (order context) fl,
        Refines.Signature.Represents s.table a u) ∧ sel.toList.Nodup

theorem Picked.frame {cp : Signature.Checkpoint} {sel : Array Signature.Sig}
    {st : Signature.State} {s s' : Workspace} (ht : s'.table = s.table)
    (hs : s'.support = s.support) (h : Picked context cp sel st s) : Picked context cp sel st s' := by
  unfold Picked ArenaValid at *
  rw [ht, hs]
  exact h

theorem Ready.extend {state : Signature.State} {sel : Array Signature.Sig} {T T' : MonomialTable}
    (hA : T.arity = context.variables) (hx : Extends T T') (h : Symbolic.Ready context state sel T) :
    Symbolic.Ready context state sel T' where
  leads k hk := Nat.lt_of_lt_of_le (h.leads k hk) hx.count
  canonical k hk := (h.canonical k hk).extend hA hx
  nonzero := h.nonzero
  rewrite a ha := by
    obtain ⟨m, hm, hlt, hsc, x, hx', hxs, hle⟩ := h.rewrite a ha
    refine ⟨m, hm, hlt, Nat.lt_of_lt_of_le hsc hx.count, x, hx', Nat.lt_of_lt_of_le hxs hx.count, ?_⟩
    rw [Normalize.mono_extend context hA hx hxs, Normalize.mono_extend context hA hx hsc]
    exact hle

/-- The labelled state after selection is ready for symbolic preprocessing. -/
theorem Picked.ready {cp : Signature.Checkpoint} {sel : Array Signature.Sig}
    {st : Signature.State} {s : Workspace} (h : Picked context cp sel st s) :
    Symbolic.Ready context st sel s.table := by
  obtain ⟨hA, -, -, r, fl, lab, hg, hv, hsel, hterm, -⟩ := h
  refine ⟨fun k hk => (hv.coherent_lead hA.1.coherent hk).1, fun k hk => (hv.canonical k hk).1,
    fun k hk => (hv.canonical k hk).2, fun a ha => ?_⟩
  obtain ⟨u, hu1, hu2⟩ := hterm a ha
  have hi : a.index < r := hu1 ▸ u.index.isLt
  have hm : a.index < st.members.size := hv.members ▸ hi
  obtain ⟨hib, hsig, -⟩ := hg ⟨a.index, hi⟩
  obtain ⟨hsc, hrep⟩ := hv.sig a.index hib
  rw [hsig] at hrep
  have hmem := hv.aligned.members a.index hm
  refine ⟨st.members[a.index]!, by simp [getElem!_pos st.members a.index hm], fun x hx =>
    ((hmem x).1 hx).1 |>.trans_eq hv.aligned.basis, hsel a ha, a.index, (hmem a.index).2
      ⟨hv.aligned.basis ▸ hib, hrep.1.symm⟩, hsc, ?_⟩
  change mono s.table context.variables (st.labels.sig a.index).schreyer ≤ _
  rw [← hrep.2, ← hu2]
  have hui : u.index = ⟨a.index, hi⟩ := Fin.ext hu1
  unfold HexGroebnerTheory.Signature.Term.schreyer
  rw [hui, zero_add]
  exact le_add_self

section Zeros
open HexGroebnerTheory.Refines.Queue HexGroebnerTheory.Refines.Signature

/-- One row of `classify`'s count of zero reductions: the pivot cursor and the
count of non-duplicate rows without a pivot. -/
def zeroStep (rows : Array Hex.Groebner.Signature.Row)
    (pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) (c : Nat × Nat) (k : Nat) :
    Nat × Nat :=
  let hit := decide (c.1 < pivots.size) && pivots[c.1]!.1 == k
  (if hit then c.1 + 1 else c.1, if (!rows[k]!.duplicate && !hit) = true then c.2 + 1 else c.2)

/-- The pivot cursor and the zero reductions of `classify` after the rows `l`. -/
def zeros (rows : Array Hex.Groebner.Signature.Row)
    (pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) (l : List Nat) : Nat × Nat :=
  l.foldl (zeroStep rows pivots) (0, 0)

theorem zeros_append (rows : Array Hex.Groebner.Signature.Row)
    (pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) (l : List Nat) (k : Nat) :
    zeros rows pivots (l ++ [k]) = zeroStep rows pivots (zeros rows pivots l) k := by
  simp [zeros, List.foldl_append]

/-- `State.addSyzygy` keeps the zero-reduction counter. -/
theorem addSyzygy_zero {limits : Limits} {state state' : Hex.Groebner.Signature.State}
    {index : ℕ} {q : ByteArray} {s s' : Workspace}
    (h : (state.addSyzygy context limits index q).run.run s = (.ok state', s')) :
    s'.statistics.signature.zeroReductions = s.statistics.signature.zeroReductions := by
  unfold Hex.Groebner.Signature.State.addSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [throw_ok] at h
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · split at h
      · obtain ⟨_, s₁, hsp, h⟩ := bind_ok.1 h
        obtain ⟨-, rfl⟩ := spend_ok.1 hsp
        split at h
        · simp only [pure_ok] at h
          obtain ⟨-, rfl⟩ := h
          rfl
        · obtain ⟨_, s₂, ha, h⟩ := bind_ok.1 h
          obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
          rw [pure_ok] at h
          obtain ⟨-, rfl⟩ := h
          simp only [Hex.Groebner.Signature.State.bump, modify_ok] at hb
          subst hb
          rw [Normalize.allocate_run] at ha
          split_ifs at ha
          · cases congrArg Prod.fst ha
          · cases congrArg Prod.fst ha
          · simp only at ha
            obtain ⟨-, rfl⟩ := ha
            rfl
      · simp only [throw_ok] at h

/-- **The zero reductions of `classify`** are the non-duplicate rows without a
pivot, whatever the incoming counter. -/
private theorem classify_zero {limits : Limits} {state state' : Hex.Groebner.Signature.State}
    {rows : Array Hex.Groebner.Signature.Row}
    {pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)}
    {fresh : Array (Hex.Groebner.Polynomial × Hex.Groebner.Signature.Sig)} {s s' : Workspace}
    (h : (Signature.F4.classify context limits state rows pivots).run.run s =
      (.ok (fresh, state'), s')) :
    s'.statistics.signature.zeroReductions = s.statistics.signature.zeroReductions +
      (zeros rows pivots (List.range' 0 rows.size)).2 := by
  unfold Signature.F4.classify at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, bind_ok, pure_ok] at h
  obtain ⟨_, s₁, hsp, b, s₃, hloop, -, rfl⟩ := h
  obtain ⟨-, hs₁⟩ := spend_ok.1 hsp
  have inv := forIn_inv (fun pref b w =>
      w.statistics.signature.zeroReductions = s.statistics.signature.zeroReductions +
        (zeros rows pivots pref).2 ∧ b.2.2 = (zeros rows pivots pref).1) ?_
    (init := (state, #[], 0)) (hrun := hloop) (h0 := ⟨by rw [hs₁]; rfl, rfl⟩)
  · exact inv.1
  rintro pref x suff hxs ⟨st, fr, nx⟩ w res w' ⟨hw1, hw2⟩ hbody
  obtain ⟨rfl, -⟩ := range_split hxs
  dsimp only at hbody hw2
  rw [zeros_append]
  by_cases hhit : (decide (nx < pivots.size) && pivots[nx]!.1 == pref.length) = true
  · simp only [hhit, ↓reduceIte] at hbody
    split at hbody
    · rename_i hdup
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨?_, ?_⟩ <;> simp [zeroStep, ← hw2, hhit, hw1]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
      split at hbody <;>
      · rw [pure_ok] at hbody
        obtain ⟨rfl, rfl⟩ := hbody
        refine ⟨?_, ?_⟩ <;> simp [zeroStep, ← hw2, hhit, hw1]
  · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hbody
    simp only [Bool.not_eq_true] at hhit
    split at hbody
    · rename_i hdup
      rw [pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨?_, ?_⟩ <;> simp [zeroStep, ← hw2, hhit, hdup, hw1]
    rename_i hdup
    simp only [Bool.not_eq_true] at hdup
    simp only [Bool.not_false, ↓reduceIte] at hbody
    obtain ⟨_, w₁, hb, h⟩ := bind_ok.1 hbody
    simp only [Signature.F4.bump, modify_ok] at hb
    subst hb
    obtain ⟨_, w₂, hg, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := get_ok.1 hg
    obtain ⟨q, w₃, hq, h⟩ := bind_ok.1 h
    obtain ⟨rfl, -⟩ := query_spec hq
    obtain ⟨st', w₄, hadd, h⟩ := bind_ok.1 h
    rw [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [addSyzygy_zero hadd]
    refine ⟨?_, ?_⟩ <;> simp [zeroStep, ← hw2, hhit, hdup, hw1]
    omega

end Zeros

/-- `d` with the zero-reduction counter lowered by `c`. -/
def zbase (d : Workspace) (c : Nat) : Workspace :=
  { d with statistics := { d.statistics with signature :=
    { d.statistics.signature with
      zeroReductions := d.statistics.signature.zeroReductions - c } } }

/-- The zero-reduction difference around `classify` is its count of
non-duplicate rows without a pivot: a continuation that reads the counter
before `classify` only through its value may read it as `c` below the counter
after. -/
private theorem classify_bind {β : Type} {P : Workspace → Prop} {Q : β → Workspace → Prop}
    {st : Hex.Groebner.Signature.State} {rows : Array Hex.Groebner.Signature.Row}
    {pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)}
    {G : Limits → Array (Hex.Groebner.Polynomial × Hex.Groebner.Signature.Sig) ×
      Hex.Groebner.Signature.State → Workspace → Workspace → Hex.Groebner.Computation β}
    (hG : ∀ L x d₀ e₀ d₁, d₀.statistics.signature.zeroReductions =
      e₀.statistics.signature.zeroReductions → G L x d₀ d₁ = G L x e₀ d₁)
    (h : Stable f P (fun L => Signature.F4.classify context L st rows pivots >>= fun x =>
      (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun d₁ =>
        G L x (zbase d₁ (zeros rows pivots (List.range' 0 rows.size)).2) d₁) Q) :
    Stable f P (fun L => (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun d₀ =>
      Signature.F4.classify context L st rows pivots >>= fun x =>
        (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun d₁ => G L x d₀ d₁) Q := by
  refine Stable.guard (fun _ => {}) h fun s L _ _ _ => ?_
  have hg : ∀ w, ExceptT.run (MonadState.get : Hex.Groebner.Computation Workspace) w =
      (.ok w, w) := fun _ => rfl
  simp only [run_bind, hg]
  rcases hrun : ExceptT.run (Signature.F4.classify context L st rows pivots) s with ⟨_ | ⟨fr, st'⟩, s'⟩
  · rfl
  · have := classify_zero (context := context) (s := s) (s' := s') hrun
    dsimp only
    rw [hG L (fr, st') s (zbase s' (zeros rows pivots (List.range' 0 rows.size)).2) s'
      (by simp only [zbase]; omega)]

/-- The degrees of an arena are among its values. -/
theorem degree_eq {s s' : Workspace} (h : values s = values s') :
    s.table.degree = s'.table.degree := by
  have hm : s.table.metadata = s'.table.metadata := congrArg (fun v => v.table.metadata) h
  funext id
  simp only [MonomialTable.degree, hm]

/-- A result forgetting the batch cap does not depend on the allowances. -/
theorem pure_forget {P : Workspace → Prop} {Q : Signature.Checkpoint → Workspace → Prop}
    {c : Limits → Signature.Checkpoint}
    (hc : ∀ L, forget (c L) = forget (c {})) (hq : ∀ s, P s → Q (forget (c {})) s) :
    Stable f P (fun L => (pure (forget (c L)) : Hex.Groebner.Computation Signature.Checkpoint))
      Q :=
  Stable.congr (Stable.pure (forget (c {})) hq) fun L _ => by rw [hc L]

/-- A match on an optional value, followed by a common continuation. -/
theorem option_bind {α β γ : Type} {P : Workspace → Prop} {Q : γ → Workspace → Prop}
    {o : Option α} {A : Limits → α → Hex.Groebner.Computation β}
    {B : Limits → Hex.Groebner.Computation β} {K : Limits → β → Hex.Groebner.Computation γ}
    (ha : ∀ r, o = some r → Stable f P (fun L => A L r >>= K L) Q)
    (hb : o = none → Stable f P (fun L => B L >>= K L) Q) :
    Stable f P (fun L => (match o with
      | some r => A L r
      | _ => B L) >>= K L) Q := by
  cases o with
  | none => exact hb rfl
  | some r => exact ha r rfl

/-- A match on an optional pair, followed by a common continuation. -/
theorem pair_bind {α α' β γ : Type} {P : Workspace → Prop} {Q : γ → Workspace → Prop}
    {o : Option (α × α')} {A : Limits → α → α' → Hex.Groebner.Computation β}
    {B : Limits → Hex.Groebner.Computation β} {K : Limits → β → Hex.Groebner.Computation γ}
    (ha : ∀ r r', o = some (r, r') → Stable f P (fun L => A L r r' >>= K L) Q)
    (hb : o = none → Stable f P (fun L => B L >>= K L) Q) :
    Stable f P (fun L => (match o with
      | some (r, r') => A L r r'
      | _ => B L) >>= K L) Q := by
  rcases o with _ | ⟨r, r'⟩
  · exact hb rfl
  · exact ha r r' rfl

/-- The three loops of a round that grow the basis are `grow`. -/
private theorem grow_bind {β : Type} {P : Workspace → Prop} {Q : β → Workspace → Prop}
    (st : Signature.State) (fresh : Array (Hex.Groebner.Polynomial × Signature.Sig))
    {K : Limits → Signature.State → Hex.Groebner.Computation β}
    (h : Stable f P (fun L => grow context L st fresh >>= K L) Q) :
    Stable f P (fun L =>
      (forIn fresh st fun x s => do
        let t ← combine L MonomialTable.Operation.quotient x.2.schreyer s.leading[x.2.index]!
        let d ← (MonadState.get : Hex.Groebner.Computation Workspace)
        let s' ← Signature.State.push context L s
          { polynomial := x.1, sugar := d.table.degree x.2.schreyer } x.2.index t x.2.schreyer
        pure (ForInStep.yield s')) >>= fun s₁ =>
      (forIn [st.basis.size:s₁.basis.size] s₁ fun n s => do
        let s' ← Signature.State.principal context L s n
        pure (ForInStep.yield s')) >>= fun s₂ =>
      (forIn [st.basis.size:s₂.basis.size] s₂ fun n s => do
        let s' ← Signature.State.install context L s n
        pure (ForInStep.yield s')) >>= fun s₃ => K L s₃) Q :=
  Stable.congr h fun L _ => by simp only [grow, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]

theorem split_sig (rows : Array Signature.Row) (k : Nat) :
    (Signature.F4.split rows).1[k]!.sig = rows[k]!.sig := by
  by_cases hk : k < rows.size
  · rw [getElem!_pos _ k (by simpa [Signature.F4.split] using hk), getElem!_pos rows k hk]
    simp [Signature.F4.split]
  · rw [getElem!_neg _ k (by simpa [Signature.F4.split] using hk), getElem!_neg rows k hk]

/-- A round without a matrix is stable: the class closes or the round commits. -/
private theorem empty_stable (cp : Signature.Checkpoint) (st : Signature.State) (wh : Bool)
    (C : ReducerCache) {P : Workspace → Prop} (hP : ∀ s st, P s → P { s with statistics := st })
    (hcap : cp.ordinal < Signature.F4.roundCap) :
    Stable f P (fun L => Signature.F4.bump (fun s => { s with emptyRounds := s.emptyRounds + 1 }) >>=
      fun _ =>
        if (!(cp.policy && wh)) = true then
          pure (forget
            { cp with
              state := st, cache := C, batchSize := L.batchSize, ordinal := cp.ordinal + 1 })
        else
          (match (Signature.F4.close cp.gate st.basis.size).1 with
            | some reason => Signature.F4.handOver { cp with batchSize := L.batchSize } reason
            | _ => pure
              { cp with
                state := st, cache := C, batchSize := L.batchSize,
                gate := (Signature.F4.close cp.gate st.basis.size).2, ordinal := cp.ordinal + 1 }) >>=
            fun r => pure (forget r)) (fun r _ => Commits cp r) := by
  refine Stable.bind (Q := fun _ => P) ?_ fun _ => ?_
  · unfold Signature.F4.bump
    exact Symbolic.stat_stable (f := f) hP (fun s => { s with emptyRounds := s.emptyRounds + 1 })
  refine Stable.ite (fun _ => Stable.congr (Stable.pure (forget
      { cp with state := st, cache := C, ordinal := cp.ordinal + 1 })
      fun _ _ _ => ⟨rfl, Nat.lt_succ_self _, hcap⟩)
      fun _ _ => rfl) fun _ => ?_
  rcases (Signature.F4.close cp.gate st.basis.size).1 with _ | reason
  · exact Stable.congr (Stable.pure (forget
      { cp with state := st, cache := C, gate := (Signature.F4.close cp.gate st.basis.size).2,
                ordinal := cp.ordinal + 1 }) fun _ _ _ => ⟨rfl, Nat.lt_succ_self _, hcap⟩)
      fun _ _ => rfl
  · exact (handOver_stable cp reason hP).weaken (fun _ h => h) fun _ _ h =>
      Commits.of_ne (by rw [h.2]; nofun)

variable (context) in
/-- What a round knows after symbolic preprocessing: the arena and scratch, and
rows that are canonical over the arena, covered by the ordered columns, and
signed by indices of syzygy sets of `st`. -/
def Built (st : Signature.State) (R : Signature.Round) (s : Workspace) : Prop :=
  ArenaValid context s ∧ Solve.Ordered context s.table R.columns ∧
    (∀ row ∈ R.rows, Canonical context s.table row.polynomial) ∧
    (∀ row ∈ R.rows, ∀ i < row.polynomial.size, row.polynomial.monomial i ∈ R.columns) ∧
    ∀ k < R.rows.size, R.rows[k]!.sig.index < st.syzygies.size

theorem Built.frame {st : Signature.State} {R : Signature.Round} {s s' : Workspace}
    (ht : s'.table = s.table) (hs : s'.support = s.support) (h : Built context st R s) :
    Built context st R s' := by
  unfold Built ArenaValid at *
  rw [ht, hs]
  exact h

/-- Symbolic preprocessing of a nonempty selection is stable and builds the rows. -/
private theorem built_stable (cp : Signature.Checkpoint) (sel : Array Signature.Sig)
    (st : Signature.State) (hse : ¬sel.isEmpty = true) :
    Stable f (fun s => Picked context cp sel st s)
      (fun L => Signature.prepare context L st cp.cache sel) (fun R s => Built context st R s) := by
  refine Stable.of_values fun v => ?_
  by_cases hex : ∃ s₀, Picked context cp sel st s₀ ∧ values s₀ = v
  swap
  · exact Stable.of_false.weaken (fun s hs => hex ⟨s, hs⟩) fun _ _ h => h
  obtain ⟨s₀, hp₀, rfl⟩ := hex
  have hr := Ready.extend hp₀.1.1.arity (Symbolic.extends_of_values rfl) hp₀.ready
  refine ((Stable.and_post (R := fun R s => Built context st R s)
    ((Symbolic.prepare_stable st cp.cache sel (values s₀) hr).weaken
      (fun s h => ⟨h.2, h.1.1, h.1.2.1⟩) fun _ _ h => h) fun s L R s' h _ hrun => ?_).weaken
    (fun _ h => h) fun _ _ h => h.2)
  obtain ⟨⟨hA, hc, -, r, fl, lab, -, hv, hsel, -, hnd⟩, -⟩ := h
  obtain ⟨hT₂, -, hS₂, -, hcol, hcov, S, hrow, -⟩ :=
    Refines.Signature.prepare_spec hA.1 hA.2 hc hv hsel hnd (by simpa using hse) hrun
  refine ⟨⟨hT₂, hS₂⟩, hcol, fun row hr => ?_, hcov, fun k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hr
    have := (hrow k hk).canonical
    rwa [getElem!_pos R.rows k hk] at this
  · rw [hv.syzygySize, ← (hrow k hk).sig.1]
    exact (S k).index.isLt

theorem mem_split {rows : Array Signature.Row} {x : SymbolicReducer}
    (hx : x ∈ (Signature.F4.split rows).2) : ∃ row ∈ rows, x.polynomial = row.polynomial := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
  simp only [Signature.F4.split, Array.size_mapIdx] at hk
  exact ⟨rows[k], Array.getElem_mem hk, by simp [Signature.F4.split]⟩

/-- Every row mode is a reducer, selected or duplicate mode. -/
theorem modes_le (rows : Array Signature.Row) (j : Nat) (hj : j < rows.size) :
    (ByteArray.mk (rows.map fun r => if r.selected = true then Native.Signature.selectedMode
      else if r.duplicate = true then Native.Signature.duplicateMode
      else Native.Signature.reducerMode))[j]! ≤ 2 := by
  rw [getElem!_pos _ j (by simpa [ByteArray.size] using hj), ByteArray.getElem_eq_getElem_data]
  simp only [Array.getElem_map]
  split_ifs <;> decide

set_option maxHeartbeats 2000000 in
/-- **A labelled round is stable** once the result forgets the batch cap, from
the labelled invariant with the handover policy. -/
private theorem sig_round_stable {F : List (Solve.Poly context)} (cp : Signature.Checkpoint)
    (hsup : Signature.supports context = true) :
    Stable f (fun s => Refines.Signature.Inv context F s cp ∧ cp.policy = true)
      (fun L => Signature.F4.round context L { cp with batchSize := L.batchSize } >>=
        fun r => pure (forget r)) (fun r _ => Commits cp r) := by
  unfold Signature.F4.round
  dsimp only
  simp only [LawfulMonad.bind_assoc, ite_bind', LawfulMonad.pure_bind]
  refine Stable.ite (fun _ => Stable.congr (Stable.pure (forget
      { phase := .interreduce, state := cp.state, cache := cp.cache, policy := cp.policy,
        gate := cp.gate, ordinal := cp.ordinal, echelon := cp.echelon })
      fun _ _ => Commits.of_ne nofun) fun _ _ => rfl) fun hpe => ?_
  refine Grow.assume fun (hpol : cp.policy = true) => ?_
  refine Stable.ite (fun _ => ?_) fun hcap => ?_
  · exact Stable.ite (fun _ => (handOver_stable (P := fun _ => True) cp _
      fun _ _ _ => trivial).weaken (fun _ _ => trivial) fun _ _ h =>
        Commits.of_ne (by rw [h.2]; nofun))
      fun h => absurd hpol h
  have hcap' : cp.ordinal < Signature.F4.roundCap := Nat.lt_of_not_le hcap
  refine rounds_stable (fun s st h => inv_frame (s := s) rfl rfl h) ?_
  -- The parameter facts of the selection.
  have hpre : ∀ s, Refines.Signature.Inv context F s cp → Sets context cp.state ∧
      ∀ d e, cp.state.pending.minEntry? = some (d, e) →
        e.index.size % 4 = 0 ∧ e.exps.size = e.index.size / 4 * 4 * context.variables ∧
        (∀ k < e.index.size / 4, Native.read e.index 4 (4 * k) < cp.state.syzygies.size) ∧
        ∀ x ∈ e.sigs, x.index < cp.state.syzygies.size := by
    intro s hI
    obtain ⟨r, fl, lab, -, -, hv, -⟩ := hI.labelled.resolve_right fun h => hpe h.2.1
    refine ⟨fun j hj => (hv.syzygy j (hv.syzygySize ▸ hj)).1, fun d e he => ?_⟩
    have hd := Refines.Signature.getD_minEntry he {}
    obtain ⟨h1, h2⟩ := hv.pending d
    obtain ⟨h3, h4⟩ := hv.bounded d
    rw [hd] at h1 h2 h3 h4
    rw [hv.syzygySize]
    refine ⟨h1, ?_, h3, h4⟩
    rw [h2, Hex.Groebner.Signature.Pending.packed]
    ring
  refine Stable.weaken (P := fun s => Refines.Signature.Inv context F s cp ∧ _) ?_
    (fun s h => ⟨h, hpre s h⟩) fun _ _ h => h
  refine Grow.assume fun ⟨hs₀, hp₀⟩ => ?_
  -- Selection.
  refine Stable.bind (Q := fun x s => Picked context cp x.1 x.2.1 s ∧
      x.2.1 = { cp.state with pending := x.2.1.pending })
    ((Stable.and_post (R := fun x s => x.2.1 = { cp.state with pending := x.2.1.pending } ∧
        ArenaValid context s ∧ Cache.Valid s.table context.variables cp.cache ∧
        ∃ (r : ℕ) (fl : Fin r → Solve.Poly context)
          (lab : ℕ → HexGroebnerTheory.Signature.Label (order context) fl),
          Refines.Signature.Gens context fl lab x.2.1.basis.size ∧
          Refines.Signature.Valid context s.table fl lab x.2.1 ∧
          (∀ a ∈ x.1, a.schreyer < s.table.count) ∧
          (∀ a ∈ x.1, ∃ u : HexGroebnerTheory.Signature.Term (order context) fl,
            Refines.Signature.Represents s.table a u) ∧ x.1.toList.Nodup)
      ((select_stable cp.state hs₀ hp₀).weaken (fun s h => ⟨h.table, h.support⟩)
        fun _ _ h => h) fun s L x s' hI _ hrun => ?_).weaken (fun _ h => h)
      fun x s h => ⟨⟨h.2.2.1, h.2.2.2.1, fun a ha => by rw [h.1.2.1]; exact h.1.2.2 a ha, h.2.2.2.2⟩, h.2.1⟩)
    fun x => ?_
  · obtain ⟨r, fl, lab, -, hg, hv, -⟩ := hI.labelled.resolve_right fun h => hpe h.2.1
    obtain ⟨sel, st, wh⟩ := x
    obtain ⟨hT₁, hx₁, hS₁, hst₁, hal₁, hin₁, hbd₁, hids, hrep, hnd, -⟩ :=
      Refines.Signature.select_spec hI.table hv hrun
    have hv₁ := (hv.extend hI.table hT₁ hx₁).withPending hal₁ hin₁ hbd₁
    rw [← hst₁] at hv₁
    refine ⟨hst₁, ⟨hT₁, hS₁ ▸ hI.support⟩, hI.cache.extend hI.table.arity hx₁, r, fl, lab,
      by rw [hst₁]; exact hg, hv₁, hids, hrep, hnd⟩
  obtain ⟨sel, st, wh⟩ := x
  dsimp only
  refine Grow.assume fun hst => ?_
  -- The parameter facts of the selected state.
  have hpar : ∀ s, Picked context cp sel st s → Sets context st ∧
      st.syzygies.size = st.generators ∧ st.labels.index.size = 4 * st.basis.size ∧
      st.labels.multiplier.size = 4 * st.basis.size ∧
      st.labels.schreyer.size = 4 * st.basis.size := by
    intro s h
    obtain ⟨-, -, -, r, fl, lab, -, hv, -⟩ := h
    refine ⟨fun j hj => (hv.syzygy j (hv.syzygySize ▸ hj)).1, ?_, hv.aligned.index,
      hv.aligned.multiplier, hv.aligned.schreyer⟩
    unfold Signature.State.generators
    rw [hv.syzygySize, hv.leading]
  refine Stable.weaken (P := fun s => Picked context cp sel st s ∧ _) ?_
    (fun s h => ⟨h, hpar s h⟩) fun _ _ h => h
  refine Grow.assume fun ⟨hS, hm, hi, hmul, hsc⟩ => ?_
  refine Stable.bind (Q := fun _ s => Picked context cp sel st s) (Stable.modify _ id (fun _ => {})
    (fun _ _ => rfl) (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun s h => h.frame rfl rfl) fun _ => ?_
  refine Stable.ite (fun hse => ?_) fun hse => ?_
  · refine Stable.ite (fun _ => ?_) fun h => absurd rfl h
    exact empty_stable cp st wh cp.cache (fun s st h => h.frame rfl rfl) hcap'
  · refine Stable.bind (Q := fun R s => Built context st R s) (built_stable cp sel st hse)
      fun R => ?_
    refine Stable.ite (fun _ => empty_stable cp st wh R.cache (fun s st h => h.frame rfl rfl) hcap')
      fun hre => ?_
    refine Stable.bind (Q := fun _ s => Built context st R s) ?_ fun _ => ?_
    · unfold Signature.F4.bump
      exact Symbolic.stat_stable (f := f) (P := fun s => Built context st R s)
        (fun s st h => h.frame rfl rfl) (fun s =>
          { s with
            rows := s.rows + R.rows.size,
            signatureRows := s.signatureRows + R.rows.countP (·.selected) })
    refine Stable.bind (Q := fun _ s => Built context st R s) (Stable.spend (P := fun s => Built context st R s) _
      fun s h => h.frame rfl rfl)
      fun _ => ?_
    refine Stable.ite (p := Option.any (fun x => decide (cp.gate.subs > x))
      (if cp.policy = true then Signature.F4.workBound cp.gate.previous else none) = true) ?_ ?_
    · intro
      exact (handOver_stable (P := fun s => Built context st R s) cp .work
        fun s st h => h.frame rfl rfl).weaken (fun _ h => h) fun _ _ h =>
        Commits.of_ne (by rw [h.2]; nofun)
    intro hwk
    apply Stable.ite
    · intro
      exact (handOver_stable (P := fun s => Built context st R s) cp .dense
        fun s st h => h.frame rfl rfl).weaken (fun _ h => h) fun _ _ h =>
        Commits.of_ne (by rw [h.2]; nofun)
    intro hdn
    -- The ordered elimination.
    have hp3 : 3 ≤ context.field.modulus.toNat := by
      unfold Signature.supports at hsup
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
      have h2 := UInt64.lt_iff_toNat_lt.mp hsup.2
      have h3 : (2 : UInt64).toNat = 2 := rfl
      omega
    refine Stable.bind (Q := fun _ s => Built context st R s) ?_ fun out => ?_
    · have hO := Ordered.ordered_stable (f := f) (P := fun s => Built context st R s)
        { columns := R.columns, reducers := (Signature.F4.split R.rows).2, targets := #[],
          cache := R.cache }
        ⟨R.rows.map fun r => if r.selected = true then Native.Signature.selectedMode
          else if r.duplicate = true then Native.Signature.duplicateMode
          else Native.Signature.reducerMode⟩
        (Signature.F4.kept ⟨R.rows.map fun r => if r.selected = true then Native.Signature.selectedMode
          else if r.duplicate = true then Native.Signature.duplicateMode
          else Native.Signature.reducerMode⟩)
        (Option.map (fun x => x - cp.gate.subs)
          (if cp.policy = true then Signature.F4.workBound cp.gate.previous else none)) hp3 rfl
        (by simp [Signature.F4.split, ByteArray.size])
        (fun j hj => modes_le R.rows j (by simpa [Signature.F4.split] using hj))
        fun s s' ht hs h => h.frame ht hs
      refine hO.weaken (fun s h => ?_) fun _ _ h => h
      refine ⟨h, h.2.1, fun x hx => ?_, fun x hx id hid => ?_⟩
      · obtain ⟨row, hrow, he⟩ := mem_split hx
        rw [he]; exact h.2.2.1 row hrow
      · obtain ⟨row, hrow, he⟩ := mem_split hx
        rw [he] at hid
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hid
        exact h.2.2.2.1 row hrow i (List.mem_range.mp hi)
    obtain ⟨_ | pivots, subs⟩ := out
    · exact (handOver_stable (P := fun s => Built context st R s) cp .work fun s st h => h.frame rfl rfl).weaken
        (fun _ h => h) fun _ _ h => Commits.of_ne (by rw [h.2]; nofun)
    -- Classification.
    dsimp only
    simp only [LawfulMonad.bind_assoc]
    refine Stable.weaken (P := fun s => Built context st R s ∧
      ∀ k < (Signature.F4.split R.rows).1.size,
        (Signature.F4.split R.rows).1[k]!.sig.index < st.syzygies.size) ?_
      (fun s h => ⟨h, fun k hk => by
        rw [split_sig]; exact h.2.2.2.2 k (by simpa [Signature.F4.split] using hk)⟩)
      fun _ _ h => h
    refine Grow.assume fun hrows => ?_
    refine classify_bind (fun L x d₀ e₀ d₁ h => by rw [h]) ?_
    refine Stable.bind (Q := fun x s => (ArenaValid context s ∧
        (zeros (Signature.F4.split R.rows).1 pivots
          (List.range' 0 (Signature.F4.split R.rows).1.size)).2 ≤
          s.statistics.signature.zeroReductions) ∧
        (Keeps context st x.2 ∧ ∀ y ∈ x.1, y.2.index < st.syzygies.size)) ?_ fun x => ?_
    · refine ((Stable.and_post (R := fun _ s' => (zeros (Signature.F4.split R.rows).1 pivots
          (List.range' 0 (Signature.F4.split R.rows).1.size)).2 ≤
          s'.statistics.signature.zeroReductions)
        ((classify_stable st _ pivots hS hrows).weaken (fun s h => h.1) fun _ _ h => h)
        fun s L x s' _ _ hrun => ?_).weaken (fun _ h => h) fun x s h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
      obtain ⟨fr, st'⟩ := x
      rw [classify_zero hrun]
      omega
    obtain ⟨fr, st₂⟩ := x
    refine Grow.assume fun ⟨hk, hfr⟩ => ?_
    refine Stable.get_bind (fun L s s' _ hs hs' hv => ?_) fun s₁ hs₁ => ?_
    · simp only [zbase]
      rw [Nat.sub_sub_self hs.2, Nat.sub_sub_self hs'.2]
    simp only [zbase]
    rw [Nat.sub_sub_self hs₁.2]
    refine Stable.get_bind (fun L s s' _ _ _ hv => by rw [degree_eq hv]) fun s₂ hs₂ => ?_
    refine Stable.weaken (P := fun s => ArenaValid context s) ?_ (fun s h => h.1.1.1)
      fun _ _ h => h
    -- The facts of the classified state that growth reads.
    have hS₂ : Sets context st₂ := hk.2.2.2.2
    have hm₂ : st₂.syzygies.size = st₂.generators := by
      unfold Signature.State.generators at hm ⊢
      rw [hk.1, hk.2.2.2.1]; exact hm
    have hi₂ : st₂.labels.index.size = 4 * st₂.basis.size := by rw [hk.2.1, hk.2.2.1]; exact hi
    have hmul₂ : st₂.labels.multiplier.size = 4 * st₂.basis.size := by
      rw [hk.2.1, hk.2.2.1]; exact hmul
    have hsc₂ : st₂.labels.schreyer.size = 4 * st₂.basis.size := by
      rw [hk.2.1, hk.2.2.1]; exact hsc
    have hfr₂ : ∀ y ∈ fr, y.2.index < st₂.syzygies.size := by
      rw [hk.2.2.2.1]; exact hfr
    generalize Array.find? (fun x => s₂.table.degree (x.1.monomial 0) == 0) fr = o
    rcases o with _ | ⟨g, sg⟩
    swap
    · -- A unit element: complete, below the basis cap.
      dsimp only
      simp only [ite_bind']
      refine cap_stable { basis := 1 } ?_ fun L _ _ hb => by simp at hb ⊢; omega
      simp only [LawfulMonad.pure_bind]
      exact pure_forget (fun _ => rfl) fun _ _ => Commits.of_ne nofun
    dsimp only
    simp only [ite_bind', LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine Stable.ite (p := cp.policy = true) (fun _ => ?_) fun h => absurd hpol h
    refine Stable.get_bind (fun L s s' _ _ _ hv => by rw [degree_eq hv]) fun s₃ _ => ?_
    refine Stable.weaken (P := fun s => ArenaValid context s) ?_ (fun s h => h.1)
      fun _ _ h => h
    refine Stable.bind (Q := fun _ s => ArenaValid context s)
      (Stable.forIn_array (fun _ _ s => ArenaValid context s) (fun _ s => ArenaValid context s)
        (fun _ _ _ _ _ => Stable.pure _ fun _ h => h) fun _ _ h => h) fun gap => ?_
    refine Stable.bind (Q := fun _ s => ArenaValid context s)
      ((divisible_stable (fun T U => TableValid T context.variables ∧ Support.SupportValid U)
        st₂ _ fr).weaken (fun _ h => h) fun _ _ h => h) fun dv => ?_
    refine Stable.ite (p := wh = true) (fun _ => ?_) fun _ => ?_
    · split
      · rename_i reason _
        exact (handOver_stable (P := ArenaValid context) cp reason fun s st h => h).weaken
          (fun _ h => h) fun _ _ h => Commits.of_ne (by rw [h.2]; nofun)
      · simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        refine grow_bind st₂ fr ?_
        exact Stable.bind (grow_stable st₂ fr hS₂ hm₂ hi₂ hmul₂ hsc₂ hfr₂)
          fun _ => pure_forget (fun _ => rfl) fun _ _ _ => ⟨rfl, Nat.lt_succ_self _, hcap'⟩
    · refine grow_bind st₂ fr ?_
      exact Stable.bind (grow_stable st₂ fr hS₂ hm₂ hi₂ hmul₂ hsc₂ hfr₂)
        fun _ => pure_forget (fun _ => rfl) fun _ _ _ => ⟨rfl, Nat.lt_succ_self _, hcap'⟩

/-- **A labelled round is stable** on a supported context under the handover
policy, from the labelled invariant `Signature.Inv`; it reaches a labelled exit
for that invariant with the handover policy, and a round that stays at
`.rounds` advances. -/
theorem label_round {generators : Array RawPolynomial}
    (hsup : Signature.supports context = true)
    (sig : Signature.Checkpoint) (hp : sig.phase = .rounds) :
    Stable f (fun s => Refines.Signature.Inv context (generators.toList.map (denoteRaw context)) s sig ∧
        sig.policy = true)
      (label context generators sig)
      (fun sig' s' => Driver.Exit context (generators.toList.map (denoteRaw context))
        (fun s c => Refines.Signature.Inv context (generators.toList.map (denoteRaw context)) s c ∧
          c.policy = true) s' sig' ∧ Advances sig sig') := by
  have hr := Stable.and_post (R := fun a s' => Driver.Exit context
      (generators.toList.map (denoteRaw context))
      (Refines.Signature.Inv context (generators.toList.map (denoteRaw context))) s' a ∧
        sig.policy = true)
    (sig_round_stable (f := f) (F := generators.toList.map (denoteRaw context)) sig hsup)
    fun s L a s' ⟨hI, hpol⟩ _ hrun => by
      rw [run_bind] at hrun
      rcases hro : (Signature.F4.round context L { sig with batchSize := L.batchSize }).run s
        with ⟨_ | cp', w⟩ <;> rw [hro] at hrun
      · cases hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun |>.imp (fun h => (Except.ok.inj h).symm) id
      refine ⟨Refines.Signature.exit_batch ?_, hpol⟩
      exact (Refines.Signature.round_exit (cp := { sig with batchSize := L.batchSize }) ⟨hI.1, hI.2, hI.3, hI.4, hI.5⟩
          hp hro)
  refine (Stable.congr (y := fun L => Computation.spend L 1 >>= fun _ =>
      Signature.F4.round context L { sig with batchSize := L.batchSize } >>= fun r =>
        pure (forget r))
    (Stable.bind (Stable.spend 1 fun s h => ⟨inv_frame (s := s) rfl rfl h.1, h.2⟩) fun _ => hr)
    fun L _ => ?_).weaken (fun _ h => h) fun a s' ⟨hc, hx, hpol⟩ => ?_
  · simp only [label, Signature.F4.step, hp, map_bind]
    rfl
  refine ⟨?_, fun ha => ?_⟩
  · unfold Driver.Exit at hx ⊢
    cases hph : a.phase <;> simp only [hph] at hx ⊢
    all_goals first | exact hx | exact ⟨hx, (hc hph).1.trans hpol⟩
  · obtain ⟨-, h1, h2⟩ := hc ha
    exact ⟨h1, h2⟩

/-- The labelled input step keeps the handover policy of its checkpoint. -/
theorem label_policy {generators : Array RawPolynomial} {sig a : Signature.Checkpoint} {L : Limits}
    {s s' : Workspace} (hp : sig.phase = .input)
    (h : (label context generators sig L).run s = (.ok a, s')) : a.policy = sig.policy := by
  have e : label context generators sig L = (Computation.spend L 1 >>= fun _ =>
      Signature.F4.input context L generators sig.policy >>= fun r =>
        pure { r with batchSize := 0, policy := sig.policy }) := by
    simp only [label, Signature.F4.step, hp, map_bind]
    rfl
  rw [e, run_bind] at h
  rcases hs : (Computation.spend L 1).run s with ⟨_ | _, w⟩ <;> rw [hs] at h
  · cases h
  dsimp only at h
  rw [run_bind] at h
  rcases hi : (Signature.F4.input context L generators sig.policy).run w with ⟨_ | r, w'⟩ <;>
    rw [hi] at h
  · cases h
  cases h
  rfl

/-- **The labelled phase is stable** on a supported context under the handover
policy, for the labelled invariant `Signature.Inv` with the handover policy. -/
theorem labelled_stable {generators : Array RawPolynomial}
    (hraw : ∀ r ∈ generators, RawValid context r)
    (hsup : Signature.supports context = true) :
    LabelledStable context generators
      (fun s c => Refines.Signature.Inv context (generators.toList.map (denoteRaw context)) s c ∧
        c.policy = true) f where
  input sig hp hpol := (Stable.and_post (label_input (f := f) hraw hsup sig hp)
    fun _ _ _ _ _ _ hrun => label_policy hp hrun).weaken (fun _ h => h) fun a s' ⟨hx, hpa⟩ => by
      unfold Driver.Exit at hx ⊢
      cases hph : a.phase <;> simp only [hph] at hx ⊢
      all_goals first | exact hx | exact ⟨hx, hpa.trans hpol⟩
  round sig hp := label_round hsup sig hp

end HexGroebnerTheory.Refines.Settle.Phase

/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.label_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.label_round

/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.labelled_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.labelled_stable
