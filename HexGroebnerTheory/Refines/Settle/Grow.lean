/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Settle.Queue.F4
public import HexGroebnerTheory.Refines.Signature.Principal
import all HexGroebner.Signature.Basic
import all HexGroebner.Signature.Pairs
import all HexGroebnerTheory.Refines.Settle.Queue.Basic

@[expose] public section

/-! Stability of labelled basis growth: `State.push` (with `State.rankNewest`),
`State.principal` (with `State.addSyzygy`) and `State.install`.

Exhaustion is covered by the requirement and the representation errors are
hard caps. The one other error, `.matrix .dimensions` of `State.addSyzygy`,
needs a well-formed syzygy set of the index and a query of the right size
(`Sets`, `Keeps`). The native-kernel choice reads only the `nativeRows` flag. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Grow
open Hex.Groebner Computation

variable {context : Context} {f : Flags}

/-- The arena and support scratch are valid. -/
def ArenaValid (context : Context) (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Support.SupportValid s.support

theorem pack_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.pack { T with work := w } = Native.Vectors.pack T := by
  funext ids
  unfold Native.Vectors.pack Native.Vectors.packPortable
  suffices ∀ n i out, Native.Vectors.packFrom { T with work := w } ids n i out =
      Native.Vectors.packFrom T ids n i out from this _ _ _
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro i out; simp only [Native.Vectors.packFrom, ih]; rfl

theorem query_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.query { T with work := w } = Native.Vectors.query T := by
  funext ids
  unfold Native.Vectors.query Native.Vectors.queryPortable
  suffices ∀ n i out, Native.Vectors.queryFrom { T with work := w } ids n i out =
      Native.Vectors.queryFrom T ids n i out from this _ _ _
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro i out; simp only [Native.Vectors.queryFrom, ih]; rfl

theorem ratio_work (T : MonomialTable) (w : Nat) :
    Signature.State.ratio { T with work := w } = Signature.State.ratio T := by
  funext o st a b
  unfold Signature.State.ratio Signature.compareRatio Native.Vectors.ratio
    Native.Vectors.ratioPortable
  rfl

theorem rankNewest (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) :
    Stable f (fun s => R s.table s.support) (fun L => st.rankNewest context L)
      (fun st' s => R s.table s.support ∧
        st' = { st with rank := st'.rank, classes := st'.classes }) := by
  unfold Signature.State.rankNewest
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]; simp only [ratio_work]
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun _ _ _ _ => ?_) fun _ _ h => h).weaken
      (fun _ h => h.1) fun _ _ h => h) fun r => ?_
  · refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
      fun _ => ?_
    split <;> exact Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  split
  · exact Stable.pure _ fun _ h => ⟨h, rfl⟩
  · refine Stable.ite (fun _ => Stable.pure _ fun _ h => ⟨h, rfl⟩) fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
      fun _ => ?_
    refine Stable.bind (Q := fun _ s => R s.table s.support)
      (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
        (fun _ s => R s.table s.support) (fun _ _ _ _ => ?_) fun _ _ h => h)
      fun _ => Stable.pure _ fun _ h => ⟨h, rfl⟩
    exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h

/-- A change of the labelled statistics keeps the arena and the support scratch. -/
private theorem bump_stable (R : MonomialTable → SupportWorkspace → Prop)
    (g : SignatureStatistics → SignatureStatistics) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.State.bump g)
      (fun _ s => R s.table s.support) := by
  unfold Signature.State.bump
  exact Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun _ h => h

/-- A check of the basis size against the allowance is a structural bound. -/
theorem basis {α : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {n : Nat} {e : ComputeError} {y : Limits → Hex.Groebner.Computation α} (h : Stable f P y Q) :
    Stable f P (fun L => if n ≥ L.basis then (throw e : Hex.Groebner.Computation α) else y L) Q :=
  Stable.structural { basis := n + 1 } h fun L _ _ hb => by
    have : ¬ n ≥ L.basis := by simp only at hb; omega
    simp only [this, ↓reduceIte]

theorem pack (R : MonomialTable → SupportWorkspace → Prop) (T : MonomialTable)
    (ids : Array Nat) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.pack T ids)
      (fun _ s => R s.table s.support) := by
  unfold Signature.pack
  split
  · exact Stable.pure _ fun _ h => h
  · exact Stable.throw trivial

/-- The label fits the `u32` label buffers. -/
def Bounded (index multiplier schreyer : Nat) : Prop :=
  index ≤ 4294967295 ∧ multiplier ≤ 4294967295 ∧ schreyer ≤ 4294967295

theorem labels (R : MonomialTable → SupportWorkspace → Prop)
    (labels : Signature.Labels) (index multiplier schreyer : Nat) :
    Stable f (fun s => R s.table s.support) (fun L => labels.push L index multiplier schreyer)
      (fun l s => R s.table s.support ∧ Bounded index multiplier schreyer ∧
        l = Signature.snoc labels index multiplier schreyer) := by
  unfold Signature.Labels.push
  refine Stable.ite (fun _ => Stable.throw trivial) fun hb => ?_
  have hb' : Bounded index multiplier schreyer := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2⟩
  exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => ⟨h, hb', rfl⟩

/-- Appending a labelled element is stable; it keeps the leading monomials of
the generators and the syzygy sets, and appends the element and its label. -/
theorem push (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (g : BasisElement) (index multiplier schreyer : Nat) :
    Stable f (fun s => R s.table s.support)
      (fun L => st.push context L g index multiplier schreyer)
      (fun st' s => R s.table s.support ∧ st'.leading = st.leading ∧
        st'.syzygies = st.syzygies ∧ st'.basis = st.basis.push g ∧
        Bounded index multiplier schreyer ∧
        st'.labels = Signature.snoc st.labels index multiplier schreyer) := by
  unfold Signature.State.push
  refine Grow.basis ?_
  refine Stable.bind (Grow.labels R _ _ _ _) fun l => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ hs₀ => ?_
  · rw [table_of_values hv]; dsimp only; unfold Signature.pack; rw [pack_work]
  obtain ⟨-, hb, rfl⟩ := hs₀
  refine (?_ : Stable f (fun s => R s.table s.support) _ _).weaken (fun _ h => h.1.1)
    fun _ _ h => h
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Grow.pack R _ _) fun a => ?_
  refine Stable.bind (Grow.pack R _ _) fun b => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    (bump_stable R _) fun _ => ?_
  exact (Grow.rankNewest R _).weaken (fun _ h => h) fun st' _ ⟨h, e⟩ =>
    ⟨h, by rw [e], by rw [e], by rw [e], hb, by rw [e]⟩

private theorem native_eq {L : Limits} (hL : flags L = f) :
    Signature.State.native context L =
      (f.nativeRows && 0 < context.variables &&
        context.variables ≤ Native.Signature.maxArity) := by
  rw [← hL]; rfl

theorem absurd_stable {α : Type} {x : Limits → Hex.Groebner.Computation α}
    {Q : α → Workspace → Prop} : Stable f (fun _ => False) x Q :=
  fun _ => ⟨{}, .error (.representation .index), fun _ _ h => h.elim⟩

/-- The pair-allowance check of labelled installation: under a requirement of
`n` pairs it is the increment of the pair counter. -/
theorem charge {α : Type} {P P' : Workspace → Prop} {Q : α → Workspace → Prop} {n : Nat}
    {g : Limits → Workspace → Unit → Hex.Groebner.Computation α}
    {K : Limits → Hex.Groebner.Computation α}
    (hP : ∀ s, P s → P' { s with statistics.pairs := s.statistics.pairs + n })
    (hK : Stable f P' K Q) :
    Stable f P (fun L => (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun state =>
      if state.statistics.pairs + n > L.pairs then
        (MonadExcept.throw (ComputeError.exhausted .pairs) : Hex.Groebner.Computation Unit) >>=
          g L state
      else (set { state with statistics.pairs := state.statistics.pairs + n } :
        Hex.Groebner.Computation Unit) >>= fun _ => K L) Q := by
  refine Stable.guard (fun _ => { pairs := n })
    (y := fun L => (_root_.modify fun s => { s with statistics.pairs := s.statistics.pairs + n } :
      Hex.Groebner.Computation Unit) >>= fun _ => K L) ?_ fun s L _ _ hc => ?_
  · refine Stable.bind (Q := fun _ s => P' s) ?_ fun _ => hK
    exact Stable.modify _ id (fun _ => { pairs := n }) (fun _ _ => rfl)
      (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩) hP
  · have hp := hc.pairs
    simp only at hp
    have hn : ¬ s.statistics.pairs + n > L.pairs := by omega
    show ((if s.statistics.pairs + n > L.pairs then _ else _) :
      Hex.Groebner.Computation α).run s = _
    simp only [hn, ↓reduceIte]
    rfl

theorem install (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (n : Nat) :
    Stable f (fun s => R s.table s.support) (fun L => st.install context L n)
      (fun _ s => R s.table s.support) := by
  unfold Signature.State.install
  refine Stable.congr (y := ?y) ?h fun L hL => ?e
  case e => simp only [native_eq hL]; exact rfl
  case h =>
  refine charge (P' := fun s => R s.table s.support) (fun _ h => h) ?_
  refine Stable.ite (fun _ => Stable.bind (Q := fun _ _ => False) (Stable.throw trivial)
    fun _ => absurd_stable) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (bump_stable R _) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  exact Stable.pure _ fun _ h => h

/-- Every syzygy set of the state is well formed. -/
def Sets (context : Context) (st : Signature.State) : Prop :=
  ∀ j < st.syzygies.size, st.syzygies[j]!.valid context.variables = true

/-- What `State.addSyzygy` and `State.principal` keep: everything but the syzygy
sets, whose number is kept and which stay well formed. -/
def Keeps (context : Context) (st st' : Signature.State) : Prop :=
  st'.leading = st.leading ∧ st'.labels = st.labels ∧ st'.basis = st.basis ∧
    st'.syzygies.size = st.syzygies.size ∧ Sets context st'

theorem Keeps.trans {st st' st'' : Signature.State} (h : Keeps context st st')
    (h' : Keeps context st' st'') : Keeps context st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2⟩

/-- A fact about the parameters only, in the precondition, may be assumed. -/
theorem assume {α : Type} {P : Workspace → Prop} {C : Prop}
    {x : Limits → Hex.Groebner.Computation α} {Q : α → Workspace → Prop}
    (h : C → Stable f P x Q) : Stable f (fun s => P s ∧ C) x Q := by
  by_cases hC : C
  · exact (h hC).weaken (fun _ h => h.1) fun _ _ h => h
  · exact fun _ => ⟨{}, .error (.representation .index), fun _ _ h => absurd h.2 hC⟩

theorem query (R : MonomialTable → SupportWorkspace → Prop) (T : MonomialTable)
    (ids : Array Nat) (hT : T.arity = context.variables) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.query T ids)
      (fun q s => R s.table s.support ∧ q.size = 8 * context.variables) := by
  refine Stable.and_post (Q := fun _ s => R s.table s.support) ?_ fun s L q s' _ _ hrun => ?_
  · unfold Signature.query
    split
    · exact Stable.pure _ fun _ h => h
    · exact Stable.throw trivial
  · exact hT ▸ (Refines.Signature.query_spec hrun).2.1

theorem addSyzygy (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (index : Nat) (q : ByteArray) (hs : Sets context st)
    (hi : index < st.syzygies.size) (hq : q.size = 8 * context.variables) :
    Stable f (fun s => R s.table s.support) (fun L => st.addSyzygy context L index q)
      (fun st' s => R s.table s.support ∧ Keeps context st st') := by
  have hv := hs index hi
  rw [getElem!_pos st.syzygies index hi] at hv
  unfold Signature.State.addSyzygy
  simp only [Array.getElem?_eq_getElem hi, hv, hq, Bool.not_true, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b, hb⟩ : ∃ b, ∀ L, flags L = f → Signature.State.native context L = b :=
    ⟨_, fun _ hL => native_eq hL⟩
  refine Stable.congr (y := ?y) ?h fun L hL => ?e
  case e => simp only [hb L hL]; exact rfl
  case h =>
  rcases hr : (if b = true then Native.Signature.addSyzygy context.variables st.syzygies[index] q
    else Native.Signature.Syzygies.insert context.variables st.syzygies[index] q 0) with
    _ | ⟨set, inserted, work⟩
  · exact Stable.throw trivial
  have hins := Refines.Signature.insert_some hr
  have hval := (Refines.Signature.Syzygies.insert_spec hv hins).1
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => ⟨h, rfl, rfl, rfl, rfl, hs⟩) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (bump_stable R _) fun _ => ?_
  refine Stable.pure _ fun _ h => ⟨h, rfl, rfl, rfl, by simp, fun j hj => ?_⟩
  simp only [Array.size_set!] at hj
  have hj' : j < (st.syzygies.set! index set).size := by simpa [Array.set!] using hj
  rw [getElem!_pos _ j hj']
  by_cases e : index = j
  · subst e; simpa [Array.set!] using hval
  · have := hs j hj
    rw [getElem!_pos _ j hj] at this
    simp only [Array.set!]
    rwa [Array.getElem_setIfInBounds_ne _ e]

theorem principal (st : Signature.State) (n : Nat) (hs : Sets context st)
    (hsz : st.syzygies.size = st.generators) (hk : st.labels.indexAt n < st.generators) :
    Stable f (ArenaValid context) (fun L => st.principal context L n)
      (fun st' s => ArenaValid context s ∧ Keeps context st st') := by
  unfold Signature.State.principal
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]; dsimp only; rw [compare_work]
  dsimp only
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h.1)
    fun _ => ?_
  refine Stable.bind (Q := fun r s => ArenaValid context s ∧ Keeps context st r)
    ((Stable.forIn_range (Nat.zero_le _)
      (fun _ acc s => ArenaValid context s ∧ Keeps context st acc)
      (fun acc s => ArenaValid context s ∧ Keeps context st acc) (fun j _ hj acc => ?_)
      fun _ _ h => h).weaken (fun _ h => ⟨h, rfl, rfl, rfl, rfl, hs⟩) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  refine Grow.assume fun hacc => ?_
  have hk' : st.labels.indexAt n < acc.syzygies.size := by rw [hacc.2.2.2.1, hsz]; exact hk
  have hj' : j < acc.syzygies.size := by rw [hacc.2.2.2.1, hsz]; exact hj
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => ⟨h, hacc⟩) fun _ => ?_
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ hs₁ => ?_
  · rw [table_of_values hv]; dsimp only; unfold Signature.query; rw [query_work]
  have hT : s₁.table.arity = context.variables := hs₁.1.arity
  refine Stable.ite (fun _ => ?_) fun _ => ?_ <;>
  · refine Stable.bind ((Grow.query (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) _ _ hT).weaken (fun _ h => h.1) fun _ _ h => h) fun q => ?_
    refine Grow.assume fun hq => ?_
    refine Stable.bind ((Grow.addSyzygy (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) acc _ q hacc.2.2.2.2 (by assumption) hq).weaken (fun _ h => h)
      fun _ _ h => h) fun x => ?_
    exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hacc.trans hx⟩

end HexGroebnerTheory.Refines.Settle.Grow
