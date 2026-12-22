/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Settle.Close
public import HexGroebnerTheory.Refines.Settle.Solve
public import HexGroebnerTheory.Refines.Settle.Queue.F4
public import HexGroebnerTheory.Refines.Signature.Principal
public import HexGroebnerTheory.Refines.Signature.Contract
public import HexGroebnerTheory.Refines.Driver.Input
import all HexGroebner.Signature.F4
import all HexGroebner.Signature.Pairs
import all HexGroebner.Signature.Basic
import all HexGroebnerTheory.Refines.Settle.Queue.Basic

@[expose] public section

/-! Stability of the labelled input step (`Signature.F4.input`).

Input normalization, elimination and the exits before the labelled state are
the plain-F4 prefix. The labelled state is built by three loops over the
indexed generators: `State.push` appends element `i` with signature `eᵢ`,
`State.principal` inserts its principal syzygies, and `State.install` installs
its pairs. Exhaustion is covered by the requirement and the representation
errors are hard caps. The one other error, `.matrix .dimensions` of
`State.addSyzygy`, needs a well-formed syzygy set of the index and a query of
the right size: the push loop gives element `i` the index `i`, and the syzygy
sets start empty and stay well formed. The result is a labelled exit for `Signature.Inv`
(`label_input`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner Computation

variable {context : Context} {f : Flags}

/-- The arena and support scratch are valid. -/
private def ArenaValid (context : Context) (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Support.SupportValid s.support

/-- The labelled sugar degree is stable and keeps every property of the arena
and the support scratch. -/
private theorem degree_stable (R : MonomialTable → SupportWorkspace → Prop)
    (p : Hex.Groebner.Polynomial) :
    Stable f (fun s => R s.table s.support) (fun L => Signature.F4.degree L p)
      (fun _ s => R s.table s.support) := by
  unfold Signature.F4.degree
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [degree_work]
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun _ _ _ _ => Stable.pure _ fun _ h => h)
      fun _ _ h => h).weaken (fun _ h => h.1) fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h

private theorem unit_work (T : MonomialTable) (w : Nat) (echelon : Array BasisElement) :
    Signature.F4.unit { T with work := w } echelon = Signature.F4.unit T echelon := by
  unfold Signature.F4.unit; simp only [degree_work]

private theorem coprime_work (T : MonomialTable) (w : Nat) :
    Signature.coprime { T with work := w } = Signature.coprime T := by
  funext a b; unfold Signature.coprime; rfl

/-- The handover policy's decision before the first round is stable and keeps
every property of the arena and the support scratch. -/
private theorem direct_stable (R : MonomialTable → SupportWorkspace → Prop)
    (echelon : Array BasisElement) :
    Stable f (fun s => R s.table s.support) (fun L => Signature.F4.direct context L echelon)
      (fun _ s => R s.table s.support) := by
  unfold Signature.F4.direct
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]; dsimp only; rw [coprime_work]
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun i _ _ _ => ?_) fun _ _ h => h).weaken
      (fun _ h => h.1) fun _ _ h => h) fun r => ?_
  · refine Stable.bind (Q := fun _ s => R s.table s.support)
      (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
        (fun _ s => R s.table s.support) (fun j _ _ _ => ?_) fun _ _ h => h) fun r => ?_
    · refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
        fun _ => ?_
      exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
    · split <;> exact Stable.pure _ fun _ h => h
  · split <;> exact Stable.pure _ fun _ h => h

private theorem pack_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.pack { T with work := w } = Native.Vectors.pack T := by
  funext ids
  unfold Native.Vectors.pack Native.Vectors.packPortable
  suffices ∀ n i out, Native.Vectors.packFrom { T with work := w } ids n i out =
      Native.Vectors.packFrom T ids n i out from this _ _ _
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro i out; simp only [Native.Vectors.packFrom, ih]; rfl

private theorem query_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.query { T with work := w } = Native.Vectors.query T := by
  funext ids
  unfold Native.Vectors.query Native.Vectors.queryPortable
  suffices ∀ n i out, Native.Vectors.queryFrom { T with work := w } ids n i out =
      Native.Vectors.queryFrom T ids n i out from this _ _ _
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro i out; simp only [Native.Vectors.queryFrom, ih]; rfl

private theorem ratio_work (T : MonomialTable) (w : Nat) :
    Signature.State.ratio { T with work := w } = Signature.State.ratio T := by
  funext o st a b
  unfold Signature.State.ratio Signature.compareRatio Native.Vectors.ratio
    Native.Vectors.ratioPortable
  rfl

private theorem rankNewest_stable (R : MonomialTable → SupportWorkspace → Prop)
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
private theorem basis_check {α : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {n : Nat} {e : ComputeError} {y : Limits → Hex.Groebner.Computation α} (h : Stable f P y Q) :
    Stable f P (fun L => if n ≥ L.basis then (throw e : Hex.Groebner.Computation α) else y L) Q :=
  Stable.structural { basis := n + 1 } h fun L _ _ hb => by
    have : ¬ n ≥ L.basis := by simp only at hb; omega
    simp only [this, ↓reduceIte]

private theorem pack_stable (R : MonomialTable → SupportWorkspace → Prop) (T : MonomialTable)
    (ids : Array Nat) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.pack T ids)
      (fun _ s => R s.table s.support) := by
  unfold Signature.pack
  split
  · exact Stable.pure _ fun _ h => h
  · exact Stable.throw trivial

/-- The label fits the `u32` label buffers. -/
private def Bounded (index multiplier schreyer : Nat) : Prop :=
  index ≤ 4294967295 ∧ multiplier ≤ 4294967295 ∧ schreyer ≤ 4294967295

private theorem labels_stable (R : MonomialTable → SupportWorkspace → Prop)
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
private theorem push_stable (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (g : BasisElement) (index multiplier schreyer : Nat) :
    Stable f (fun s => R s.table s.support)
      (fun L => st.push context L g index multiplier schreyer)
      (fun st' s => R s.table s.support ∧ st'.leading = st.leading ∧
        st'.syzygies = st.syzygies ∧ st'.basis = st.basis.push g ∧
        Bounded index multiplier schreyer ∧
        st'.labels = Signature.snoc st.labels index multiplier schreyer) := by
  unfold Signature.State.push
  refine basis_check ?_
  refine Stable.bind (labels_stable R _ _ _ _) fun l => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ hs₀ => ?_
  · rw [table_of_values hv]; dsimp only; unfold Signature.pack; rw [pack_work]
  obtain ⟨-, hb, rfl⟩ := hs₀
  refine (?_ : Stable f (fun s => R s.table s.support) _ _).weaken (fun _ h => h.1.1)
    fun _ _ h => h
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (pack_stable R _ _) fun a => ?_
  refine Stable.bind (pack_stable R _ _) fun b => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    (bump_stable R _) fun _ => ?_
  exact (rankNewest_stable R _).weaken (fun _ h => h) fun st' _ ⟨h, e⟩ =>
    ⟨h, by rw [e], by rw [e], by rw [e], hb, by rw [e]⟩

private theorem native_eq {L : Limits} (hL : flags L = f) :
    Signature.State.native context L =
      (f.nativeRows && 0 < context.variables &&
        context.variables ≤ Native.Signature.maxArity) := by
  rw [← hL]; rfl

private theorem absurd_stable {α : Type} {x : Limits → Hex.Groebner.Computation α}
    {Q : α → Workspace → Prop} : Stable f (fun _ => False) x Q :=
  fun _ => ⟨{}, .error (.representation .index), fun _ _ h => h.elim⟩

/-- The pair-allowance check of labelled installation: under a requirement of
`n` pairs it is the increment of the pair counter. -/
private theorem charge {α : Type} {P P' : Workspace → Prop} {Q : α → Workspace → Prop} {n : Nat}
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

private theorem install_stable (R : MonomialTable → SupportWorkspace → Prop)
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
private def Sets (context : Context) (st : Signature.State) : Prop :=
  ∀ j < st.syzygies.size, st.syzygies[j]!.valid context.variables = true

/-- What `State.addSyzygy` and `State.principal` keep: everything but the syzygy
sets, whose number is kept and which stay well formed. -/
private def Keeps (context : Context) (st st' : Signature.State) : Prop :=
  st'.leading = st.leading ∧ st'.labels = st.labels ∧ st'.basis = st.basis ∧
    st'.syzygies.size = st.syzygies.size ∧ Sets context st'

private theorem Keeps.trans {st st' st'' : Signature.State} (h : Keeps context st st')
    (h' : Keeps context st' st'') : Keeps context st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2⟩

/-- A fact about the parameters only, in the precondition, may be assumed. -/
private theorem const_stable {α : Type} {P : Workspace → Prop} {C : Prop}
    {x : Limits → Hex.Groebner.Computation α} {Q : α → Workspace → Prop}
    (h : C → Stable f P x Q) : Stable f (fun s => P s ∧ C) x Q := by
  by_cases hC : C
  · exact (h hC).weaken (fun _ h => h.1) fun _ _ h => h
  · exact fun _ => ⟨{}, .error (.representation .index), fun _ _ h => absurd h.2 hC⟩

private theorem query_stable (R : MonomialTable → SupportWorkspace → Prop) (T : MonomialTable)
    (ids : Array Nat) (hT : T.arity = context.variables) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.query T ids)
      (fun q s => R s.table s.support ∧ q.size = 8 * context.variables) := by
  refine Stable.and_post (Q := fun _ s => R s.table s.support) ?_ fun s L q s' _ _ hrun => ?_
  · unfold Signature.query
    split
    · exact Stable.pure _ fun _ h => h
    · exact Stable.throw trivial
  · exact hT ▸ (Refines.Signature.query_spec hrun).2.1

private theorem addSyzygy_stable (R : MonomialTable → SupportWorkspace → Prop)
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

private theorem principal_stable (st : Signature.State) (n : Nat) (hs : Sets context st)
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
  refine const_stable fun hacc => ?_
  have hk' : st.labels.indexAt n < acc.syzygies.size := by rw [hacc.2.2.2.1, hsz]; exact hk
  have hj' : j < acc.syzygies.size := by rw [hacc.2.2.2.1, hsz]; exact hj
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => ⟨h, hacc⟩) fun _ => ?_
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ hs₁ => ?_
  · rw [table_of_values hv]; dsimp only; unfold Signature.query; rw [query_work]
  have hT : s₁.table.arity = context.variables := hs₁.1.arity
  refine Stable.ite (fun _ => ?_) fun _ => ?_ <;>
  · refine Stable.bind ((query_stable (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) _ _ hT).weaken (fun _ h => h.1) fun _ _ h => h) fun q => ?_
    refine const_stable fun hq => ?_
    refine Stable.bind ((addSyzygy_stable (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) acc _ q hacc.2.2.2.2 (by assumption) hq).weaken (fun _ h => h)
      fun _ _ h => h) fun x => ?_
    exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hacc.trans hx⟩

/-- The labelled state of the indexed generators, built from the reduced row
echelon generators: the tail of `Signature.F4.input` after the exits. -/
private def build (context : Context) (limits : Limits) (echelon : Array BasisElement) :
    Hex.Groebner.Computation Signature.Checkpoint := do
  let leads := (← Computation.sort context limits (echelon.map (·.polynomial.monomial 0))).reverse
  spend limits echelon.size
  let positions := echelon.zipIdx.foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  let generators := leads.map fun lead => echelon[positions[lead]!]!
  let one ← Computation.intern limits (Array.replicate context.variables 0)
  let m := generators.size
  let mut state : Signature.State := { leading := leads, members := Array.replicate m #[],
                                       syzygies := Array.replicate m {} }
  for i in [:m] do state ← state.push context limits generators[i]! i one leads[i]!
  for i in [:m] do state ← state.principal context limits i
  for i in [:m] do state ← state.install context limits i
  return { phase := .rounds, state, echelon }

/-- The labelled state after `i` pushes: the generators' leading monomials and
the empty syzygy sets are kept, and element `k < i` has index `k`. -/
private def Labelled (leads : Array Nat) (m i : Nat) (acc : Signature.State) : Prop :=
  acc.leading = leads ∧ acc.syzygies = Array.replicate m {} ∧
    acc.labels.index.size = 4 * i ∧ acc.labels.multiplier.size = 4 * i ∧
    acc.labels.schreyer.size = 4 * i ∧ ∀ k < i, acc.labels.indexAt k = k

/-- The push loop after `i` elements, over a valid arena and support scratch. -/
private def Grown (context : Context) (leads : Array Nat) (m i : Nat) (acc : Signature.State)
    (s : Workspace) : Prop :=
  ArenaValid context s ∧ Labelled leads m i acc

private theorem build_stable (echelon : Array BasisElement) :
    Stable f (ArenaValid context) (fun L => build context L echelon) (fun _ _ => True) := by
  unfold build
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.of_values fun v =>
    (Stable.sort f context _ v fun T S => TableValid T context.variables ∧
      Support.SupportValid S).weaken (fun s ⟨h, hv⟩ => ⟨hv, h.1.coherent, h⟩)
      fun _ _ h => h.2.2.2) fun sorted => ?_
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  dsimp only
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.of_values fun v =>
    (const_stable (P := fun s => ArenaValid context s ∧ values s = v)
      (C := Support.SupportValid v.support) fun hS =>
      (Stable.intern f context.variables _ v).weaken (fun s ⟨h, hv⟩ => ⟨hv, h.1, by simp⟩)
        fun _ s h => ⟨h.valid, h.support ▸ hS⟩).weaken
      (fun s ⟨h, hv⟩ => ⟨⟨h, hv⟩, by rw [← hv]; exact h.2⟩) fun _ _ h => h) fun one => ?_
  simp only [Array.size_map, Array.size_reverse]
  have hM : sorted.reverse.size = sorted.size := Array.size_reverse
  refine Stable.bind (Q := fun r s => Grown context sorted.reverse sorted.size sorted.size r s)
    ((Stable.forIn_range (Nat.zero_le _) (Grown context sorted.reverse sorted.size)
      (Grown context sorted.reverse sorted.size sorted.size) (fun i _ hi acc => ?_)
      fun _ _ h => h).weaken (fun _ h => ⟨h, rfl, rfl, rfl, rfl, rfl,
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩) fun _ _ h => h) fun st₀ => ?_
  · refine (const_stable (P := ArenaValid context) fun hacc => ?_).weaken
      (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
    obtain ⟨hl, hsy, hi₁, hi₂, hi₃, hidx⟩ := hacc
    refine Stable.bind ((push_stable (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) acc _ i one _).weaken (fun _ h => h) fun _ _ h => h) fun x => ?_
    refine Stable.pure _ fun s ⟨h, hl', hsy', _, hb, hlab⟩ => ?_
    refine ⟨h, hl'.trans hl, hsy'.trans hsy, ?_, ?_, ?_, fun k hk => ?_⟩
    · rw [hlab]; simp [Refines.Signature.snoc, hi₁, Width.bytes]; omega
    · rw [hlab]; simp [Refines.Signature.snoc, hi₂, Width.bytes]; omega
    · rw [hlab]; simp [Refines.Signature.snoc, hi₃, Width.bytes]; omega
    · rw [hlab, (Refines.Signature.snoc_at hi₁ hi₂ hi₃ hb.1 hb.2.1 hb.2.2
        (Nat.le_of_lt_succ hk)).1]
      split
      · exact hidx k ‹_›
      · omega
  refine (const_stable (P := ArenaValid context) fun h₀ => ?_).weaken
    (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
  obtain ⟨hl, hsy, -, -, -, hidx⟩ := h₀
  have hs₀ : Sets context st₀ := fun j hj => by
    rw [hsy] at hj ⊢
    simp only [Array.size_replicate] at hj
    rw [getElem!_pos _ j (by simpa using hj)]
    simp [Native.Signature.Syzygies.valid, Native.Signature.Syzygies.size]
  refine Stable.bind (Q := fun _ s => ArenaValid context s)
    ((Stable.forIn_range (Nat.zero_le _)
      (fun _ acc s => ArenaValid context s ∧ Keeps context st₀ acc)
      (fun acc s => ArenaValid context s ∧ Keeps context st₀ acc) (fun i _ hi acc => ?_)
      fun _ _ h => h).weaken (fun _ h => ⟨h, rfl, rfl, rfl, rfl, hs₀⟩) fun _ _ h => h.1)
    fun st₁ => ?_
  · refine const_stable fun hacc => ?_
    have hg : acc.generators = sorted.size := by
      unfold Signature.State.generators; rw [hacc.1, hl, hM]
    refine Stable.bind (principal_stable acc i hacc.2.2.2.2
      (by rw [hacc.2.2.2.1, hsy, hg, Array.size_replicate])
      (by rw [hacc.2.1, hidx i hi, hg]; exact hi)) fun x => ?_
    exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hacc.trans hx⟩
  refine Stable.bind (Q := fun _ s => ArenaValid context s)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => ArenaValid context s)
      (fun _ s => ArenaValid context s) (fun i _ _ acc => ?_) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ _ => trivial
  exact Stable.bind (install_stable (fun T S => TableValid T context.variables ∧
    Support.SupportValid S) acc i) fun _ => Stable.pure _ fun _ h => h

/-- The labelled input normalization is stable from a valid arena and support
scratch. -/
private theorem input_stable (generators : Array RawPolynomial)
    (hraw : ∀ r ∈ generators, RawValid context r) (policy : Bool) :
    Stable f (fun s => TableValid s.table context.variables ∧ Support.SupportValid s.support)
      (fun L => Signature.F4.input context L generators policy) (fun _ _ => True) := by
  unfold Signature.F4.input
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  let I : Nat → Array BasisElement → Workspace → Prop :=
    fun _ acc s => ArenaValid context s ∧ ∀ t ∈ acc, Canonical context s.table t.polynomial
  refine Stable.bind (Q := I generators.size) ((Stable.forIn_range (Nat.zero_le _) I
    (I generators.size) (fun i _ hi acc => ?_) fun _ _ h => h).weaken (fun _ h => ⟨h, by simp⟩)
    fun _ _ h => h) fun acc => ?_
  · have hr : RawValid context generators[i]! := by
      rw [getElem!_pos generators i hi]; exact hraw _ (Array.getElem_mem hi)
    refine Stable.bind (Q := fun p s => ArenaValid context s ∧
        (∀ t ∈ acc, Canonical context s.table t.polynomial) ∧ Canonical context s.table p)
      ((Stable.and_post (Stable.of_values fun v => (Stable.normalize f context i hr v).weaken
        (fun s ⟨hs, hv⟩ => ⟨hv, hs.1.1⟩) fun _ _ _ => True.intro)
        fun s L p s' hs _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2) fun p => ?_
    · obtain ⟨hT₁, hx₁, hS₁, hp, -⟩ := normalize_ok hs.1.1 hr hrun
      exact ⟨⟨hT₁, hS₁ ▸ hs.1.2⟩, fun t ht => (hs.2 t ht).extend hs.1.1.arity hx₁, hp⟩
    refine Stable.bind (Q := fun _ s => ArenaValid context s ∧
        (∀ t ∈ acc, Canonical context s.table t.polynomial) ∧ Canonical context s.table p)
      (degree_stable (R := fun T S => (TableValid T context.variables ∧
        Support.SupportValid S) ∧ (∀ t ∈ acc, Canonical context T t.polynomial) ∧
          Canonical context T p) p) fun sugar => ?_
    refine Stable.ite (fun _ => Stable.pure _ fun s ⟨h, hc, hp⟩ => ⟨h, fun t ht => ?_⟩)
      fun _ => Stable.pure _ fun s ⟨h, hc, _⟩ => ⟨h, hc⟩
    rcases Array.mem_push.mp ht with ht | rfl
    · exact hc t ht
    · exact hp
  refine Stable.bind (Close.prepare_stable (basis := #[]) (targets := acc) _
    fun s ⟨⟨hT, hS⟩, hC⟩ => ⟨hT, hS, by simp, hC⟩) fun M => ?_
  refine Stable.bind ((eliminate_stable context f M (P := ArenaValid context)
    fun s s' ht hs h => ⟨ht ▸ h.1, hs ▸ h.2⟩).weaken
    (fun s ⟨_, _, hP⟩ => ⟨⟨hP.table, hP.support⟩, hP.valid⟩) fun _ _ h => h.1) fun echelon => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ hs₀ => ?_
  · rw [table_of_values hv, unit_work]
  rcases hu : Signature.F4.unit s₀.table echelon with _ | g
  · dsimp only
    refine Stable.ite (fun _ => ?_) fun _ =>
      Stable.congr ((build_stable (context := context) echelon).weaken (fun _ h => h.1)
        fun _ _ h => h) fun _ _ => rfl
    refine Stable.bind ((direct_stable (R := fun T S => TableValid T context.variables ∧
      Support.SupportValid S) echelon).weaken (fun _ h => h.1) fun _ _ h => h) fun r => ?_
    rcases r with _ | reason
    · exact Stable.congr (build_stable (context := context) echelon) fun _ _ => rfl
    · exact Stable.bind (Q := fun _ _ => True) (by
        unfold Signature.F4.bump
        exact Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
          (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
          fun _ _ => trivial) fun _ => Stable.pure _ fun _ _ => trivial
  · refine Stable.structural { basis := 1 }
      (Stable.pure ({ phase := .complete, state := { basis := #[g] } } : Signature.Checkpoint)
        fun _ _ => trivial) fun L _ _ hb => ?_
    have : (L.basis == 0) = false := by simp only at hb; simp; omega
    simp only [this]
    rfl

private theorem map_run {α β : Type} (g : α → β) (x : Hex.Groebner.Computation α)
    (s : Workspace) :
    (g <$> x).run s = match x.run s with
      | (.ok a, w) => (.ok (g a), w)
      | (.error e, w) => (.error e, w) := by
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind]
  rcases x s with ⟨_ | a, w⟩ <;> rfl

/-- **The labelled input step is stable** on a context the signature route
supports, from a valid arena and support scratch, once the result forgets the
batch cap read from the allowances; it reaches a labelled exit for the labelled
invariant `Signature.Inv`. -/
theorem label_input {generators : Array RawPolynomial}
    (hraw : ∀ r ∈ generators, RawValid context r)
    (hsup : Hex.Groebner.Signature.supports context = true)
    (sig : Signature.Checkpoint) (hp : sig.phase = .input) :
    Stable f (fun s => TableValid s.table context.variables ∧ Support.SupportValid s.support)
      (fun L => (fun c : Signature.Checkpoint => { c with batchSize := 0 }) <$>
        Signature.F4.step context L generators { sig with batchSize := L.batchSize })
      (fun sig' s' => Driver.Exit context (generators.toList.map (denoteRaw context))
        (Refines.Signature.Inv context (generators.toList.map (denoteRaw context))) s' sig') := by
  refine (Stable.and_post (Q := fun _ _ => True) ?_ fun s L a s' ⟨hT, hS⟩ _ hrun => ?_).weaken
    (fun _ h => h) fun _ _ h => h.2
  · refine Stable.congr (y := fun L => Computation.spend L 1 >>= fun _ =>
      Signature.F4.input context L generators sig.policy >>= fun r =>
        pure { r with batchSize := 0, policy := sig.policy }) ?_ fun L _ => ?_
    · exact Stable.bind (Q := fun _ s => TableValid s.table context.variables ∧
        Support.SupportValid s.support) (Stable.spend _ fun _ h => h) fun _ =>
        Stable.bind (input_stable generators hraw sig.policy) fun _ =>
          Stable.pure _ fun _ _ => trivial
    · simp only [Signature.F4.step, hp, map_bind]
      rfl
  rw [map_run] at hrun
  rcases hst : (Signature.F4.step context L generators
    { sig with batchSize := L.batchSize }).run s with ⟨_ | cp', w⟩ <;> rw [hst] at hrun
  · cases hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun |>.imp (fun h => (Except.ok.inj h).symm) id
  refine Refines.Signature.exit_batch ?_
  rcases Driver.input_exit (I := Refines.Signature.Inv context
      (generators.toList.map (denoteRaw context))) (cp := { sig with batchSize := L.batchSize })
      hraw hp hT hS hst with hr | h
  · have := (Refines.Signature.contract hraw).input L s _ { sig with batchSize := L.batchSize }
      cp' hsup hp hT hS hst hr
    unfold Driver.Exit
    rw [hr]
    exact this
  · exact h

end HexGroebnerTheory.Refines.Settle.Phase

/--
info: 'HexGroebnerTheory.Refines.Settle.Phase.label_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Phase.label_input
