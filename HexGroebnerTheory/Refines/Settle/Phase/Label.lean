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
public import HexGroebnerTheory.Refines.Settle.Grow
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
(`label_input`).

Of the labelled round, the classification of the reduced rows
(`Signature.F4.classify`), the divisibility count of the handover gate
(`Signature.F4.divisible`) and the growth by the new elements (`grow`) are
stable. The growth lemmas of `State.push`, `State.principal` and
`State.install` are in `Settle.Grow`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner Computation Grow

variable {context : Context} {f : Flags}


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
    (Grow.assume (P := fun s => ArenaValid context s ∧ values s = v)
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
  · refine (Grow.assume (P := ArenaValid context) fun hacc => ?_).weaken
      (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
    obtain ⟨hl, hsy, hi₁, hi₂, hi₃, hidx⟩ := hacc
    refine Stable.bind ((Grow.push (fun T S => TableValid T context.variables ∧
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
  refine (Grow.assume (P := ArenaValid context) fun h₀ => ?_).weaken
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
  · refine Grow.assume fun hacc => ?_
    have hg : acc.generators = sorted.size := by
      unfold Signature.State.generators; rw [hacc.1, hl, hM]
    refine Stable.bind (Grow.principal acc i hacc.2.2.2.2
      (by rw [hacc.2.2.2.1, hsy, hg, Array.size_replicate])
      (by rw [hacc.2.1, hidx i hi, hg]; exact hi)) fun x => ?_
    exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hacc.trans hx⟩
  refine Stable.bind (Q := fun _ s => ArenaValid context s)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => ArenaValid context s)
      (fun _ s => ArenaValid context s) (fun i _ _ acc => ?_) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ _ => trivial
  exact Stable.bind (Grow.install (fun T S => TableValid T context.variables ∧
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

/-- A change of the labelled statistics keeps every property of the arena and
the support scratch. -/
private theorem bump_stable {R : MonomialTable → SupportWorkspace → Prop}
    (g : SignatureStatistics → SignatureStatistics) :
    Stable f (fun s => R s.table s.support) (fun _ => Signature.F4.bump g)
      (fun _ s => R s.table s.support) := by
  unfold Signature.F4.bump
  exact Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun _ h => h

/-- Classification of the reduced rows is stable; it keeps the labelled state
but its syzygy sets, and the new elements carry the signatures of rows. -/
private theorem classify_stable (st : Signature.State) (rows : Array Signature.Row)
    (pivots : Array (Nat × Nat × Option Hex.Groebner.Polynomial)) (hs : Sets context st)
    (hrows : ∀ k < rows.size, rows[k]!.sig.index < st.syzygies.size) :
    Stable f (ArenaValid context) (fun L => Signature.F4.classify context L st rows pivots)
      (fun r s => ArenaValid context s ∧ Keeps context st r.2 ∧
        ∀ x ∈ r.1, x.2.index < st.syzygies.size) := by
  unfold Signature.F4.classify
  let I : Nat → Signature.State × Array (Hex.Groebner.Polynomial × Signature.Sig) × Nat →
      Workspace → Prop := fun _ acc s => ArenaValid context s ∧ Keeps context st acc.1 ∧
        ∀ x ∈ acc.2.1, x.2.index < st.syzygies.size
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := I rows.size) ((Stable.forIn_range (Nat.zero_le _) I (I rows.size)
    (fun i _ hi acc => ?_) fun _ _ h => h).weaken
      (fun _ h => ⟨h, ⟨rfl, rfl, rfl, rfl, hs⟩, by simp⟩) fun _ _ h => h)
    fun r => Stable.pure _ fun _ h => h
  obtain ⟨state, fresh, next⟩ := acc
  refine Grow.assume fun ⟨hk₁, hk₂⟩ => ?_
  have hidx : rows[i]!.sig.index < state.syzygies.size := hk₁.2.2.2.1 ▸ hrows i hi
  dsimp only
  refine Stable.ite (fun _ => ?_) (fun _ => ?_) <;>
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => ⟨h, hk₁, hk₂⟩) fun _ => ?_ <;>
  refine Stable.ite (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | (refine Stable.bind (Q := fun _ s => ArenaValid context s)
         (bump_stable (R := fun T S => TableValid T context.variables ∧
           Support.SupportValid S) _) fun _ => ?_
       refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ hs₁ => ?_
       · rw [table_of_values hv]; dsimp only; unfold Signature.query; rw [query_work]
       refine Stable.bind ((Grow.query (fun T S => TableValid T context.variables ∧
         Support.SupportValid S) _ _ hs₁.1.arity).weaken (fun _ h => h.1) fun _ _ h => h)
         fun q => ?_
       refine Grow.assume fun hq => ?_
       refine Stable.bind ((Grow.addSyzygy (fun T S => TableValid T context.variables ∧
         Support.SupportValid S) state _ q hk₁.2.2.2.2 hidx hq).weaken (fun _ h => h)
         fun _ _ h => h) fun x => ?_
       exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hk₁.trans hx, hk₂⟩)
    | (split
       · refine Stable.pure _ fun _ h => ⟨h, hk₁, fun x hx => ?_⟩
         rcases Array.mem_push.mp hx with hx | rfl
         · exact hk₂ x hx
         · exact hrows i hi
       · exact Stable.pure _ fun _ h => ⟨h, hk₁, hk₂⟩)

private theorem divides_work (T : MonomialTable) (w : Nat) :
    MonomialTable.divides { T with work := w } = MonomialTable.divides T := by
  funext a b; unfold MonomialTable.divides; rfl

/-- The portable divisibility scan of the new elements is stable. -/
private theorem divisibleLoop_stable (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (old : Nat) (fresh : Array (Hex.Groebner.Polynomial × Signature.Sig)) :
    Stable f (fun s => R s.table s.support)
      (fun L => Signature.F4.divisibleLoop context L st old fresh)
      (fun _ s => R s.table s.support) := by
  unfold Signature.F4.divisibleLoop
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]; simp only [mask_work, divides_work]
  dsimp only
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_array (fun _ _ s => R s.table s.support) (fun _ s => R s.table s.support)
      (fun _ _ _ _ _ => ?_) fun _ _ h => h).weaken (fun _ h => h.1) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun _ _ _ _ => ?_) fun _ _ h => h) fun _ => ?_
  · refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ h => h
    refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
      fun _ => ?_
    exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
  · exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h

/-- The charges of the native divisibility scan are stable. -/
private theorem charge_stable (R : MonomialTable → SupportWorkspace → Prop)
    (arity old n : Nat) (found : ByteArray) :
    Stable f (fun s => R s.table s.support)
      (fun L => Signature.F4.charge L arity old n found) (fun _ s => R s.table s.support) := by
  unfold Signature.F4.charge
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    (Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun _ _ _ _ => ?_) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spendEach _ _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => h

/-- The count of new elements divisible by an older one is stable. -/
private theorem divisible_stable (R : MonomialTable → SupportWorkspace → Prop)
    (st : Signature.State) (old : Nat) (fresh : Array (Hex.Groebner.Polynomial × Signature.Sig)) :
    Stable f (fun s => R s.table s.support)
      (fun L => Signature.F4.divisible context L st old fresh)
      (fun _ s => R s.table s.support) := by
  unfold Signature.F4.divisible
  have hn : ∀ L, flags L = f → L.nativeRows = f.nativeRows := fun L hL => by rw [← hL]; rfl
  refine Stable.get_bind (fun L s s' hL _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
  refine Stable.congr (y := ?y) ?h fun L hL => ?e
  case e => simp only [hn L hL]; exact rfl
  case h =>
  split
  · split
    · exact (charge_stable R _ _ _ _).weaken (fun _ h => h.1) fun _ _ h => h
    · exact (divisibleLoop_stable R _ _ _).weaken (fun _ h => h.1) fun _ _ h => h
  · exact (divisibleLoop_stable R _ _ _).weaken (fun _ h => h.1) fun _ _ h => h

/-- The growth of the labelled state by the new elements of a round, as the
tail of `Signature.F4.round` runs it. -/
private def grow (context : Context) (limits : Limits) (state : Signature.State)
    (fresh : Array (Hex.Groebner.Polynomial × Signature.Sig)) :
    Hex.Groebner.Computation Signature.State := do
  let start := state.basis.size
  let mut state := state
  for (g, sig) in fresh do
    let t ← Computation.combine limits .quotient sig.schreyer state.leading[sig.index]!
    state ← state.push context limits ⟨g, (← get).table.degree sig.schreyer⟩ sig.index t
      sig.schreyer
  for n in [start:state.basis.size] do state ← state.principal context limits n
  for n in [start:state.basis.size] do state ← state.install context limits n
  return state

/-- The labelled state during `grow`'s push loop from `st`: the generators'
leading monomials and the syzygy sets are kept, the label buffers are aligned
with the basis, and every new element has the index of a generator. -/
private def Grew (st acc : Signature.State) : Prop :=
  acc.leading = st.leading ∧ acc.syzygies = st.syzygies ∧
    acc.labels.index.size = 4 * acc.basis.size ∧
    acc.labels.multiplier.size = 4 * acc.basis.size ∧
    acc.labels.schreyer.size = 4 * acc.basis.size ∧ st.basis.size ≤ acc.basis.size ∧
    ∀ k, st.basis.size ≤ k → k < acc.basis.size → acc.labels.indexAt k < st.syzygies.size

private theorem grow_stable (st : Signature.State)
    (fresh : Array (Hex.Groebner.Polynomial × Signature.Sig)) (hs : Sets context st)
    (hm : st.syzygies.size = st.generators)
    (hi : st.labels.index.size = 4 * st.basis.size)
    (hmul : st.labels.multiplier.size = 4 * st.basis.size)
    (hsc : st.labels.schreyer.size = 4 * st.basis.size)
    (hfresh : ∀ x ∈ fresh, x.2.index < st.syzygies.size) :
    Stable f (ArenaValid context) (fun L => grow context L st fresh)
      (fun _ s => ArenaValid context s) := by
  unfold grow
  dsimp only
  refine Stable.bind (Q := fun r s => ArenaValid context s ∧ Grew st r)
    ((Stable.forIn_array (fun _ acc s => ArenaValid context s ∧ Grew st acc)
      (fun acc s => ArenaValid context s ∧ Grew st acc) (fun pre a suf hxs acc => ?_)
      fun _ _ h => h).weaken (fun _ h => ⟨h, rfl, rfl, hi, hmul, hsc, le_rfl,
        fun _ h₁ h₂ => absurd h₂ (by omega)⟩) fun _ _ h => h) fun st₁ => ?_
  · have ha : a ∈ fresh := by
      rw [← Array.mem_toList_iff, hxs]; simp
    obtain ⟨g, sig⟩ := a
    have hix : sig.index < st.syzygies.size := hfresh _ ha
    refine Grow.assume fun hacc => ?_
    obtain ⟨hl, hsy, h₁, h₂, h₃, hle, hidx⟩ := hacc
    dsimp only
    refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.of_values fun v =>
      (Grow.assume (P := fun s => ArenaValid context s ∧ values s = v)
        (C := Support.SupportValid v.support) fun hS =>
        (Stable.combine f context.variables _ _ _ v).weaken (fun s ⟨h, hv⟩ => ⟨hv, h.1⟩)
          fun _ s h => ⟨h.valid, h.support ▸ hS⟩).weaken
        (fun s ⟨h, hv⟩ => ⟨⟨h, hv⟩, by rw [← hv]; exact h.2⟩) fun _ _ h => h) fun t => ?_
    refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ _ => ?_
    · rw [table_of_values hv]; simp only [degree_work]
    refine Stable.bind ((Grow.push (fun T S => TableValid T context.variables ∧
      Support.SupportValid S) acc _ sig.index t sig.schreyer).weaken (fun _ h => h.1)
      fun _ _ h => h) fun x => ?_
    refine Stable.pure _ fun s ⟨h, hl', hsy', hb', hbd, hlab⟩ => ?_
    have hn : x.basis.size = acc.basis.size + 1 := by rw [hb']; simp
    refine ⟨h, hl'.trans hl, hsy'.trans hsy, ?_, ?_, ?_, by omega, fun k hk₁ hk₂ => ?_⟩
    · rw [hlab, hn]; simp [Refines.Signature.snoc, h₁, Width.bytes]; omega
    · rw [hlab, hn]; simp [Refines.Signature.snoc, h₂, Width.bytes]; omega
    · rw [hlab, hn]; simp [Refines.Signature.snoc, h₃, Width.bytes]; omega
    · rw [hlab, (Refines.Signature.snoc_at h₁ h₂ h₃ hbd.1 hbd.2.1 hbd.2.2
        (by omega)).1]
      split
      · exact hidx k hk₁ ‹_›
      · exact hix
  refine (Grow.assume (P := ArenaValid context) fun h₀ => ?_).weaken
    (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
  obtain ⟨hl, hsy, -, -, -, hle, hidx⟩ := h₀
  have hs₁ : Sets context st₁ := by unfold Sets; rw [hsy]; exact hs
  have hg : st₁.generators = st.syzygies.size := by
    unfold Signature.State.generators; rw [hl, hm]; rfl
  refine Stable.bind (Q := fun r s => ArenaValid context s ∧ Keeps context st₁ r)
    ((Stable.forIn_range hle (fun _ acc s => ArenaValid context s ∧ Keeps context st₁ acc)
      (fun acc s => ArenaValid context s ∧ Keeps context st₁ acc) (fun i hi₁ hi₂ acc => ?_)
      fun _ _ h => h).weaken (fun _ h => ⟨h, rfl, rfl, rfl, rfl, hs₁⟩) fun _ _ h => h)
    fun st₂ => ?_
  · refine Grow.assume fun hacc => ?_
    have hg' : acc.generators = st.syzygies.size := by
      unfold Signature.State.generators; rw [hacc.1]; exact hg
    refine Stable.bind (Grow.principal acc i hacc.2.2.2.2
      (by rw [hacc.2.2.2.1, hsy, hg'])
      (by rw [hacc.2.1, hg']; exact hidx i hi₁ hi₂)) fun x => ?_
    exact Stable.pure _ fun _ ⟨h, hx⟩ => ⟨h, hacc.trans hx⟩
  refine (Grow.assume (P := ArenaValid context) fun h₂ => ?_).weaken
    (fun _ h => ⟨h.1, h.2⟩) fun _ _ h => h
  have hle₂ : st.basis.size ≤ st₂.basis.size := by rw [h₂.2.2.1]; exact hle
  refine Stable.bind (Q := fun _ s => ArenaValid context s)
    (Stable.forIn_range hle₂ (fun _ _ s => ArenaValid context s)
      (fun _ s => ArenaValid context s) (fun i _ _ acc => ?_) fun _ _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  exact Stable.bind (Grow.install (fun T S => TableValid T context.variables ∧
    Support.SupportValid S) acc i) fun _ => Stable.pure _ fun _ h => h

private theorem native_eq {L : Limits} (hL : flags L = f) :
    Signature.State.native context L =
      (f.nativeRows && 0 < context.variables &&
        context.variables ≤ Native.Signature.maxArity) := by
  rw [← hL]; rfl

private theorem screen_stable (st : Signature.State) (e : Signature.Pending)
    (hs : Sets context st) (hm : e.index.size % 4 = 0)
    (he : e.exps.size = e.index.size / 4 * 4 * context.variables)
    (ha : Native.Signature.screenAdmits context.variables st.syzygies (e.index.size / 4) = true)
    (hix : ∀ k < e.index.size / 4, Native.read e.index 4 (4 * k) < st.syzygies.size) :
    Stable f (ArenaValid context) (fun L => st.screen context L e)
      (fun _ s => ArenaValid context s) := by
  obtain ⟨r, hr⟩ := Refines.Signature.screenCore_some hm he
    (fun j hj => hs j hj) ha hix
  unfold Signature.State.screen
  refine Stable.congr (y := ?y) ?h fun L hL => ?e
  case e => simp only [native_eq hL]; exact rfl
  case h =>
  have hres : (if (f.nativeRows && 0 < context.variables &&
      context.variables ≤ Native.Signature.maxArity) = true then
      Native.Signature.screen context.variables st.syzygies e.index e.exps
    else Native.Signature.screenCore context.variables st.syzygies e.index e.exps) = some r := by
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [Refines.Signature.screen_eq, Native.Signature.screenPortable]
      split
      · rename_i hc; simp at hc; omega
      · exact hr
    · exact hr
  simp only [hres]
  exact Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => h

/-- The syzygy criterion over well-formed sets is stable. -/
private theorem isSyzygy_stable (st : Signature.State) (index : Nat) (q : ByteArray)
    (hs : Sets context st) (hq : q.size = 8 * context.variables) :
    Stable f (ArenaValid context) (fun L => st.isSyzygy context L index q)
      (fun _ s => ArenaValid context s) := by
  unfold Signature.State.isSyzygy
  rcases hi : st.syzygies[index]? with _ | set
  · exact Stable.pure _ fun _ h => h
  have hlt : index < st.syzygies.size := by
    by_contra h; rw [Array.getElem?_eq_none (by omega)] at hi; cases hi
  have hv : set.valid context.variables = true := by
    have := hs index hlt
    rw [getElem!_pos st.syzygies index hlt] at this
    rw [Array.getElem?_eq_getElem hlt, Option.some_inj] at hi
    rwa [← hi]
  simp only [hv, hq, Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  refine Stable.congr (y := ?y) ?h fun L hL => ?e
  case e => simp only [native_eq hL]; exact rfl
  case h =>
  have hres : (if (f.nativeRows && 0 < context.variables &&
      context.variables ≤ Native.Signature.maxArity) = true then
      Native.Signature.isSyzygy context.variables set q
    else some (set.find context.variables q 0)) = some (set.find context.variables q 0) := by
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      unfold Native.Signature.isSyzygy Native.Signature.isSyzygyPortable
      split
      · rename_i hc; simp [hv, hq] at hc; omega
      · rfl
    · rfl
  simp only [hres]
  exact Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => h

/-- Interning a packed copy is stable. -/
private theorem internAt_stable (exps : ByteArray) (k : Nat) :
    Stable f (ArenaValid context) (fun L => Signature.internAt L context.variables exps k)
      (fun _ s => ArenaValid context s) := by
  unfold Signature.internAt
  refine Stable.congr (Stable.of_values fun v =>
    (Grow.assume (P := fun s => ArenaValid context s ∧ values s = v)
      (C := Support.SupportValid v.support) fun hS =>
      (Stable.intern f context.variables _ v).weaken (fun s ⟨h, hv⟩ => ⟨hv, h.1, by simp⟩)
        fun _ s h => ⟨h.valid, h.support ▸ hS⟩).weaken
      (fun s ⟨h, hv⟩ => ⟨⟨h, hv⟩, by rw [← hv]; exact h.2⟩) fun _ _ h => h)
    fun L _ => internPacked_eq L exps context.variables k

private theorem sortSigs_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.sortSigs { T with work := w } = Native.Vectors.sortSigs T := by
  funext o sigs
  unfold Native.Vectors.sortSigs Native.Vectors.sortSigsPortable Signature.compareSig
  rw [compare_work]

private theorem mem_sortSigs {T : MonomialTable} {o : TermOrder} {sigs : Array Signature.Sig}
    {x : Signature.Sig} (h : x ∈ Native.Vectors.sortSigs T o sigs) : x ∈ sigs := by
  unfold Native.Vectors.sortSigs Native.Vectors.sortSigsPortable at h
  simpa using h

private theorem push_bound {N : Nat} {a : Array Signature.Sig} {y : Signature.Sig}
    (h : ∀ x ∈ a, x.index < N) (hy : y.index < N) : ∀ x ∈ a.push y, x.index < N := by
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact hy

private theorem extract_bound {N : Nat} {a : Array Signature.Sig} {i j k : Nat}
    (h : ∀ x ∈ a, x.index < N) (hk : k < (a.extract i j).size) :
    (a.extract i j)[k]!.index < N := by
  rw [getElem!_pos (a.extract i j) k hk]
  obtain ⟨m, hm, hx⟩ := Array.mem_extract_iff_getElem.mp (Array.getElem_mem hk)
  rw [← hx]
  exact h _ (Array.getElem_mem _)

/-- A branch whose taken arm runs `x` first and whose other arm continues with a
default value: both arms share the continuation `g`. -/
private theorem share {α β : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {c : Prop} [Decidable c] {x : Limits → Hex.Groebner.Computation β}
    {g : Limits → β → Hex.Groebner.Computation α} {y : Limits → Hex.Groebner.Computation α}
    (b : β) (hx : c → Stable f P x fun _ => P) (hg : ∀ b, Stable f P (fun L => g L b) Q)
    (hy : ∀ L, y L = g L b) :
    Stable f P (fun L => if c then x L >>= g L else y L) Q :=
  Stable.ite (fun h => Stable.bind (hx h) hg) fun _ =>
    Stable.congr (hg b) fun L _ => hy L

private theorem cap_stable {α : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {c : Limits → Prop} [∀ L, Decidable (c L)] {a b : Limits → Hex.Groebner.Computation α}
    (q : Need) (h : Stable f P b Q)
    (hc : ∀ L, flags L = f → q.batchSize ≤ L.batchSize → q.basis ≤ L.basis → ¬ c L) :
    Stable f P (fun L => if c L then a L else b L) Q :=
  Stable.structural q h fun L hL h₁ h₂ => by simp only [hc L hL h₁ h₂, ite_false]

/-- A syzygy test of the interned Schreyer monomial `sch`, read from the current
arena, followed by a stable continuation. -/
private theorem syzygy_bind {β : Type} {Q : β → Workspace → Prop} (st : Signature.State)
    (index sch : Nat) (hs : Sets context st)
    {K : Bool → Limits → Hex.Groebner.Computation β}
    (hK : ∀ b, Stable f (ArenaValid context) (K b) Q) :
    Stable f (ArenaValid context) (fun L =>
      (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun d =>
        Signature.query d.table #[sch] >>= fun q =>
          st.isSyzygy context L index q >>= fun b => K b L) Q := by
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ hs₁ => ?_
  · rw [table_of_values hv]; dsimp only; unfold Signature.query; rw [query_work]
  refine Stable.bind ((Grow.query (fun T S => TableValid T context.variables ∧
    Support.SupportValid S) _ _ hs₁.1.arity).weaken (fun _ h => h.1) fun _ _ h => h) fun q => ?_
  refine Grow.assume fun hq => ?_
  exact Stable.bind (isSyzygy_stable st index q hs hq) hK

/-- Unfold one stable step of a labelled-round body: a branch, a match, a syzygy
test, a statistics bump, an interning, or a result. -/
syntax "stab" : tactic
macro_rules
  | `(tactic| stab) => `(tactic| repeat' (first
      | refine Stable.ite (fun _ => ?_) fun _ => ?_
      | refine syzygy_bind _ _ _ (by assumption) fun _ => ?_
      | refine Stable.bind (Q := fun _ s => ArenaValid _ s)
          (bump_stable (R := fun T S => TableValid T _ ∧ Support.SupportValid S) _) fun _ => ?_
      | refine Stable.bind (Q := fun _ s => ArenaValid _ s) (internAt_stable _ _) fun _ => ?_
      | dsimp only
      | split
      | refine Stable.pure _ fun _ _ => ?_))

private theorem select_stable (st : Signature.State) (hs : Sets context st)
    (hpend : ∀ d e, st.pending.minEntry? = some (d, e) →
      e.index.size % 4 = 0 ∧ e.exps.size = e.index.size / 4 * 4 * context.variables ∧
      (∀ k < e.index.size / 4, Native.read e.index 4 (4 * k) < st.syzygies.size) ∧
      ∀ x ∈ e.sigs, x.index < st.syzygies.size) :
    Stable f (ArenaValid context) (fun L => Signature.F4.select context L st)
      (fun r s => ArenaValid context s ∧ r.2.1 = { st with pending := r.2.1.pending } ∧
        ∀ x ∈ r.1, x.index < st.syzygies.size) := by
  unfold Signature.F4.select
  rcases hmin : st.pending.minEntry? with _ | ⟨degree, batch⟩
  · exact Stable.pure _ fun _ h => ⟨h, rfl, by simp⟩
  obtain ⟨hm, he, hix, hsig⟩ := hpend _ _ hmin
  dsimp only
  refine Stable.bind (Q := fun _ s => ArenaValid context s) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine share () (fun _ => Stable.spend _ fun _ h => h) (fun _ => ?_) fun _ => rfl
  refine share {} (fun hsc => (screen_stable st batch hs hm he
    (by simp only [Bool.and_eq_true] at hsc; exact hsc.2) hix)) (fun found => ?_) fun _ => rfl
  refine Stable.bind (Q := fun (r : Array Signature.Sig × Nat × Nat) s =>
        ArenaValid context s ∧ ∀ x ∈ r.1, x.index < st.syzygies.size)
      ((Stable.forIn_range (Nat.zero_le _) (fun _ (acc : Array Signature.Sig × Nat × Nat) s =>
        ArenaValid context s ∧ ∀ x ∈ acc.1, x.index < st.syzygies.size)
        (fun (acc : Array Signature.Sig × Nat × Nat) s => ArenaValid context s ∧
        ∀ x ∈ acc.1, x.index < st.syzygies.size) (fun k _ hk acc => ?_) fun _ _ h => h).weaken
        (fun _ h => ⟨h, fun x hx => absurd hx (by simp [Array.emptyWithCapacity])⟩)
        fun _ _ h => h) fun r₁ => ?_
  · refine Grow.assume fun hacc => ?_
    stab
    all_goals first
      | exact ⟨‹_›, hacc⟩
      | exact ⟨‹_›, push_bound hacc (by
          rw [MatrixBytes.packed_read]; simpa [Width.bytes, Nat.mul_comm] using hix _ hk)⟩
  refine Grow.assume fun hacc => ?_
  refine Stable.bind (Q := fun (r : Array Signature.Sig × Nat × Option (Signature.Sig × Bool))
        s => ArenaValid context s ∧ ∀ x ∈ r.1, x.index < st.syzygies.size)
      ((Stable.forIn_array (fun _ (acc : Array Signature.Sig × Nat × Option (Signature.Sig × Bool))
        s => ArenaValid context s ∧ ∀ x ∈ acc.1, x.index < st.syzygies.size)
        (fun (acc : Array Signature.Sig × Nat × Option (Signature.Sig × Bool)) s =>
          ArenaValid context s ∧ ∀ x ∈ acc.1, x.index < st.syzygies.size)
        (fun pre a suf hxs acc => ?_) fun _ _ h => h).weaken (fun _ h => ⟨h, hacc⟩)
        fun _ _ h => h) fun r₂ => ?_
  · have hsm : a ∈ batch.sigs := by rw [← Array.mem_toList_iff, hxs]; simp
    refine Grow.assume fun hacc₂ => ?_
    stab
    all_goals first
      | exact ⟨‹_›, hacc₂⟩
      | exact ⟨‹_›, push_bound hacc₂ (hsig _ hsm)⟩
  refine Grow.assume fun hr₂ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]; simp only [sortSigs_work]
  refine cap_stable
    { batchSize := (Native.Vectors.sortSigs s₀.table context.order r₂.1).size }
    ?_ fun L _ hb _ => by simp only at hb; omega
  · refine Stable.bind (Q := fun _ s => ArenaValid context s)
      ((bump_stable (R := fun T S => TableValid T _ ∧ Support.SupportValid S) _).weaken
        (fun _ h => h.1) fun _ _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun (r : Array Signature.Sig × Bool) s =>
        ArenaValid context s ∧ ∀ x ∈ r.1, x.index < st.syzygies.size)
      ((Stable.forIn_range (Nat.zero_le _) (fun _ (acc : Array Signature.Sig × Bool) s =>
        ArenaValid context s ∧ ∀ x ∈ acc.1, x.index < st.syzygies.size)
        (fun (acc : Array Signature.Sig × Bool) s => ArenaValid context s ∧
        ∀ x ∈ acc.1, x.index < st.syzygies.size) (fun k _ hk acc => ?_) fun _ _ h => h).weaken
        (fun _ h => ⟨h, fun x hx => absurd hx (by simp)⟩) fun _ _ h => h) fun r₄ => ?_
    · refine Grow.assume fun hacc₄ => ?_
      stab
      all_goals first
        | exact ⟨‹_›, hacc₄⟩
        | exact ⟨‹_›, push_bound hacc₄ (extract_bound (fun x hx => hr₂ x (mem_sortSigs hx)) hk)⟩
    refine Grow.assume fun hr₄ => ?_
    exact Stable.pure _ fun _ h => ⟨h, rfl, hr₄⟩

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
