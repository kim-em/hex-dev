/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Close.Run
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Settle.Index
import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebner.Polynomial

@[expose] public section

/-! Stability of the closure loop of symbolic preprocessing.

`Close.Inv v₀ i st` is the closure-loop invariant before iteration `i`, over
the arena of a workspace with input `Close.Input` and values `v₀`: the
closure-loop invariant `Preprocess.Closing`, the queue inside the closure
`Fuel.hull`, and the cursor `i`. Since the queue is duplicate-free and inside
the closure, the cursor never passes the closure size `Close.hullSize v₀`.

* `body_stable`: one iteration is stable, keeping the invariant or stopping
  at the end of the queue.
* `loopFrom_stable`, `loop_stable`: the loop `for _ in [:limits.monomials]`
  is stable. Its requirement is that of the iterations together with
  `limits.monomials ≥ hullSize v₀`: past the end of the queue an iteration
  stops at once, so with that much fuel the range bound is never reached and
  the loop ends, after at most `hullSize v₀ + 1` iterations, at the end of the
  queue. The iterations themselves also require `limits.monomials` to cover
  the arena count, which can exceed the closure size; under the whole
  requirement the outcome does not depend on the limits. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Preprocess Fuel

namespace Close

/-- Requirements and outcomes may be chosen from a workspace satisfying the
precondition with the projected input. -/
theorem of_witness {α : Type} {f : Flags} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {x : Limits → Hex.Groebner.Computation α}
    (h : ∀ s₀, P s₀ → Stable f (fun s => P s ∧ values s = values s₀) x Q) : Stable f P x Q := by
  refine Stable.of_values fun v => ?_
  by_cases hv : ∃ s₀, P s₀ ∧ values s₀ = v
  · obtain ⟨s₀, hs₀, rfl⟩ := hv
    exact h s₀ hs₀
  · exact (Stable.of_false (f := f) (x := x) (Q := Q)).weaken (fun s hs => hv ⟨s, hs⟩) fun _ _ h => h

/-- Degrees ignore the cumulative work copy. -/
theorem degree_work (T : MonomialTable) (W : Nat) :
    MonomialTable.degree { T with work := W } = MonomialTable.degree T := by
  funext id; unfold MonomialTable.degree; rfl

/-- Denotations ignore the cumulative work copy. -/
theorem denotePoly_work (context : Context) (T : MonomialTable) (W : Nat) (p : Hex.Groebner.Polynomial) :
    denotePoly context { T with work := W } p = denotePoly context T p := by
  unfold denotePoly
  congr 1

/-- The closure ignores the cumulative work copy. -/
theorem hull_work (context : Context) (T : MonomialTable) (W : Nat) (basis : Array BasisElement)
    (initial : Array SymbolicReducer) (targets : Array BasisElement) :
    hull context { T with work := W } basis initial targets = hull context T basis initial targets := by
  simp only [hull, Fuel.seed, generators, Solve.denotes, denotePoly_work]

/-- The closure is a function of the values. -/
theorem hull_values {context : Context} {s : Workspace} {v₀ : Values} (hv : values s = v₀)
    (basis : Array BasisElement) (initial : Array SymbolicReducer) (targets : Array BasisElement) :
    hull context s.table basis initial targets = hull context v₀.table basis initial targets := by
  subst hv; exact (hull_work context s.table 0 basis initial targets).symm

variable {f : Flags} {context : Context} {index : ReducerIndex}
  {basis targets : Array BasisElement} {cache : ReducerCache} {initial : Array SymbolicReducer}
  {choices : Std.HashMap Nat Nat}

/-- The closure size bound of a projected input. -/
def hullSize (context : Context) (basis : Array BasisElement) (initial : Array SymbolicReducer)
    (targets : Array BasisElement) (v₀ : Values) : Nat :=
  (hull context v₀.table basis initial targets).card

variable (context index basis targets cache initial) in
/-- The closure-loop invariant before iteration `i`, over the arena of a
workspace with input `Input` and values `v₀`. -/
def Inv (v₀ : Values) (i : Nat) (st : State) (w : Workspace) : Prop :=
  ∃ s, Input context index basis targets cache initial s ∧ values s = v₀ ∧
    Closing context s.table basis targets initial w st.1 st.2.1 st.2.2 ∧
    Hulled (hull context s.table basis initial targets) w ∧ st.2.1 = i

namespace Inv
variable {v₀ : Values} {i : Nat} {st : State} {w : Workspace}

/-- The queue stays within the closure size. -/
theorem queue_le (h : Inv context index basis targets cache initial v₀ i st w) :
    w.support.queue.size ≤ hullSize context basis initial targets v₀ := by
  obtain ⟨s, -, hv, hI, hH, -⟩ := h
  have := hH.card hI.table.coherent hI.support hI.lt
  rwa [hull_values hv] at this

/-- The cursor stays within the closure size. -/
theorem cursor_le (h : Inv context index basis targets cache initial v₀ i st w) :
    i ≤ hullSize context basis initial targets v₀ := by
  have := h.queue_le
  obtain ⟨s, -, -, hI, -, rfl⟩ := h
  exact hI.bound.trans this

end Inv

/-- The arena reads of the closure loop ignore the cumulative work copy. -/
private theorem table_eq {s s' : Workspace} (hv : values s = values s') :
    ({ s.table with work := 0 } : MonomialTable) = { s'.table with work := 0 } :=
  congrArg Values.table hv

private theorem support_eq {s s' : Workspace} (hv : values s = values s') : s.support = s'.support :=
  congrArg Values.support hv

/-- Stability of one iteration with the facts its primitives need. -/
private theorem core {v₀ : Values} {closed : Std.HashSet Nat} (i : Nat) (st : State) :
    Stable f (Inv context index basis targets cache initial v₀ i st)
      (fun L => body context L index basis choices (!initial.isEmpty) closed i st) (fun _ _ => True) := by
  unfold body
  refine Stable.get_bind (fun L s s' _ _ _ hv => by simp only [support_eq hv]) fun d _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun hcur => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => by simp only [support_eq hv]) fun d' _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (choose_stable context index basis choices _ _ _) fun o => ?_
  rcases o with _ | b
  · exact Stable.pure _ fun _ _ => trivial
  dsimp only
  -- the facts after the lookup: the arena of a workspace with the invariant
  have after : ∀ s₁, (∃ s, ((Inv context index basis targets cache initial v₀ i st s ∧
      values s = values d) ∧ values s = values d') ∧
      s₁ = { s with statistics.work := s₁.statistics.work } ∧
      ∀ {T : MonomialTable} {n : Nat}, Index.Indexes index T n basis → context.variables = n →
        Coherent T n → Coherent s.table n → Extends T s.table → Index.Leads T basis →
        d'.support.queue[st.2.1]! < s.table.count →
        Index.Charges s s₁ ∧ s₁.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
          Index.Answer s.table n basis d'.support.queue[st.2.1]! (some b)) →
      TableValid s₁.table context.variables ∧ Cache.Valid s₁.table context.variables st.1 ∧
        (∃ T₀, Coherent T₀ context.variables ∧ Extends T₀ s₁.table ∧
          ∀ g ∈ basis, Canonical context T₀ g.polynomial) ∧ b < basis.size := by
    rintro s₁ ⟨s, ⟨⟨⟨s₀, hin, -, hI, -, rfl⟩, hd⟩, hd'⟩, he, hans⟩
    have ht : s₁.table = s.table := by rw [he]
    rw [ht]
    obtain ⟨T₀, hT₀, hx₀, hidx, hB⟩ := hin.base
    have hL : Index.Leads T₀ basis := fun b hb =>
      (hB _ (by rw [getElem!_pos basis b hb.1]; exact Array.getElem_mem _)).ids 0
        (Nat.pos_of_ne_zero hb.2)
    have hq : d'.support.queue = s.support.queue := (support_eq hd').symm ▸ rfl
    have hcur' : st.2.1 < s.support.queue.size := by
      rw [support_eq hd]; omega
    have hx := hx₀.trans hI.extend
    obtain ⟨-, -, hb, -⟩ := hans hidx rfl hT₀ hI.table.coherent hx hL
      (by rw [hq]; exact hI.lt _ (Solve.mem_columns hcur'))
    exact ⟨hI.table, hI.cached, ⟨T₀, hT₀, hx, hB⟩, hb.1⟩
  refine Stable.bind (Q := fun u s₂ => TableValid s₂.table context.variables ∧
      Cache.Valid s₂.table context.variables st.1 ∧
      Canonical context s₂.table basis[b]!.polynomial ∧ u < s₂.table.count)
    (of_witness fun s₁ hs₁ => ?_) fun u => ?_
  · obtain ⟨hT, hC, ⟨T₀, hT₀, hx, hB⟩, hb⟩ := after s₁ hs₁
    refine (Stable.combine f context.variables .quotient d'.support.queue[st.2.1]!
      (basis[b]!.polynomial.monomial 0) (values s₁)).weaken
      (fun s ⟨hs, hv⟩ => ⟨hv, (after s hs).1⟩) fun u s₂ hp => ?_
    have hx₂ : Extends s₁.table s₂.table := ⟨hp.extends.arity, hp.extends.count, hp.extends.exponent⟩
    have hA := hT.arity
    have hg : basis[b]! ∈ basis := by rw [getElem!_pos basis b hb]; exact Array.getElem_mem _
    exact ⟨hp.valid, hC.extend hA hx₂, (hB _ hg).extend hT₀.arity (hx.trans hx₂), hp.lt⟩
  refine Stable.bind (of_witness fun s₂ _ =>
    (Stable.cachedMultiply f context (st.1.remember d'.support.queue[st.2.1]! (b + 1) index.newest)
      basis[b]!.polynomial u (values s₂)).weaken
      (fun s ⟨h, hv⟩ => ⟨hv, h.1, h.2.1.remember _ _ _, h.2.2.1, h.2.2.2⟩) fun _ _ _ => trivial) fun r => ?_
  obtain ⟨p, c'⟩ := r
  dsimp only
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun _ _ => ?_
  · have hd := congrArg (fun T : MonomialTable => T.degree u) (table_eq hv)
    simp only [degree_work] at hd
    simp only [hd]
  refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
  exact Stable.bind (queueSupport_stable (P := fun _ => True) _) fun _ => Stable.pure _ fun _ _ => trivial

/-- **One iteration is stable.** It keeps the invariant and advances the
cursor, or stops with the cursor at the end of the queue. -/
theorem body_stable {v₀ : Values} {closed : Std.HashSet Nat}
    (hc : ∀ m, closed.contains m ↔ m ∈ initial.toList.map lead) (i : Nat) (st : State) :
    Stable f (Inv context index basis targets cache initial v₀ i st)
      (fun L => body context L index basis choices (!initial.isEmpty) closed i st)
      (fun r w => match r with
        | .yield b => Inv context index basis targets cache initial v₀ (i + 1) b w
        | .done b => w.support.queue.size ≤ b.2.1) := by
  refine ((core i st).and_run (R := fun w r w' => ∀ s₀,
      Input context index basis targets cache initial s₀ →
      Closing context s₀.table basis targets initial w st.1 st.2.1 st.2.2 →
      Hulled (hull context s₀.table basis initial targets) w →
      match r with
      | .yield b => Closing context s₀.table basis targets initial w' b.1 b.2.1 b.2.2 ∧
          Hulled (hull context s₀.table basis initial targets) w' ∧ b.2.1 = st.2.1 + 1
      | .done b => b = st ∧ w' = w ∧ w.support.queue.size ≤ st.2.1)
    fun L w r w' _ _ hrun s₀ hin hI hH => (body_ok hin hc i st hI hH).ok hrun).weaken
    (fun _ h => h) ?_
  rintro r w' ⟨-, w, ⟨s₀, hin, hv, hI, hH, hi⟩, hR⟩
  have hR := hR s₀ hin hI hH
  cases r with
  | yield b => exact ⟨s₀, hin, hv, hR.1, hR.2.1, by rw [hR.2.2, hi]⟩
  | done b =>
    obtain ⟨rfl, rfl, hle⟩ := hR
    exact hle

/-- **The closure loop is stable** from iteration `i` on. Its requirement adds
`limits.monomials ≥ hullSize v₀` to those of the iterations: an iteration past
the end of the queue stops at once, so the range bound is never reached. It
ends with the cursor at the end of the queue. -/
theorem loopFrom_stable {v₀ : Values} {closed : Std.HashSet Nat}
    (hc : ∀ m, closed.contains m ↔ m ∈ initial.toList.map lead) (i : Nat) (st : State) :
    Stable f (Inv context index basis targets cache initial v₀ i st)
      (fun L => forIn (List.range' i (L.monomials - i)) st
        (body context L index basis choices (!initial.isEmpty) closed))
      (fun st w => w.support.queue.size ≤ st.2.1) := by
  suffices ∀ n i st, hullSize context basis initial targets v₀ + 1 - i = n →
      Stable f (Inv context index basis targets cache initial v₀ i st)
        (fun L => forIn (List.range' i (L.monomials - i)) st
          (body context L index basis choices (!initial.isEmpty) closed))
        (fun st w => w.support.queue.size ≤ st.2.1) from this _ i st rfl
  intro n
  induction n with
  | zero =>
    intro i st hn
    exact Stable.of_false.weaken (fun w h => by have := h.cursor_le; omega) fun _ _ h => h
  | succ n ih =>
    intro i st hn
    refine Stable.guard (fun _ => { monomials := hullSize context basis initial targets v₀ })
      (y := fun L => forIn (i :: List.range' (i + 1) (L.monomials - (i + 1))) st
        (body context L index basis choices (!initial.isEmpty) closed)) ?_ ?_
    · simp only [List.forIn_cons]
      refine Stable.bind (body_stable hc i st) fun r => ?_
      cases r with
      | done b => exact Stable.pure b fun _ h => h
      | yield b => exact ih (i + 1) b (by omega)
    · intro w L hw _ hfit
      have hm : hullSize context basis initial targets v₀ ≤ L.monomials := hfit.monomials
      by_cases hlt : i < L.monomials
      · rw [show L.monomials - i = (L.monomials - (i + 1)) + 1 by omega, List.range'_succ]
      · have hq := hw.queue_le
        have hcur := hw.cursor_le
        obtain ⟨s₀, -, -, hI, -, hi⟩ := hw
        have hb := hI.bound
        rw [show L.monomials - i = 0 by omega, List.range'_zero, List.forIn_nil, List.forIn_cons, run_bind]
        have hge : st.2.1 ≥ w.support.queue.size := by omega
        have hrun : (body context L index basis choices (!initial.isEmpty) closed i st).run w =
            (.ok (.done st), w) := by
          unfold body
          show (if st.2.1 ≥ w.support.queue.size then _ else _ : Hex.Groebner.Computation _).run w = _
          simp only [hge, ↓reduceIte]
          rfl
        rw [hrun]

/-- **The closure loop over `[:limits.monomials]` is stable**, ending with the
cursor at the end of the queue (`loopFrom_stable`). -/
theorem loop_stable {v₀ : Values} {closed : Std.HashSet Nat}
    (hc : ∀ m, closed.contains m ↔ m ∈ initial.toList.map lead) (st : State) :
    Stable f (Inv context index basis targets cache initial v₀ 0 st)
      (fun L => forIn [:L.monomials] st (body context L index basis choices (!initial.isEmpty) closed))
      (fun st w => w.support.queue.size ≤ st.2.1) :=
  Stable.congr (loopFrom_stable (choices := choices) hc 0 st) fun L _ => by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp

end Close

end HexGroebnerTheory.Refines.Settle
