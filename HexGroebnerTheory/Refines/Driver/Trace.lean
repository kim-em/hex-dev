/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.F4
public import HexGroebnerTheory.Refines.Scale
public import Mathlib.Logic.Relation
import all HexGroebner.F4
import all HexGroebner.Runtime

@[expose] public section

/-! The trace of a successful `computeWith` on the plain F4 route.

`resumeWith` advances its checkpoint with `F4.step` until the phase is
`.complete` and then decodes the basis. A candidate is therefore produced by a
chain of successful steps from the initial workspace and empty checkpoint
(`trace`), and its polynomials are what `decodeBasis` returns on the final
basis in the final workspace. The signature branches of the loop are dead on
`.f4`, and the rebinding of `limits.scheduling` by `resumeWith` is the identity
because `computeWith` starts from `limits.scheduling`. Any predicate preserved
by successful steps holds at the end of the trace (`Step.invariant`). -/

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner Computation

/-- One successful `F4.step` from a workspace and checkpoint. -/
def Step (context : Context) (limits : Limits) (generators : Array RawPolynomial)
    (a b : Workspace × F4.Checkpoint) : Prop :=
  (F4.step context limits generators a.2).run a.1 = (.ok b.2, b.1)

/-- The workspace `computeWith` starts from on the plain F4 route. -/
def start (context : Context) : Workspace :=
  { table := { arity := context.variables }, statistics := { route := .f4 } }

/-- A predicate preserved by every successful step holds along a chain of steps. -/
theorem Step.invariant {context : Context} {limits : Limits} {generators : Array RawPolynomial}
    (P : Workspace × F4.Checkpoint → Prop)
    (step : ∀ a b, P a → Step context limits generators a b → P b) {a b : Workspace × F4.Checkpoint}
    (ha : P a) (h : Relation.ReflTransGen (Step context limits generators) a b) : P b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact step _ _ ih hs

private theorem fail_ne {state : ResumeState} {e : ComputeError} {c : Candidate} {st : Statistics} :
    fail state e ≠ .candidate c st := by
  cases e <;> simp [fail]

private theorem of_ite {p : Prop} [Decidable p] {state : ResumeState} {e : ComputeError}
    {x : Id ComputeResult} {c : Candidate} {st : Statistics}
    (h : (if p then pure (fail state e) else x) = ComputeResult.candidate c st) :
    x = .candidate c st := by
  split at h
  · exact absurd h fail_ne
  · exact h

/-- Invariant rule for a `for` loop in `Id` with early exit. -/
private theorem loop {α β : Type} (xs : List α) (f : α → β → Id (ForInStep β)) (I P : β → Prop)
    (yield : ∀ x b b', I b → f x b = .yield b' → I b')
    (done : ∀ x b b', I b → f x b = .done b' → P b') :
    ∀ b, I b → I (forIn xs b f).run ∨ P (forIn xs b f).run := by
  induction xs with
  | nil => intro b hb; exact .inl hb
  | cons x xs ih =>
    intro b hb
    rw [List.forIn_cons]
    rcases hx : f x b with b' | b'
    · exact .inr (done x b b' hb hx)
    · exact ih b' (yield x b b' hb hx)

private theorem loop' {α β : Type} {xs : List α} {f : α → β → Id (ForInStep β)} {b r : β} (I P : β → Prop)
    (hf : forIn xs b f = r) (hb : I b)
    (yield : ∀ x b b', I b → f x b = .yield b' → I b')
    (done : ∀ x b b', I b → f x b = .done b' → P b') : I r ∨ P r :=
  hf ▸ loop xs f I P yield done b hb

private theorem decode_ok {state : ResumeState} {limits : Limits} {s s' : Workspace} {c : Candidate}
    (h : (decode state limits).run s = (.ok c, s')) :
    (F4.decodeBasis state.context limits state.checkpoint.basis).run s = (.ok c.polynomials, s') := by
  have H : Holds ((decode state limits).run s)
      (fun c' w => (F4.decodeBasis state.context limits state.checkpoint.basis).run s =
        (.ok c'.polynomials, w)) (fun _ _ => True) := by
    unfold decode
    rw [holds_bind]
    rcases hd : (F4.decodeBasis state.context limits state.checkpoint.basis).run s with ⟨_ | p, w⟩
    · trivial
    · rfl
  exact H.ok h

private theorem resume (limits : Limits) (initial : ResumeState) (hl : limits.route = .f4) (hr : initial.route = .f4)
    {c : Candidate} {st : Statistics}
    (h : resumeWith limits initial = .candidate c st) :
    ∃ s cp, Relation.ReflTransGen (Step initial.context { limits with scheduling := initial.scheduling }
        initial.generators) (initial.workspace, initial.checkpoint) (s, cp) ∧
      cp.phase = .complete ∧ ∃ s', (F4.decodeBasis initial.context
        { limits with scheduling := initial.scheduling } cp.basis).run s = (.ok c.polynomials, s') := by
  delta resumeWith at h
  have hc : ¬ ((limits.route != initial.route) = true) := by rw [hl, hr]; decide
  rw [Id.run, ite_eq_right hc] at h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  replace h := of_ite h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize hf : (forIn (m := Id) (List.range' _ _ _) _ _ : Id (Option ComputeResult × ResumeState)) = r at h
  have key := loop'
    (fun b : Option ComputeResult × ResumeState => b.1 = none ∧ b.2.context = initial.context ∧
      b.2.generators = initial.generators ∧ b.2.route = .f4 ∧
      Relation.ReflTransGen (Step initial.context { limits with scheduling := initial.scheduling }
        initial.generators) (initial.workspace, initial.checkpoint) (b.2.workspace, b.2.checkpoint))
    (fun b => ∀ c st, b.1 = some (.candidate c st) → ∃ s cp, Relation.ReflTransGen (Step initial.context { limits with scheduling := initial.scheduling }
        initial.generators) (initial.workspace, initial.checkpoint) (s, cp) ∧
      cp.phase = .complete ∧ ∃ s', (F4.decodeBasis initial.context
        { limits with scheduling := initial.scheduling } cp.basis).run s = (.ok c.polynomials, s'))
    hf ⟨rfl, rfl, rfl, hr, .refl⟩ ?_ ?_
  · rcases r with ⟨_ | r, state⟩
    · exact absurd h fail_ne
    · rcases key with ⟨⟨⟩, _⟩ | key
      exact key c st (congrArg some h)
  · intro x b b' hI hx
    obtain ⟨hn, hctx, hgen, hroute, htrace⟩ := hI
    dsimp only at hx
    split at hx
    · split at hx
      split at hx <;> cases hx
    · split at hx
      · rename_i hs
        exact absurd hs (by rw [hroute]; cases b.2.checkpoint.phase <;> decide)
      · split at hx
        split at hx
        · cases hx
          rename_i heq
          exact ⟨rfl, hctx, hgen, hroute, htrace.tail (by rw [← hctx, ← hgen]; exact heq)⟩
        · cases hx
  · intro x b b' hI hx
    obtain ⟨hn, hctx, hgen, hroute, htrace⟩ := hI
    dsimp only at hx
    split at hx
    · rename_i hph
      split at hx
      split at hx
      · cases hx
        rename_i heq
        intro c st hc
        cases hc
        refine ⟨_, _, htrace, ?_, ?_⟩
        · revert hph; cases b.2.checkpoint.phase <;> intro h <;> first | rfl | exact absurd h (by decide)
        · exact ⟨_, by rw [← hctx]; exact decode_ok heq⟩
      · cases hx
        intro c st hc
        exact absurd (Option.some.inj hc) fail_ne
    · split at hx
      · rename_i hs
        exact absurd hs (by rw [hroute]; cases b.2.checkpoint.phase <;> decide)
      · split at hx
        split at hx
        · cases hx
        · cases hx
          intro c st hc
          exact absurd (Option.some.inj hc) fail_ne

/-- **Trace of a candidate.** On the plain F4 route, a candidate of `computeWith`
is reached by a chain of successful `F4.step` runs from the initial workspace
and empty checkpoint to a `.complete` checkpoint, whose basis `decodeBasis`
decodes to the candidate polynomials. Private because `decodeBasis` is;
reached with `import all`. -/
private theorem trace {context : Context} {limits : Limits} {generators : Array RawPolynomial}
    {randomState : UInt64} (route : limits.route = .f4) {c : Candidate} {statistics : Statistics}
    (h : computeWith context limits generators randomState = .candidate c statistics) :
    ∃ s cp, Relation.ReflTransGen (Step context limits generators) (start context, {}) (s, cp) ∧
      cp.phase = .complete ∧
      ∃ s', (F4.decodeBasis context limits cp.basis).run s = (.ok c.polynomials, s') := by
  delta computeWith at h
  rw [ite_eq_right (by rw [route]; cases Signature.supports context <;> decide)] at h
  obtain ⟨s, cp, ht, hp, hd⟩ := resume limits _ route route h
  have e : { limits with scheduling := limits.scheduling } = limits := rfl
  dsimp only at ht hd
  rw [e] at ht hd
  have e' : ({ table := { arity := context.variables }, statistics := { route := limits.route } } :
      Workspace) = start context := by rw [route]; rfl
  rw [e'] at ht
  exact ⟨s, cp, ht, hp, hd⟩

/--
info: '_private.HexGroebnerTheory.Refines.Driver.Trace.0.HexGroebnerTheory.Refines.Driver.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace

/--
info: 'HexGroebnerTheory.Refines.Driver.Step.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Step.invariant

end HexGroebnerTheory.Refines.Driver
