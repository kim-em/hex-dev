/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Driver
public import HexGroebnerTheory.Refines.Driver.Input
public import HexGroebnerTheory.Refines.Settle.Progress.Phase
import all HexGroebner.F4
import all HexGroebner.Signature.F4
import all HexGroebnerTheory.Refines.Driver
import all HexGroebnerTheory.Refines.Driver.Trace
import all HexGroebnerTheory.Refines.Final

@[expose] public section

/-! Executable soundness of `computeWith` on every route, from the labelled
contract (`PLAN-refines-signature.md` §2.5, E3 and E4).

`resumeBasis` has three branches: the labelled step `Signature.F4.step` while
the plain checkpoint is at `.input` and the labelled phase at `.input` or
`.rounds`; `F4.restart` from a nonempty echelon form at a handover; and
`F4.step`. `Loop` is its invariant, indexed by both phases. While the plain
phase is `.input`, the arena and scratch are valid, the labelled invariant
holds at `.rounds` and the echelon form satisfies `Handover` at `.handover`.
Once the plain phase has moved, it is the plain driver invariant `Inv`, which
the labelled phase enters at `.interreduce` (`Round.Ready`) and `.complete`
(`Round.Unit`). Each branch preserves `Loop` (`label_loop`, `restart_loop`,
`step_loop`), so a complete state satisfies `Inv` at `.complete`, and its
decoding is a candidate (`candidate_spec_of`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner Solve
open scoped Solve

variable {context : Context} {F : List (Poly context)}
  {I : Workspace → Signature.Checkpoint → Prop}

variable (context F I) in
/-- The invariant of the `resumeBasis` loop over the workspace, the plain
checkpoint and the labelled checkpoint. -/
def Loop (s : Workspace) (cp : F4.Checkpoint) (sig : Signature.Checkpoint) : Prop :=
  match cp.phase with
  | .input => TableValid s.table context.variables ∧ Support.SupportValid s.support ∧
      (sig.phase = .rounds → I s sig) ∧ (sig.phase = .handover → Handover context F s sig.echelon)
  | _ => Inv context F (s, cp)

theorem Loop.inv {s : Workspace} {cp : F4.Checkpoint} {sig : Signature.Checkpoint}
    (h : Loop context F I s cp sig) : Inv context F (s, cp) := by
  unfold Loop at h
  cases hp : cp.phase <;> rw [hp] at h
  · exact Inv.of_at hp ⟨h.1, h.2.1⟩
  all_goals exact h

/-- The plain invariant at any phase other than `.input` is the loop invariant. -/
theorem Loop.of_inv {s : Workspace} {cp : F4.Checkpoint} (sig : Signature.Checkpoint)
    (hp : cp.phase ≠ .input) (h : Inv context F (s, cp)) : Loop context F I s cp sig := by
  unfold Loop
  cases hq : cp.phase
  · exact absurd hq hp
  all_goals exact h

/-- **The plain branch.** A successful `F4.step` from the loop invariant
leaves `.input`, so it reaches the plain invariant whatever the labelled
checkpoint. -/
theorem step_loop {limits : Limits} {generators : Array RawPolynomial}
    (hraw : ∀ r ∈ generators, RawValid context r) {s s' : Workspace} {cp cp' : F4.Checkpoint}
    {sig : Signature.Checkpoint} (sig' : Signature.Checkpoint)
    (h : Loop context (generators.toList.map (denoteRaw context)) I s cp sig)
    (hs : (F4.step context limits generators cp).run s = (.ok cp', s')) :
    Loop context (generators.toList.map (denoteRaw context)) I s' cp' sig' := by
  have hstep : Step context limits generators (s, cp) (s', cp') := hs
  refine Loop.of_inv sig' ?_ (step_inv hraw h.inv hstep)
  rcases Settle.Progress.step_rank hstep with ⟨_, h2⟩ | ⟨h1, h2⟩ | h2
  · dsimp only at h2; rw [h2]; exact fun h => nomatch h
  · dsimp only at h2 h1; rw [h2, h1]; exact fun h => nomatch h
  · intro he
    dsimp only at h2
    rw [he] at h2
    have : Settle.Progress.rank F4.Phase.input = 0 := rfl
    omega

/-- **The restart branch.** `F4.restart` from a nonempty echelon form at a
handover reaches the plain invariant. -/
theorem restart_loop {limits : Limits} {s s' : Workspace} {cp cp' : F4.Checkpoint}
    {sig : Signature.Checkpoint} (sig' : Signature.Checkpoint) (hp : cp.phase = .input)
    (hq : sig.phase = .handover) (hne : sig.echelon ≠ #[])
    (h : Loop context F I s cp sig)
    (hs : (F4.restart context limits sig.echelon).run s = (.ok cp', s')) :
    Loop context F I s' cp' sig' := by
  unfold Loop at h
  rw [hp] at h
  have hH := h.2.2.2 hq
  rcases (Round.restart_spec hH.table hH.support hH.basis (hH.ideal hne) hs).2 with
    ⟨hp', hI⟩ | ⟨hp', hU⟩
  · exact Loop.of_inv sig' (by rw [hp']; exact fun h => nomatch h) (Inv.of_at hp' hI)
  · exact Loop.of_inv sig' (by rw [hp']; exact fun h => nomatch h)
      (Inv.of_at hp' ⟨_, hU.interreduced⟩)

/-- The plain checkpoint `resumeBasis` takes from a labelled checkpoint. -/
def handoff (checkpoint : F4.Checkpoint) (signature : Signature.Checkpoint) : F4.Checkpoint :=
  match signature.phase with
  | .interreduce => { basis := signature.state.basis, phase := .interreduce, cache := signature.cache }
  | .complete => { basis := signature.state.basis, phase := .complete }
  | _ => checkpoint

/-- An exit of a labelled step gives the loop invariant at the plain
checkpoint `resumeBasis` takes from it. -/
theorem exit_loop {s : Workspace} {cp : F4.Checkpoint} {sig : Signature.Checkpoint}
    (sig' : Signature.Checkpoint) (hp : cp.phase = .input)
    (hv : ∀ s cp, I s cp → TableValid s.table context.variables ∧ Support.SupportValid s.support)
    (hsig : (handoff cp sig).phase = .input → sig' = sig)
    (h : Exit context F I s sig) : Loop context F I s (handoff cp sig) sig' := by
  unfold Exit at h
  cases hq : sig.phase <;> rw [hq] at h
  · exact h.elim
  · have hc : handoff cp sig = cp := by simp only [handoff, hq]
    rw [hc] at hsig ⊢
    rw [hsig hp]
    unfold Loop; rw [hp]
    refine ⟨(hv _ _ h).1, (hv _ _ h).2, fun _ => h, fun h' => ?_⟩
    rw [hq] at h'; cases h'
  · have hc : handoff cp sig =
        { basis := sig.state.basis, phase := .interreduce, cache := sig.cache } := by
      simp only [handoff, hq]
    rw [hc]
    exact Loop.of_inv sig' (fun h => nomatch h) (Inv.of_at rfl h)
  · have hc : handoff cp sig = { basis := sig.state.basis, phase := .complete } := by
      simp only [handoff, hq]
    rw [hc]
    exact Loop.of_inv sig' (fun h => nomatch h) (Inv.of_at rfl ⟨_, h.interreduced⟩)
  · have hc : handoff cp sig = cp := by simp only [handoff, hq]
    rw [hc] at hsig ⊢
    rw [hsig hp]
    unfold Loop; rw [hp]
    have h : Handover context F s sig.echelon := h
    refine ⟨h.table, h.support, fun h' => ?_, fun _ => h⟩
    rw [hq] at h'; cases h'

/-- **The labelled branch.** A successful labelled step from the loop
invariant reaches an exit, and the loop invariant holds at the checkpoints
`resumeBasis` continues with. -/
theorem label_loop {generators : Array RawPolynomial} {I : Workspace → Signature.Checkpoint → Prop}
    (hI : Contract context generators I) (hraw : ∀ r ∈ generators, RawValid context r)
    (hsup : Signature.supports context = true)
    {limits : Limits} {s s' : Workspace} {cp : F4.Checkpoint} {sig sig' : Signature.Checkpoint}
    (hp : cp.phase = .input) (hq : sig.phase = .input ∨ sig.phase = .rounds)
    (h : Loop context (generators.toList.map (denoteRaw context)) I s cp sig)
    (hs : (Signature.F4.step context limits generators sig).run s = (.ok sig', s')) :
    Loop context (generators.toList.map (denoteRaw context)) I s' (handoff cp sig')
      (if (handoff cp sig').phase == .input then sig' else { phase := sig'.phase }) := by
  unfold Loop at h
  rw [hp] at h
  have hx : Exit context (generators.toList.map (denoteRaw context)) I s' sig' := by
    rcases hq with hq | hq
    · rcases input_exit (I := I) hraw hq h.1 h.2.1 hs with hr | hr
      · have := hI.input limits s s' sig sig' hsup hq h.1 h.2.1 hs hr
        unfold Exit; rw [hr]; exact this
      · exact hr
    · exact hI.round limits s s' sig sig' hsup hq (h.2.2.1 hq) hs
  refine exit_loop _ hp hI.valid (fun he => ?_) hx
  rw [he]; rfl

private theorem F4.Phase.eq_of_beq {a b : F4.Phase} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem Signature.Phase.eq_of_beq {a b : Signature.Phase} (h : (a == b) = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Whether `resumeBasis` may run a labelled step for a route and a labelled
checkpoint: a route other than `.f4`, with the labelled phase at `.input` or
`.rounds`. -/
def Labels (route : Route) (sig : Signature.Checkpoint) : Prop :=
  (route != .f4 && (sig.phase == .input || sig.phase == .rounds)) = true

variable (context F) in
/-- What `resumeBasis` returns: a complete state satisfying the plain driver
invariant, or a result that is not a candidate. -/
def Complete (initial : ResumeState) : Except ComputeResult ResumeState → Prop
  | .ok st => st.checkpoint.phase = .complete ∧ Inv context F (st.workspace, st.checkpoint) ∧
      st.context = initial.context
  | .error r => ∀ c st, r ≠ .candidate c st

/-- **The loop.** From the loop invariant, `resumeBasis` returns a complete
state satisfying the plain driver invariant, or a result that is not a
candidate. -/
theorem resume_route {generators : Array RawPolynomial}
    (hI : Contract context generators I) (hraw : ∀ r ∈ generators, RawValid context r)
    (limits : Limits) (initial : ResumeState) (hc : initial.context = context)
    (hg : initial.generators = generators)
    (h0 : Loop context (generators.toList.map (denoteRaw context)) I initial.workspace
      initial.checkpoint initial.signature)
    (hs0 : Labels initial.route initial.signature → Signature.supports context = true) :
    Complete context (generators.toList.map (denoteRaw context)) initial
      (resumeBasis limits initial) := by
  generalize hx : resumeBasis limits initial = x
  delta resumeBasis at hx
  dsimp only [Id.run] at hx
  by_cases hroute : (limits.route != initial.route) = true
  · rw [ite_eq_left hroute] at hx; rw [← hx]; intro _ _ h; cases h
  rw [ite_eq_right hroute] at hx
  repeat refine of_ite (fun _ _ => fail_ne) hx fun hx => ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hx
  generalize hf : (forIn (m := Id) (List.range' _ _ _) _ _ :
    Id (Option (Except ComputeResult ResumeState) × ResumeState)) = r at hx
  have key := loop'
    (fun b : Option (Except ComputeResult ResumeState) × ResumeState => b.1 = none ∧
      b.2.context = context ∧ b.2.generators = generators ∧
      Loop context (generators.toList.map (denoteRaw context)) I b.2.workspace b.2.checkpoint
        b.2.signature ∧ (Labels b.2.route b.2.signature → Signature.supports context = true))
    (fun b => ∀ v, b.1 = some v →
      Complete context (generators.toList.map (denoteRaw context)) initial v)
    hf ⟨rfl, hc, hg, h0, hs0⟩ ?_ ?_
  · rcases r with ⟨_ | v, state⟩
    · subst hx; exact fun _ _ => fail_ne
    · subst hx
      rcases key with ⟨⟨⟩, _⟩ | key
      exact key v rfl
  · intro x b b' hI hx
    obtain ⟨hn, hctx, hgen, hL, hS⟩ := hI
    split at hx
    · cases hx
    · split at hx
      · rename_i hs
        have hsup := hS (by simp only [Labels, Bool.and_eq_true] at hs ⊢; exact ⟨hs.1.1, hs.2⟩)
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
        obtain ⟨⟨-, hp⟩, hq⟩ := hs
        split at hx
        split at hx
        · cases hx
          rename_i heq
          refine ⟨rfl, hctx, hgen, ?_, fun _ => hsup⟩
          rw [hctx, hgen] at heq
          exact label_loop hI hraw hsup (F4.Phase.eq_of_beq hp)
            (hq.imp Signature.Phase.eq_of_beq Signature.Phase.eq_of_beq) hL heq
        · cases hx
      · split at hx
        · rename_i hs
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
          obtain ⟨⟨hp, hq⟩, he⟩ := hs
          split at hx
          split at hx
          · cases hx
            rename_i heq
            refine ⟨rfl, hctx, hgen, ?_, fun h => ?_⟩
            rotate_left
            · simp only [Labels, Bool.and_eq_true] at h
              exact absurd h.2 (by decide)
            rw [hctx] at heq
            exact restart_loop _ (F4.Phase.eq_of_beq hp) (Signature.Phase.eq_of_beq hq)
              (fun h => by rw [h] at he; cases he) hL heq
          · cases hx
        · split at hx
          split at hx
          · cases hx
            rename_i heq
            refine ⟨rfl, hctx, hgen, ?_, hS⟩
            rw [hctx, hgen] at heq
            exact step_loop hraw _ hL heq
          · cases hx
  · intro x b b' hI hx
    obtain ⟨hn, hctx, hgen, hL, -⟩ := hI
    split at hx
    · rename_i hph
      cases hx
      intro v hv
      cases hv
      exact ⟨F4.Phase.eq_of_beq hph, hL.inv, hctx.trans hc.symm⟩
    · split at hx
      · split at hx
        split at hx
        · cases hx
        · cases hx
          intro v hv
          cases hv
          exact fun _ _ => fail_ne
      · split at hx
        · split at hx
          split at hx
          · cases hx
          · cases hx
            intro v hv
            cases hv
            exact fun _ _ => fail_ne
        · split at hx
          split at hx
          · cases hx
          · cases hx
            intro v hv
            cases hv
            exact fun _ _ => fail_ne

/-- The initial state of `computeWith` satisfies the loop invariant: a valid
empty arena, the plain phase at `.input`, and the labelled phase at `.input`,
or at `.handover` with an empty echelon form. -/
theorem initial_loop {limits : Limits} {generators : Array RawPolynomial} {randomState : UInt64}
    {state : ResumeState} (h : initialState context limits generators randomState = some state) :
    state.context = context ∧ state.generators = generators ∧
      Loop context (generators.toList.map (denoteRaw context)) I state.workspace state.checkpoint
        state.signature ∧
      (Labels state.route state.signature → Signature.supports context = true) := by
  unfold initialState at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hns
    cases h
    refine ⟨rfl, rfl, ?_, fun hl => ?_⟩
    rotate_left
    · cases hsup : Signature.supports context
      · rw [hsup] at hns hl
        unfold Labels at hl
        cases hr : limits.route <;> rw [hr] at hns hl <;> split at hl <;> rename_i hite <;>
          dsimp only at hl <;> revert hl hns hite <;> decide
      · rfl
    unfold Loop
    obtain ⟨hT, hS⟩ := Round.initial_valid (context := context)
      { route := limits.route, signature.handover :=
        if (limits.route == .auto && !Signature.supports context) = true then some .context else none }
    refine ⟨hT, hS, fun hq => ?_, fun _ => ?_⟩
    · revert hq; split <;> exact fun h => nomatch h
    · dsimp only
      split
      · exact ⟨hT, hS, ⟨by simp, by simp, by simp, by simp⟩, fun h => absurd rfl h⟩
      · exact ⟨hT, hS, ⟨by simp, by simp, by simp, by simp⟩, fun h => absurd rfl h⟩

/-- **Executable soundness on every route.** Given the labelled contract for
the generators, every successful executable candidate, on any route, denotes a
reduced Gröbner basis of the input ideal, in strictly decreasing
leading-monomial order. -/
theorem candidate_spec_of {generators : Array RawPolynomial}
    (hI : Contract context generators I) (limits : Limits) (randomState : UInt64)
    (valid : ∀ r ∈ generators, RawValid context r)
    {c : Candidate} {statistics : Statistics}
    (h : computeWith context limits generators randomState = .candidate c statistics) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    let G := {g | g ∈ c.polynomials.toList.map (denoteRaw context)}
    IsGroebnerBasis m G (Ideal.span {f | f ∈ generators.toList.map (denoteRaw context)}) ∧
      IsReduced m G ∧
      ∀ i j : Fin c.polynomials.size, i < j →
        m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
          m.toSyn (m.degree (denoteRaw context c.polynomials[i])) := by
  rw [computeWith_eq] at h
  split at h
  · rename_i state hs
    obtain ⟨hc, hg, h0, hs0⟩ := initial_loop (I := I) hs
    have hd := resume_route hI valid limits state hc hg h0 hs0
    delta resumeWith at h
    split at h
    · rename_i st hst
      rw [hst] at hd
      obtain ⟨hp, hInv, hctx⟩ := hd
      delta decodeComplete at h
      split at h
      · rename_i cand w heq
        cases h
        have hdec := decode_ok heq
        rw [hctx, hc] at hdec
        obtain ⟨_, hF⟩ := Inv.to_at hp hInv
        have hden : c.polynomials.toList.map (denoteRaw context) =
            denotes context st.workspace.table st.checkpoint.basis := by
          rw [(Final.decodeBasis_spec hdec).1, List.map_map]; rfl
        exact Final.candidate_of_basis hden hF.groebner hF.reduced hF.sorted
      · exact absurd h fail_ne
    · rename_i r hr
      rw [hr] at hd
      exact absurd h (hd c statistics)
  · cases h

end HexGroebnerTheory.Refines.Driver

/--
info: 'HexGroebnerTheory.Refines.Driver.candidate_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Driver.candidate_spec_of
