/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Settle.Progress
public import HexGroebnerTheory.Refines.Driver
public import HexGroebnerTheory.Refines.Driver.Route
import all HexGroebner.Runtime
import all HexGroebner.F4
import all HexGroebner.Signature.F4
import all HexGroebner.Monomial
import all HexGroebnerTheory.Refines.Settle.Assembly.Decode
import Mathlib.Data.Fintype.Order

@[expose] public section

/-! Termination of the `resumeBasis` loop from stable steps.

`StepStable context generators f` is the plain hypothesis bundle: for the
flag class `f`, each phase of `F4.step` (`input`, `round`, `interreduce`) is
`Stable` from every workspace and checkpoint satisfying the driver invariant
`Driver.Inv`, with `Driver.Inv` as its success postcondition, and the restart
`F4.restart` is `Stable` from a handover to a nonempty echelon form
(`Driver.Handover`). `LabelledStable context generators I f` is the labelled
bundle: the labelled input step and a labelled round (`label`, the labelled
step with the batch cap of the allowances) are `Stable` from a valid arena and
from the labelled invariant `I`, reach a labelled exit (`Driver.Exit`), and a
round that stays at `.rounds` commits one more of at most
`Signature.F4.roundCap` rounds (`Advances`). `eventually_settled_of`: for a set
of routes without `.signature`, if the plain bundle holds for every flag class
with such a route and the labelled bundle for those other than `.f4` on a
supported context, then every allowance dominating some `L₀` makes
`computeCore` on these routes return a candidate or a hard representation cap.

The proof follows the trajectory of projected states (`Point`): values, the
plain checkpoint, and the labelled checkpoint without its batch cap, which the
loop reads from the allowances while labelled steps remain (`forget`). The
loop runs the labelled step (`labels`), the restart (`restarts`) or
`F4.step`, and preserves `Driver.Loop` (`Driver.exit_loop`,
`Driver.restart_loop`, `Driver.step_loop`). The measure (`key`) is the stage
(labelled input, labelled round, restart, plain F4), then the labelled rounds
left, then the plain measure: a plain step raises the phase rank
(`Progress.step_rank`) or stays in `.pairs` and makes `Round.Next` progress
(`Progress.step_next`), and both read the workspace only through its values.
By well-founded induction each projected state has an iteration count `N` and
a requirement `C`, independent of the allowances, such that every fitting run
of the loop from it with at least `N` iterations left returns a settled
result. Each step adds one round to `C`, so `N ≤ C.rounds + 1` and
`limits.rounds + 8` iterations suffice. The loop's `.complete` exit returns
the state, whose basis `resumeWith` then decodes (`decodeBasis_stable`); the
candidate it builds copies `limits.batchSize`, so only its error exits are
tracked. The entry checks of `resumeBasis` hold for the initial workspace,
and the maximum over the finitely many flag classes gives `L₀`.

`Dominates` and `Settled` restate the predicates of `Refines.Statement`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- `L₀` is dominated by `L` on every `Nat` field of `Limits`, including
`batchSize` and `threads` (as in `Refines.Statement`). -/
structure Dominates (L₀ L : Limits) : Prop where
  work : L₀.work ≤ L.work
  packedBytes : L₀.packedBytes ≤ L.packedBytes
  monomials : L₀.monomials ≤ L.monomials
  pairs : L₀.pairs ≤ L.pairs
  rounds : L₀.rounds ≤ L.rounds
  matrixEntries : L₀.matrixEntries ≤ L.matrixEntries
  matrixRows : L₀.matrixRows ≤ L.matrixRows
  basis : L₀.basis ≤ L.basis
  arity : L₀.variables ≤ L.variables
  batchSize : L₀.batchSize ≤ L.batchSize
  threads : L₀.threads ≤ L.threads

/-- A candidate, or a hard representation cap (as in `Refines.Statement`). -/
def Settled : ComputeResult → Prop
  | .candidate .. => True
  | .representation error _ => Cap (.representation error)
  | _ => False

/-- The driver invariant at checkpoint `cp`, for the denoted generators. -/
def Inv (context : Context) (generators : Array RawPolynomial) (cp : F4.Checkpoint)
    (s : Workspace) : Prop :=
  Driver.Inv context (generators.toList.map (denoteRaw context)) (s, cp)

/-- **The hypothesis bundle.** For the flag class `f`, each phase of `F4.step`
is stable from the driver invariant and re-establishes it on success. -/
structure StepStable (context : Context) (generators : Array RawPolynomial) (f : Flags) : Prop where
  /-- Input normalization and autoreduction (`F4.inputBasis`). -/
  input : ∀ cp : F4.Checkpoint, cp.phase = .input →
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s')
  /-- One F4 round (`F4.round`). -/
  round : ∀ cp : F4.Checkpoint, cp.phase = .pairs →
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s')
  /-- Final interreduction (`F4.interreduce`). -/
  interreduce : ∀ cp : F4.Checkpoint, cp.phase = .interreduce →
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s')
  /-- The restart of plain F4 from a handover (`F4.restart`). -/
  restart : ∀ echelon : Array BasisElement, echelon ≠ #[] →
    Stable f (Driver.Handover context (generators.toList.map (denoteRaw context)) · echelon)
      (fun L => F4.restart context L echelon) (fun _ _ => True)

variable {context : Context} {generators : Array RawPolynomial} {f : Flags}
  {I : Workspace → Signature.Checkpoint → Prop}

theorem StepStable.step (h : StepStable context generators f) (cp : F4.Checkpoint)
    (hc : cp.phase ≠ .complete) :
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s') := by
  cases hp : cp.phase
  · exact h.input cp hp
  · exact h.round cp hp
  · exact h.interreduce cp hp
  · exact absurd hp hc

/-- The termination measure of plain F4: the remaining phase rank, then the
round measure of `Progress.state`. -/
private def plainKey (context : Context) (x : Values × F4.Checkpoint) :
    ℕ × Round (Fin context.variables) :=
  (3 - Progress.rank x.2.phase, ⟨Progress.leads context x.1.table x.2.basis, x.2.queue.heap.size⟩)

/-- The leading monomials do not read the arena's `work` field. -/
private theorem leads_values (s : Workspace) (B : Array BasisElement) :
    Progress.leads context (values s).table B = Progress.leads context s.table B := rfl

private theorem rank_le (p : F4.Phase) : Progress.rank p ≤ 3 := by
  cases p <;> simp [Progress.rank]

/-- **A plain step lowers the plain measure.** A successful `F4.step` from a
non-`.complete` checkpoint satisfying the invariant leaves `.input`, and raises
the phase rank (`Progress.step_rank`) or stays in `.pairs` and makes
`Round.Next` progress (`Progress.step_next`); both read the workspace only
through its values. -/
private theorem plain_lt {L : Limits} {s s' : Workspace} {cp cp' : F4.Checkpoint}
    (hI : Inv context generators cp s) (hc : cp.phase ≠ .complete)
    (hstep : Driver.Step context L generators (s, cp) (s', cp')) :
    cp'.phase ≠ .input ∧
      Prod.Lex (· < ·) Round.Next (plainKey context (values s', cp')) (plainKey context (values s, cp)) := by
  rcases Progress.step_rank hstep with ⟨hp, hp'⟩ | ⟨hp, -⟩ | hr
  · refine ⟨by dsimp only at hp'; rw [hp']; exact (fun h => nomatch h), ?_⟩
    have hn := (Progress.step_next (Driver.Inv.to_at hp hI) hp hstep hp').2
    show Prod.Lex _ _ (3 - Progress.rank cp'.phase, _) (3 - Progress.rank cp.phase, _)
    dsimp only at hp hp'
    rw [hp, hp']
    have e : ∀ x : Workspace × F4.Checkpoint, Progress.state context x =
        ⟨Progress.leads context (values x.1).table x.2.basis, x.2.queue.heap.size⟩ := fun x => by
      rw [leads_values]; rfl
    rw [e, e] at hn
    exact Prod.Lex.right _ hn
  · exact absurd hp hc
  · dsimp only at hr
    refine ⟨fun h => ?_, Prod.Lex.left _ _ ?_⟩
    · rw [h] at hr; exact absurd hr (by simp [Progress.rank])
    · have := rank_le cp'.phase
      dsimp only
      omega

/-- The state of the driver loop of `resumeBasis`: an early exit (a completed
state or a result) and the resumable state. -/
private abbrev LoopState := Option (Except ComputeResult ResumeState) × ResumeState

/-- An exit of the driver loop settles: a completed state once `resumeWith`
decodes it, or a result directly. -/
private def Exit (L : Limits) : Except ComputeResult ResumeState → Prop
  | .ok st => Settled (decodeComplete L st)
  | .error r => Settled r

private theorem decode_error {st : ResumeState} {L : Limits} {s w : Workspace} {e : ComputeError}
    (h : (decode st L).run s = (.error e, w)) :
    ∃ w', (F4.decodeBasis st.context L st.checkpoint.basis).run s = (.error e, w') := by
  unfold decode at h
  rw [run_bind] at h
  rcases hd : (F4.decodeBasis st.context L st.checkpoint.basis).run s with ⟨_ | p, w'⟩ <;>
    rw [hd] at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-! The labelled phase and the restart. -/

/-- A labelled checkpoint without its batch cap. `resumeBasis` runs the
labelled step with the batch cap of the allowances, so the projected trajectory
forgets the cap. -/
def forget (sig : Signature.Checkpoint) : Signature.Checkpoint := { sig with batchSize := 0 }

/-- The labelled step of `resumeBasis` from the projected checkpoint `sig`
under allowances `L`: the batch cap is `L.batchSize`, and the result forgets it. -/
def label (context : Context) (generators : Array RawPolynomial) (sig : Signature.Checkpoint)
    (L : Limits) : Hex.Groebner.Computation Signature.Checkpoint :=
  forget <$> Signature.F4.step context L generators { sig with batchSize := L.batchSize }

/-- A labelled round that stays at `.rounds` commits one more round, and at
most `Signature.F4.roundCap` of them. -/
def Advances (sig sig' : Signature.Checkpoint) : Prop :=
  sig'.phase = .rounds → sig.ordinal < sig'.ordinal ∧ sig'.ordinal ≤ Signature.F4.roundCap

/-- **The labelled hypothesis bundle.** For the flag class `f` and the
labelled invariant `I`, the labelled input step is stable from a valid arena
and support scratch, and a labelled round is stable from `I`; each reaches a
labelled exit (`Driver.Exit`), and a round that stays at `.rounds` advances. -/
structure LabelledStable (context : Context) (generators : Array RawPolynomial)
    (I : Workspace → Signature.Checkpoint → Prop) (f : Flags) : Prop where
  /-- The labelled input step (`Signature.F4.input`) under the handover policy. -/
  input : ∀ sig : Signature.Checkpoint, sig.phase = .input → sig.policy = true →
    Stable f (fun s => TableValid s.table context.variables ∧ Support.SupportValid s.support)
      (label context generators sig)
      (fun sig' s' => Driver.Exit context (generators.toList.map (denoteRaw context)) I s' sig')
  /-- One labelled round (`Signature.F4.round`). -/
  round : ∀ sig : Signature.Checkpoint, sig.phase = .rounds →
    Stable f (I · sig) (label context generators sig)
      (fun sig' s' => Driver.Exit context (generators.toList.map (denoteRaw context)) I s' sig' ∧
        Advances sig sig')

/-- Whether `resumeBasis` runs a labelled step. -/
def labels (route : Route) (cp : F4.Checkpoint) (sig : Signature.Checkpoint) : Bool :=
  route != .f4 && cp.phase == .input && (sig.phase == .input || sig.phase == .rounds)

/-- Whether `resumeBasis` restarts plain F4 from a handover. -/
def restarts (cp : F4.Checkpoint) (sig : Signature.Checkpoint) : Bool :=
  cp.phase == .input && sig.phase == .handover && !sig.echelon.isEmpty

/-- The labelled checkpoint `resumeBasis` keeps after a labelled step: all of
it while plain F4 has not started, its phase otherwise. -/
def release (cp : F4.Checkpoint) (sig : Signature.Checkpoint) : Signature.Checkpoint :=
  if (Driver.handoff cp sig).phase == .input then sig else { phase := sig.phase }

theorem handoff_forget (cp : F4.Checkpoint) (sig : Signature.Checkpoint) :
    Driver.handoff cp (forget sig) = Driver.handoff cp sig := rfl

theorem forget_forget (sig : Signature.Checkpoint) : forget (forget sig) = forget sig := rfl

theorem forget_release (cp : F4.Checkpoint) (sig : Signature.Checkpoint) :
    forget (release cp (forget sig)) = forget (release cp sig) := by
  unfold release
  rw [handoff_forget]
  split <;> rfl

private theorem label_run {sig : Signature.Checkpoint} {L : Limits} {s : Workspace} :
    (label context generators sig L).run s =
      match (Signature.F4.step context L generators { sig with batchSize := L.batchSize }).run s with
      | (.ok a, w) => (Except.ok (forget a), w)
      | (.error e, w) => (Except.error e, w) := by
  unfold label
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind]
  rcases (Signature.F4.step context L generators { sig with batchSize := L.batchSize }) s with
    ⟨_ | a, w⟩ <;> rfl

/-- The labelled step keeps the batch cap of its checkpoint. -/
theorem step_batchSize {L : Limits} {sig sig' : Signature.Checkpoint} {s s' : Workspace}
    (h : (Signature.F4.step context L generators sig).run s = (.ok sig', s')) :
    sig'.batchSize = sig.batchSize := by
  unfold Signature.F4.step at h
  rw [run_bind] at h
  rcases hsp : (spend L 1).run s with ⟨_ | _, s₁⟩ <;> rw [hsp] at h
  · cases h
  dsimp only at h
  cases hp : sig.phase <;> simp only [hp] at h
  · rw [run_bind] at h
    rcases hi : (Signature.F4.input context L generators sig.policy).run s₁ with ⟨_ | a, s₂⟩ <;>
      rw [hi] at h
    · cases h
    · cases h; rfl
  · rw [run_bind] at h
    rcases hi : (Signature.F4.round context L sig).run s₁ with ⟨_ | a, s₂⟩ <;> rw [hi] at h
    · cases h
    · cases h; rfl
  all_goals cases h; rfl

/-- A projected state of the loop: values, the plain checkpoint, and the
labelled checkpoint without its batch cap. -/
abbrev Point := Values × F4.Checkpoint × Signature.Checkpoint

/-- The stage of a projected state: the labelled input step, a labelled
round, the restart, then plain F4. -/
private def stage (route : Route) (cp : F4.Checkpoint) (sig : Signature.Checkpoint) : ℕ :=
  if labels route cp sig then (match sig.phase with | .input => 3 | _ => 2)
  else if restarts cp sig then 1 else 0

/-- The termination measure of a projected state: the stage, then the labelled
rounds left, then the plain measure. -/
private def key (context : Context) (route : Route) (x : Point) :
    ℕ × ℕ × ℕ × Round (Fin context.variables) :=
  (stage route x.2.1 x.2.2, Signature.F4.roundCap - x.2.2.ordinal, plainKey context (x.1, x.2.1))

/-- The projected trajectory: the measure decreases. -/
private def Next (context : Context) (route : Route) (y x : Point) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) Round.Next)) (key context route y)
    (key context route x)

private theorem next_wf (route : Route) : WellFounded (Next context route) :=
  InvImage.wf _ (WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt Round.next_wf)))

variable (context generators I) in
/-- The invariant of a projected state: the workspace has its values, the loop
invariant `Driver.Loop` holds, and a labelled step needs a supported context
and, from `.input`, the handover policy. -/
private def Good (route : Route) (s : Workspace) (x : Point) : Prop :=
  values s = x.1 ∧ Driver.Loop context (generators.toList.map (denoteRaw context)) I s x.2.1 x.2.2 ∧
    (Driver.Labels route x.2.2 → Signature.supports context = true ∧
      (x.2.2.phase = .input → x.2.2.policy = true))

variable (context generators) in
/-- A resumable state realizes the projected state `x` from workspace `s`
under allowances `L`: the identity, the workspace and plain checkpoint, the
labelled checkpoint up to its batch cap, which is `L.batchSize` while labelled
steps remain. -/
private structure Ident (r : Route) (L : Limits) (st : ResumeState) (s : Workspace) (x : Point) :
    Prop where
  context : st.context = context
  generators : st.generators = generators
  route : st.route = r
  workspace : st.workspace = s
  checkpoint : st.checkpoint = x.2.1
  signature : forget st.signature = x.2.2
  batchSize : labels r x.2.1 x.2.2 = true → st.signature.batchSize = L.batchSize

/-- The state after a successful labelled step to `sig` with workspace `w`. -/
private def labelled (st : ResumeState) (sig : Signature.Checkpoint) (w : Workspace) : ResumeState :=
  { st with workspace := w, signature := release st.checkpoint sig,
            checkpoint := Driver.handoff st.checkpoint sig }

/-- The state after a successful restart to `cp` with workspace `w`. -/
private def restarted (st : ResumeState) (cp : F4.Checkpoint) (w : Workspace) : ResumeState :=
  { st with workspace := w, checkpoint := cp, signature := { phase := .handover } }

/-- The loop body of `resumeBasis` under allowances `L`: an exit with the
state at `.complete`; otherwise the labelled step, the restart or one
`F4.step`, continuing on success and exiting on a hard cap. -/
private structure Body (L : Limits) (body : ℕ → LoopState → Id (ForInStep LoopState)) : Prop where
  decode : ∀ y (st : ResumeState), st.checkpoint.phase = .complete →
    (∀ e w, (decode { st with workspace := { table := { arity := st.context.variables } } } L).run
      st.workspace = (.error e, w) → Cap e) →
    ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res
  label : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = true → ∀ sig w,
    (Signature.F4.step st.context { L with batchSize := st.signature.batchSize } st.generators
      st.signature).run st.workspace = (.ok sig, w) →
    body y (none, st) = .yield (none, labelled st sig w)
  labelError : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = true → ∀ e w,
    (Signature.F4.step st.context { L with batchSize := st.signature.batchSize } st.generators
      st.signature).run st.workspace = (.error e, w) →
    Cap e → ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res
  restart : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = false →
    restarts st.checkpoint st.signature = true → ∀ cp w,
    (F4.restart st.context L st.signature.echelon).run st.workspace = (.ok cp, w) →
    body y (none, st) = .yield (none, restarted st cp w)
  restartError : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = false →
    restarts st.checkpoint st.signature = true → ∀ e w,
    (F4.restart st.context L st.signature.echelon).run st.workspace = (.error e, w) →
    Cap e → ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res
  ok : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = false →
    restarts st.checkpoint st.signature = false → ∀ cp w,
    (F4.step st.context L st.generators st.checkpoint).run st.workspace = (.ok cp, w) →
    body y (none, st) = .yield (none, { st with workspace := w, checkpoint := cp })
  error : ∀ y (st : ResumeState), st.checkpoint.phase ≠ .complete →
    labels st.route st.checkpoint st.signature = false →
    restarts st.checkpoint st.signature = false → ∀ e w,
    (F4.step st.context L st.generators st.checkpoint).run st.workspace = (.error e, w) →
    Cap e → ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res

variable (context generators I) in
/-- Every run of the loop from a realization of `x` with at least `N`
iterations, under allowances with flags `f` fitting `C`, ends with a settled
result. -/
private def Settles (route : Route) (f : Flags) (x : Point) (N : ℕ) (C : Need) : Prop :=
  ∀ s, Good context generators I route s x → ∀ L, flags L = f → Fits L s C →
    ∀ st : ResumeState, Ident context generators route L st s x → ∀ xs : List ℕ, N ≤ xs.length →
    ∀ body r, (ForIn.forIn xs (none, st) body : Id LoopState) = r → Body L body →
    ∃ res, r.1 = some res ∧ Exit L res

private theorem cons_of_le {xs : List ℕ} {N : ℕ} (h : N + 1 ≤ xs.length) :
    ∃ y xs', xs = y :: xs' ∧ N ≤ xs'.length := by
  cases xs with
  | nil => simp at h
  | cons y xs' => exact ⟨y, xs', rfl, by simpa using h⟩

/-- An exit in the first iteration settles. -/
private theorem settles_exit {route : Route} {f : Flags} {x : Point} {c : Need}
    (h : ∀ s, Good context generators I route s x → ∀ L, flags L = f → Fits L s c →
      ∀ st, Ident context generators route L st s x → ∀ body, Body L body → ∀ y,
      ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res) :
    Settles context generators I route f x (0 + 1) c := by
  intro s hs L hL hfit st hid xs hxs body r hr hB
  obtain ⟨y, xs', rfl, -⟩ := cons_of_le hxs
  obtain ⟨b, hb, res, hres, hset⟩ := h s hs L hL hfit st hid body hB y
  subst hr
  refine ⟨res, ?_, hset⟩
  rw [List.forIn_cons, hb]
  exact hres

/-- A step to `y` in the first iteration, then a settling run from `y`. -/
private theorem settles_step {route : Route} {f : Flags} {x y : Point} {c C : Need} {N : ℕ}
    (hy : Settles context generators I route f y N C)
    (h : ∀ s, Good context generators I route s x → ∀ L, flags L = f → Fits L s c →
      ∀ st, Ident context generators route L st s x → ∃ w st', Within s w c ∧
        Good context generators I route w y ∧ Ident context generators route L st' w y ∧
        ∀ body, Body L body → ∀ i, body i (none, st) = .yield (none, st')) :
    Settles context generators I route f x (N + 1) ((c + { rounds := 1 }) + C) := by
  intro s hs L hL hfit st hid xs hxs body r hr hB
  obtain ⟨i, xs', rfl, hxs'⟩ := cons_of_le hxs
  have hc₁ : c ≤ (c + { rounds := 1 }) + C :=
    Need.le_trans (Need.le_add_left c _) (Need.le_add_left _ C)
  obtain ⟨w, st', hw, hgood, hid', hb⟩ := h s hs L hL (hfit.mono hc₁) st hid
  have hfit' : Fits L w C := hfit.rest (hw.mono (Need.le_add_left c _))
  subst hr
  refine hy w hgood L hL hfit' st' hid' xs' hxs' body _ ?_ hB
  rw [List.forIn_cons, hb body hB i]
  rfl

private theorem sig_eq {a b : Signature.Phase} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem cp_eq {a b : F4.Phase} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem sig_beq {a b : Signature.Phase} : (a == b) = true ↔ a = b :=
  ⟨sig_eq, fun h => by subst h; cases a <;> rfl⟩

private theorem cp_beq {a b : F4.Phase} : (a == b) = true ↔ a = b :=
  ⟨cp_eq, fun h => by subst h; cases a <;> rfl⟩

private theorem route_bne {r : Route} : (r != .f4) = true ↔ r ≠ .f4 := by
  cases r <;> decide

private theorem labels_iff {route : Route} {cp : F4.Checkpoint} {sig : Signature.Checkpoint} :
    labels route cp sig = true ↔
      route ≠ .f4 ∧ cp.phase = .input ∧ (sig.phase = .input ∨ sig.phase = .rounds) := by
  simp only [labels, Bool.and_eq_true, Bool.or_eq_true, route_bne, cp_beq, sig_beq, and_assoc]

private theorem restarts_iff {cp : F4.Checkpoint} {sig : Signature.Checkpoint} :
    restarts cp sig = true ↔ cp.phase = .input ∧ sig.phase = .handover ∧ sig.echelon ≠ #[] := by
  simp [restarts, cp_beq, sig_beq, and_assoc]

private theorem stage_of_not_input {route : Route} {cp : F4.Checkpoint} {sig : Signature.Checkpoint}
    (h : cp.phase ≠ .input) : stage route cp sig = 0 := by
  have h1 : labels route cp sig = false := by
    cases h' : labels route cp sig
    · rfl
    · exact absurd (labels_iff.1 h').2.1 h
  have h2 : restarts cp sig = false := by
    cases h' : restarts cp sig
    · rfl
    · exact absurd (restarts_iff.1 h').1 h
  simp only [stage, h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- A labelled step to an exit `a` lowers the measure. -/
private theorem label_next {route : Route} {v v' : Values} {cp : F4.Checkpoint}
    {sig a : Signature.Checkpoint} (hl : labels route cp sig = true) (ha : a.phase ≠ .input)
    (hq : sig.phase = .rounds → Advances sig a) :
    Next context route (v', Driver.handoff cp a, forget (release cp a)) (v, cp, sig) := by
  obtain ⟨hr, hp, hq'⟩ := labels_iff.1 hl
  have hx : (sig.phase = .input ∧ stage route cp sig = 3) ∨
      (sig.phase = .rounds ∧ stage route cp sig = 2) := by
    rcases hq' with hq' | hq'
    · exact Or.inl ⟨hq', by simp only [stage, hl, ↓reduceIte, hq']⟩
    · exact Or.inr ⟨hq', by simp only [stage, hl, ↓reduceIte, hq']⟩
  have hkeep : (Driver.handoff cp a).phase = .input → release cp a = a := fun h => by
    unfold release; simp only [cp_beq.2 h, ↓reduceIte]
  unfold Next key
  dsimp only
  have low : stage route (Driver.handoff cp a) (forget (release cp a)) ≤ 1 →
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) Round.Next))
        (stage route (Driver.handoff cp a) (forget (release cp a)),
          Signature.F4.roundCap - (forget (release cp a)).ordinal,
          plainKey context (v', Driver.handoff cp a))
        (stage route cp sig, Signature.F4.roundCap - sig.ordinal, plainKey context (v, cp)) :=
    fun hy => Prod.Lex.left _ _ (by rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩ <;> rw [hx] <;> omega)
  cases hap : a.phase
  · exact absurd hap ha
  · -- `.rounds`: the plain checkpoint stays, the labelled one advances.
    have hc : Driver.handoff cp a = cp := by simp only [Driver.handoff, hap]
    have hrel : release cp a = a := hkeep (by rw [hc]; exact hp)
    rw [hc, hrel]
    have hy : stage route cp (forget a) = 2 := by
      have : labels route cp (forget a) = true := labels_iff.2 ⟨hr, hp, Or.inr hap⟩
      simp only [stage, this, ↓reduceIte]
      show (match a.phase with | .input => 3 | _ => 2) = 2
      rw [hap]
    rw [hy]
    rcases hx with ⟨hq', hx⟩ | ⟨hq', hx⟩ <;> rw [hx]
    · exact Prod.Lex.left _ _ (by omega)
    · obtain ⟨h1, h2⟩ := hq hq' hap
      refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      show Signature.F4.roundCap - a.ordinal < Signature.F4.roundCap - sig.ordinal
      omega
  · refine low (le_of_eq_of_le (stage_of_not_input ?_) (Nat.zero_le _))
    simp only [Driver.handoff, hap]; exact (fun h => nomatch h)
  · refine low (le_of_eq_of_le (stage_of_not_input ?_) (Nat.zero_le _))
    simp only [Driver.handoff, hap]; exact (fun h => nomatch h)
  · refine low ?_
    have hc : Driver.handoff cp a = cp := by simp only [Driver.handoff, hap]
    have : labels route (Driver.handoff cp a) (forget (release cp a)) = false := by
      cases h' : labels route (Driver.handoff cp a) (forget (release cp a))
      · rfl
      · obtain ⟨-, h1, h2⟩ := labels_iff.1 h'
        rw [hkeep h1] at h2
        change a.phase = .input ∨ a.phase = .rounds at h2
        rw [hap] at h2
        rcases h2 with h2 | h2 <;> cases h2
    simp only [stage, this, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

/-- **The driver loop settles.** Every projected state has an iteration count
`N` and a requirement `C`, chosen before the allowances, such that every run
of the loop from a realization of it with at least `N` iterations, under
allowances with flags `f` fitting `C`, ends with a settled result. -/
private theorem run (hraw : ∀ r ∈ generators, RawValid context r)
    (hv : ∀ s sig, I s sig → TableValid s.table context.variables ∧ Support.SupportValid s.support)
    {route : Route} {f : Flags} (hS : StepStable context generators f)
    (hL : route ≠ .f4 → Signature.supports context = true → LabelledStable context generators I f)
    (x : Point) : ∃ N C, N ≤ C.rounds + 1 ∧ Settles context generators I route f x N C := by
  induction x using (next_wf (context := context) route).induction with
  | h x ih =>
  obtain ⟨v, cp, sig⟩ := x
  by_cases hreal : ∃ s, Good context generators I route s (v, cp, sig)
  swap
  · exact ⟨1, {}, by simp, fun s hs => absurd ⟨s, hs⟩ hreal⟩
  obtain ⟨s₀, hs₀⟩ := hreal
  by_cases hc : cp.phase = .complete
  · obtain ⟨c, out, hd⟩ := decodeBasis_stable context cp.basis f (fun _ => True) v
    refine ⟨0 + 1, c, by omega, settles_exit fun s hs L hL hfit st hid body hB y => ?_⟩
    have hrun := hd s hs.1 trivial L hL hfit
    rcases hdr : (F4.decodeBasis context L cp.basis).run s with ⟨r', w⟩
    rw [hdr] at hrun
    refine hB.decode y st (by rw [hid.checkpoint]; exact hc) fun e w' he => ?_
    obtain ⟨w'', he⟩ := decode_error he
    dsimp only at he
    rw [hid.context, hid.checkpoint, hid.workspace, hdr] at he
    cases he
    rcases out with e' | ⟨a, v'⟩
    · obtain ⟨h1, h2⟩ := hrun; cases h1; exact h2
    · obtain ⟨h1, -⟩ := hrun; cases h1
  have hnc : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
      Ident context generators route L st s (v, cp, sig) → st.checkpoint.phase ≠ .complete :=
    fun hid => by rw [hid.checkpoint]; exact hc
  by_cases hl : labels route cp sig = true
  · -- The labelled step.
    obtain ⟨hr, hp, hq⟩ := labels_iff.1 hl
    have hsup := hs₀.2.2 (by
        unfold Driver.Labels; unfold labels at hl
        simp only [Bool.and_eq_true] at hl ⊢; exact ⟨hl.1.1, hl.2⟩)
    obtain ⟨hsup, hpol⟩ := hsup
    have hLS := hL hr hsup
    have hlab : Stable f (Good context generators I route · (v, cp, sig)) (label context generators sig)
        (fun a s' => Driver.Exit context (generators.toList.map (denoteRaw context)) I s' a ∧
          (sig.phase = .rounds → Advances sig a)) := by
      rcases hq with hq | hq
      · refine (hLS.input sig hq (hpol hq)).weaken (fun s h => ?_) fun a s' h => ⟨h, fun h' => ?_⟩
        · have h2 := h.2.1; unfold Driver.Loop at h2; rw [hp] at h2; exact ⟨h2.1, h2.2.1⟩
        · rw [hq] at h'; cases h'
      · refine (hLS.round sig hq).weaken (fun s h => ?_) fun a s' h => ⟨h.1, fun _ => h.2⟩
        have h2 := h.2.1; unfold Driver.Loop at h2; rw [hp] at h2; exact h2.2.2.1 hq
    -- The labelled step of a realization is `label` of the projection.
    have hreal : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
        Ident context generators route L st s (v, cp, sig) →
        { L with batchSize := st.signature.batchSize } = L ∧
          st.signature = { sig with batchSize := L.batchSize } := fun {st s L} hid => by
      have hb := hid.batchSize hl
      refine ⟨by rw [hb], ?_⟩
      have e : st.signature = { forget st.signature with batchSize := st.signature.batchSize } := by
        cases st.signature; rfl
      rw [e, hid.signature, hb]
    have hlb : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
        Ident context generators route L st s (v, cp, sig) →
        labels st.route st.checkpoint st.signature = true := fun {st _ _} hid => by
      rw [hid.route, hid.checkpoint]
      show labels route cp (forget st.signature) = true
      rw [hid.signature]; exact hl
    obtain ⟨c, out, hd⟩ := hlab v
    rcases out with e | ⟨a, v'⟩
    · refine ⟨0 + 1, c, by omega, settles_exit fun s hs L hL' hfit st hid body hB y => ?_⟩
      have h := hd s hs.1 hs L hL' hfit
      rw [label_run] at h
      obtain ⟨hlim, hsig⟩ := hreal hid
      rcases hsr : (Signature.F4.step context L generators { sig with batchSize := L.batchSize }).run s
        with ⟨_ | a, w⟩ <;> rw [hsr] at h
      · obtain ⟨h1, h2⟩ := h
        cases h1
        exact hB.labelError y st (hnc hid) (hlb hid) _ w
          (by rw [hid.context, hid.generators, hlim, hsig, hid.workspace]; exact hsr) h2
      · exact absurd h.1 (by simp)
    · -- The successor.
      have hnext : Next context route (v', Driver.handoff cp a, forget (release cp a)) (v, cp, sig) := by
        have h := hd s₀ hs₀.1 hs₀ (ample f s₀ c) (flags_ample ..) (fits_ample ..)
        obtain ⟨-, -, -, hx, hadv⟩ := h
        refine label_next hl (fun ha => ?_) hadv
        unfold Driver.Exit at hx; rw [ha] at hx; exact hx
      obtain ⟨N, C, hN, hy⟩ := ih _ hnext
      refine ⟨N + 1, (c + { rounds := 1 }) + C, by simp; omega, settles_step hy ?_⟩
      intro s hs L hL' hfit st hid
      have h := hd s hs.1 hs L hL' hfit
      rw [label_run] at h
      obtain ⟨hlim, hsig⟩ := hreal hid
      rcases hsr : (Signature.F4.step context L generators { sig with batchSize := L.batchSize }).run s
        with ⟨_ | sig₁, w⟩ <;> rw [hsr] at h
      · exact absurd h.1 (by simp)
      obtain ⟨h1, h2, h3, hx, -⟩ := h
      have ha : forget sig₁ = a := by cases h1; rfl
      subst ha
      have hrun : (Signature.F4.step st.context { L with batchSize := st.signature.batchSize }
          st.generators st.signature).run st.workspace = (.ok sig₁, w) := by
        rw [hid.context, hid.generators, hlim, hsig, hid.workspace]; exact hsr
      refine ⟨w, labelled st sig₁ w, h3, ⟨h2, ?_, fun _ => ⟨hsup, fun hph => ?_⟩⟩,
        ⟨hid.context, hid.generators, hid.route, rfl, ?_, ?_, fun hl' => ?_⟩,
        fun body hB i => hB.label i st (hnc hid) (hlb hid) sig₁ w hrun⟩
      · refine Driver.exit_loop _ hp hv (fun hph => ?_) hx
        unfold release
        simp only [cp_beq.2 hph, ↓reduceIte]
        rfl
      · have e : (forget (release cp (forget sig₁))).phase = sig₁.phase := by
          unfold release; split <;> rfl
        unfold Driver.Exit at hx
        rw [show (forget sig₁).phase = sig₁.phase from rfl, ← e, hph] at hx
        exact hx.elim
      · show Driver.handoff st.checkpoint sig₁ = Driver.handoff cp (forget sig₁)
        rw [hid.checkpoint, handoff_forget]
      · show forget (release st.checkpoint sig₁) = forget (release cp (forget sig₁))
        rw [hid.checkpoint, forget_release]
      · have hph := (labels_iff.1 hl').2.1
        rw [handoff_forget] at hph
        show (release st.checkpoint sig₁).batchSize = L.batchSize
        rw [hid.checkpoint]
        unfold release
        simp only [cp_beq.2 hph, ↓reduceIte]
        rw [step_batchSize hsr]
  by_cases hrs : restarts cp sig = true
  · -- The restart.
    have hlf : labels route cp sig = false := by simpa using hl
    obtain ⟨hp, hq, hne⟩ := restarts_iff.1 hrs
    have hst : Stable f (Good context generators I route · (v, cp, sig))
        (fun L => F4.restart context L sig.echelon) (fun _ _ => True) :=
      (hS.restart sig.echelon hne).weaken (fun s h => by
        have h2 := h.2.1; unfold Driver.Loop at h2; rw [hp] at h2; exact h2.2.2.2 hq)
        fun _ _ h => h
    have hech : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
        Ident context generators route L st s (v, cp, sig) → st.signature.echelon = sig.echelon :=
      fun {st _ _} hid => by
        have hs := hid.signature; dsimp only at hs; rw [← hs]; rfl
    have hlb : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
        Ident context generators route L st s (v, cp, sig) →
        labels st.route st.checkpoint st.signature = false ∧
          restarts st.checkpoint st.signature = true := fun {st _ _} hid => by
      rw [hid.route, hid.checkpoint]
      show labels route cp (forget st.signature) = false ∧ restarts cp (forget st.signature) = true
      rw [hid.signature]; exact ⟨hlf, hrs⟩
    obtain ⟨c, out, hd⟩ := hst v
    rcases out with e | ⟨cp', v'⟩
    · refine ⟨0 + 1, c, by omega, settles_exit fun s hs L hL' hfit st hid body hB y => ?_⟩
      have h := hd s hs.1 hs L hL' hfit
      rcases hsr : (F4.restart context L sig.echelon).run s with ⟨r', w⟩
      rw [hsr] at h
      obtain ⟨h1, h2⟩ := h
      cases h1
      exact hB.restartError y st (hnc hid) (hlb hid).1 (hlb hid).2 _ w
        (by rw [hid.context, hech hid, hid.workspace]; exact hsr) h2
    · have hy0 : stage route cp' (forget { phase := .handover }) = 0 := by
        have h1 : labels route cp' (forget { phase := .handover }) = false := by
          cases h' : labels route cp' (forget { phase := .handover })
          · rfl
          · rcases (labels_iff.1 h').2.2 with h | h <;> cases h
        have h2 : restarts cp' (forget { phase := .handover }) = false := by
          cases h' : restarts cp' (forget { phase := .handover })
          · rfl
          · exact absurd rfl (restarts_iff.1 h').2.2
        simp only [stage, h1, h2, Bool.false_eq_true, ↓reduceIte]
      have hnext : Next context route (v', cp', forget { phase := .handover }) (v, cp, sig) := by
        unfold Next key
        dsimp only
        rw [hy0]
        refine Prod.Lex.left _ _ ?_
        simp only [stage, hlf, hrs, Bool.false_eq_true, ↓reduceIte]
        omega
      obtain ⟨N, C, hN, hy⟩ := ih _ hnext
      refine ⟨N + 1, (c + { rounds := 1 }) + C, by simp; omega, settles_step hy ?_⟩
      intro s hs L hL' hfit st hid
      have h := hd s hs.1 hs L hL' hfit
      rcases hsr : (F4.restart context L sig.echelon).run s with ⟨_ | cp₁, w⟩ <;> rw [hsr] at h
      · exact absurd h.1 (by simp)
      obtain ⟨h1, h2, h3, -⟩ := h
      cases h1
      refine ⟨w, restarted st cp' w, h3, ⟨h2, Driver.restart_loop _ hp hq hne hs.2.1 hsr, fun h => ?_⟩,
        ⟨hid.context, hid.generators, hid.route, rfl, rfl, rfl, fun hl' => ?_⟩,
        fun body hB i => hB.restart i st (hnc hid) (hlb hid).1 (hlb hid).2 cp' w
          (by rw [hid.context, hech hid, hid.workspace]; exact hsr)⟩
      · unfold Driver.Labels at h
        simp only [Bool.and_eq_true] at h
        exact absurd h.2 (by decide)
      · rcases (labels_iff.1 hl').2.2 with h | h <;> cases h
  · -- One plain step.
    have hlf : labels route cp sig = false := by simpa using hl
    have hrf : restarts cp sig = false := by simpa using hrs
    have hst : Stable f (Good context generators I route · (v, cp, sig))
        (fun L => F4.step context L generators cp) (fun cp' s' => Inv context generators cp' s') :=
      (hS.step cp hc).weaken (fun s h => h.2.1.inv) fun _ _ h => h
    have hlb : ∀ {st : ResumeState} {s : Workspace} {L : Limits},
        Ident context generators route L st s (v, cp, sig) →
        labels st.route st.checkpoint st.signature = false ∧
          restarts st.checkpoint st.signature = false := fun {st _ _} hid => by
      rw [hid.route, hid.checkpoint]
      show labels route cp (forget st.signature) = false ∧ restarts cp (forget st.signature) = false
      rw [hid.signature]; exact ⟨hlf, hrf⟩
    obtain ⟨c, out, hd⟩ := hst v
    rcases out with e | ⟨cp', v'⟩
    · refine ⟨0 + 1, c, by omega, settles_exit fun s hs L hL' hfit st hid body hB y => ?_⟩
      have h := hd s hs.1 hs L hL' hfit
      rcases hsr : (F4.step context L generators cp).run s with ⟨r', w⟩
      rw [hsr] at h
      obtain ⟨h1, h2⟩ := h
      cases h1
      exact hB.error y st (hnc hid) (hlb hid).1 (hlb hid).2 _ w
        (by rw [hid.context, hid.generators, hid.checkpoint, hid.workspace]; exact hsr) h2
    · have hplain := fun {s w : Workspace} {L : Limits} (hs : Good context generators I route s (v, cp, sig))
          (hsr : (F4.step context L generators cp).run s = (.ok cp', w)) =>
        plain_lt (generators := generators) hs.2.1.inv hc hsr
      have hnext : Next context route (v', cp', sig) (v, cp, sig) := by
        have h := hd s₀ hs₀.1 hs₀ (ample f s₀ c) (flags_ample ..) (fits_ample ..)
        rcases hsr : (F4.step context (ample f s₀ c) generators cp).run s₀ with ⟨r', w⟩
        rw [hsr] at h
        obtain ⟨h1, h2, -, -⟩ := h
        cases h1
        obtain ⟨hin, hlt⟩ := hplain hs₀ hsr
        unfold Next key
        dsimp only
        rw [stage_of_not_input hin]
        have hx : stage route cp sig = 0 := by
          simp only [stage, hlf, hrf, Bool.false_eq_true, ↓reduceIte]
        have e0 : values s₀ = v := hs₀.1
        dsimp only at h2
        rw [hx, ← h2, ← e0]
        exact Prod.Lex.right _ (Prod.Lex.right _ hlt)
      obtain ⟨N, C, hN, hy⟩ := ih _ hnext
      refine ⟨N + 1, (c + { rounds := 1 }) + C, by simp; omega, settles_step hy ?_⟩
      intro s hs L hL' hfit st hid
      have h := hd s hs.1 hs L hL' hfit
      rcases hsr : (F4.step context L generators cp).run s with ⟨_ | cp₁, w⟩ <;> rw [hsr] at h
      · exact absurd h.1 (by simp)
      obtain ⟨h1, h2, h3, -⟩ := h
      cases h1
      have hin := (hplain hs hsr).1
      refine ⟨w, { st with workspace := w, checkpoint := cp' }, h3,
        ⟨h2, Driver.step_loop hraw _ hs.2.1 hsr, hs.2.2⟩,
        ⟨hid.context, hid.generators, hid.route, rfl, rfl, hid.signature, fun hl' => ?_⟩,
        fun body hB i => hB.ok i st (hnc hid) (hlb hid).1 (hlb hid).2 cp' w
          (by rw [hid.context, hid.generators, hid.checkpoint, hid.workspace]; exact hsr)⟩
      exact absurd (labels_iff.1 hl').2.1 hin

private theorem settled_fail {st : ResumeState} {e : ComputeError} (h : Cap e) :
    Settled (fail st e) := by
  rcases e with _ | _ | k | _ | _ | _ <;> try exact h.elim
  exact h

/-- The allowances fitting `C` from the initial workspace. -/
private def entry (context : Context) (C : Need) : Limits where
  work := C.work
  packedBytes := packedUsage (Driver.start context) + C.packedBytes
  monomials := C.monomials
  pairs := C.pairs
  rounds := C.rounds
  matrixEntries := C.matrixEntries
  matrixRows := C.matrixRows
  basis := C.basis
  «variables» := max C.variables context.variables
  batchSize := C.batchSize
  threads := C.threads

/-- The labelled checkpoint `computeCore` starts from, without its batch cap. -/
private def initial (context : Context) (route : Route) : Signature.Checkpoint :=
  forget (if (route == .auto && !Signature.supports context) = true then { phase := .handover }
    else { policy := route == .auto })

/-- **One flag class.** The requirement of the initial projected state, plus
the entry checks of `resumeWith`, gives `L₀` for the flag class `f`. -/
private theorem settles_class (hraw : ∀ r ∈ generators, RawValid context r)
    (hv : ∀ s sig, I s sig → TableValid s.table context.variables ∧ Support.SupportValid s.support)
    {f : Flags} (hS : StepStable context generators f)
    (hL : f.route ≠ .f4 → Signature.supports context = true → LabelledStable context generators I f)
    (randomState : UInt64) :
    ∃ L₀ : Limits, ∀ L, Dominates L₀ L → L.route ≠ .signature → flags L = f →
      Settled (computeCore context L generators randomState) := by
  obtain ⟨N, C, hN, h⟩ := run (I := I) hraw hv (route := f.route) hS hL
    (values (Driver.start context), {}, initial context f.route)
  refine ⟨entry context C, fun L hd hsig hL' => ?_⟩
  have hr : L.route = f.route := by rw [← hL']; rfl
  let sg : Signature.Checkpoint :=
    if (L.route == .auto && !Signature.supports context) = true then { phase := .handover }
    else { batchSize := L.batchSize, policy := L.route == .auto }
  let ho : Option Handover :=
    if (L.route == .auto && !Signature.supports context) = true then some .context else none
  let w₀ : Workspace :=
    { table := { arity := context.variables }, statistics := { route := L.route, signature.handover := ho } }
  have hfit : Fits L w₀ C :=
    { work := by show 0 + C.work ≤ L.work; have := hd.work; simp only [entry] at this; omega
      packedBytes := by
        show packedUsage (Driver.start context) + C.packedBytes ≤ L.packedBytes
        exact hd.packedBytes
      monomials := hd.monomials
      pairs := by show 0 + C.pairs ≤ L.pairs; have := hd.pairs; simp only [entry] at this; omega
      rounds := by show 0 + C.rounds ≤ L.rounds; have := hd.rounds; simp only [entry] at this; omega
      matrixEntries := by
        show 0 + C.matrixEntries ≤ L.matrixEntries; have := hd.matrixEntries
        simp only [entry] at this; omega
      matrixRows := by
        show 0 + C.matrixRows ≤ L.matrixRows; have := hd.matrixRows
        simp only [entry] at this; omega
      basis := hd.basis
      «variables» := le_trans (le_max_left _ _) hd.arity
      batchSize := hd.batchSize
      threads := hd.threads }
  have hvar : context.variables ≤ L.variables := le_trans (le_max_right _ _) hd.arity
  have hpb : packedUsage (Driver.start context) ≤ L.packedBytes := by
    have := hd.packedBytes; simp only [entry] at this; omega
  have hgood : Good context generators I f.route w₀ (values (Driver.start context), {},
      initial context f.route) := by
    obtain ⟨hT, hS'⟩ := Refines.Round.initial_valid (context := context) w₀.statistics
    refine ⟨rfl, ?_, fun hl => ⟨?_, fun hq => ?_⟩⟩
    · unfold Driver.Loop
      refine ⟨hT, hS', fun hq => ?_, fun _ => ?_⟩
      · revert hq; unfold initial forget; split <;> exact fun h => nomatch h
      · have he : (initial context f.route).echelon = #[] := by unfold initial forget; split <;> rfl
        rw [he]
        exact ⟨hT, hS', ⟨by simp, by simp, by simp, by simp⟩, fun h => absurd rfl h⟩
    · cases hsup : Signature.supports context
      · exfalso
        unfold Driver.Labels at hl
        dsimp only [initial, forget] at hl
        rw [hsup] at hl
        cases hf : f.route
        · rw [hf] at hl; revert hl; decide
        · exact absurd (hr.trans hf) hsig
        · rw [hf] at hl; revert hl; decide
      · rfl
    · revert hq hl
      unfold initial forget
      split
      · exact fun _ h => nomatch h
      · intro hl _
        unfold Driver.Labels at hl
        cases hf : f.route
        · rw [hf] at hl; cases hl
        · exact absurd (hr.trans hf) hsig
        · rfl
  have hid : Ident context generators f.route L
      ⟨context, generators, w₀, {}, randomState, L.scheduling, L.route, sg⟩ w₀
      (values (Driver.start context), {}, initial context f.route) := by
    refine ⟨rfl, rfl, hr, rfl, rfl, ?_, fun hl => ?_⟩
    · show forget sg = initial context f.route
      unfold initial; simp only [sg, hr]; split <;> rfl
    · show sg.batchSize = L.batchSize
      simp only [sg]
      split
      · rename_i hu
        rw [hr] at hu
        have : initial context f.route = forget { phase := .handover } := by
          unfold initial; simp only [hu, ↓reduceIte]
        rw [this] at hl
        rcases (labels_iff.1 hl).2.2 with h | h <;> cases h
      · rfl
  have hsb : sg.state.basis.size = 0 := by simp only [sg]; split <;> rfl
  unfold computeCore
  dsimp only
  split
  · rename_i hs
    simp only [Bool.and_eq_true] at hs
    have h1 := hs.1
    revert h1 hsig
    generalize L.route = r
    cases r <;> intro h1 h2 <;> first | exact absurd rfl h1 | exact absurd h2 (by decide)
  have hpb' : ¬ (0 + ({ arity := context.variables } : MonomialTable).bytes > L.packedBytes) := by
    have := hpb; simp only [packedUsage, Driver.start] at this; omega
  have hvar' : ¬ (context.variables > L.variables) := by omega
  have hne : (L.route != L.route) = false := by generalize L.route = r; cases r <;> rfl
  unfold resumeWith resumeBasis
  dsimp only
  have hsb : (if (L.route == Route.auto && !Signature.supports context) = true then
      ({ phase := .handover } : Signature.Checkpoint)
      else { batchSize := L.batchSize, policy := L.route == Route.auto }).state.basis.size = 0 := by
    split <;> rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.not_lt_zero, hpb', hvar',
    Array.size_empty, hsb, max_self]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : forIn (m := Id) (List.range' _ _ _) _ _ = r
  have hph : ∀ st : ResumeState, st.checkpoint.phase ≠ .complete →
      (st.checkpoint.phase == F4.Phase.complete) = false := fun st hc => by
    cases h : st.checkpoint.phase <;> first | exact absurd h hc | rfl
  obtain ⟨res, hres, hset⟩ := h w₀ hgood { L with scheduling := L.scheduling } hL' hfit _ hid _
    (by simp; have := hfit.rounds; simp [w₀] at this; omega) _ r hf (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y st hc hcap
        have hph : (st.checkpoint.phase == F4.Phase.complete) = true := by rw [hc]; rfl
        dsimp only
        simp only [hph, ↓reduceIte]
        refine ⟨_, rfl, _, rfl, ?_⟩
        show Settled (decodeComplete _ _)
        unfold decodeComplete
        split
        · trivial
        · rename_i heq
          exact settled_fail (hcap _ _ heq)
      · intro y st hc hl sig w hrun
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = true := hl
        dsimp only at hrun ⊢
        simp only [hph st hc, hl', Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        rfl
      · intro y st hc hl e w hrun hcap
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = true := hl
        dsimp only at hrun ⊢
        simp only [hph st hc, hl', Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        exact ⟨_, rfl, _, rfl, settled_fail hcap⟩
      · intro y st hc hl hrs cp w hrun
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := hl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = true := hrs
        dsimp only
        simp only [hph st hc, hl', hre, Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        rfl
      · intro y st hc hl hrs e w hrun hcap
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := hl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = true := hrs
        dsimp only
        simp only [hph st hc, hl', hre, Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        exact ⟨_, rfl, _, rfl, settled_fail hcap⟩
      · intro y st hc hl hrs cp w hrun
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := hl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = false := hrs
        dsimp only
        simp only [hph st hc, hl', hre, Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        rfl
      · intro y st hc hl hrs e w hrun hcap
        have hl' : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := hl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = false := hrs
        dsimp only
        simp only [hph st hc, hl', hre, Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        exact ⟨_, rfl, _, rfl, settled_fail hcap⟩)
  obtain ⟨r₁, r₂⟩ := r
  dsimp only at hres
  subst hres
  cases res <;> exact hset

instance : Finite Scheduling :=
  Finite.of_injective (fun s : Scheduling => s == .degree) fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : Finite Route :=
  Finite.of_injective (fun r : Route => (r == .f4, r == .signature)) fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : Finite Flags :=
  Finite.of_injective (fun f : Flags => (f.scheduling, f.route, f.nativeRows, f.densePivots,
      f.binaryPivots, f.delayedReduction, f.nativeMonomials, f.gebauerMoller, f.batchInterreduce,
      f.certifiedExit))
    fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

/-- The sum of the numeric allowances of `Limits`. -/
private def total (L : Limits) : ℕ :=
  L.work + L.packedBytes + L.monomials + L.pairs + L.rounds + L.matrixEntries + L.matrixRows +
    L.basis + L.variables + L.batchSize + L.threads

/-- Allowances with every numeric allowance `B`. -/
private def uniform (B : ℕ) : Limits :=
  { work := B, packedBytes := B, monomials := B, pairs := B, rounds := B, matrixEntries := B,
    matrixRows := B, basis := B, «variables» := B, batchSize := B, threads := B }

private theorem dominates_of {L₀ L : Limits} {B : ℕ} (h : total L₀ ≤ B)
    (hd : Dominates (uniform B) L) : Dominates L₀ L := by
  have := hd.1; have := hd.2; have := hd.3; have := hd.4; have := hd.5; have := hd.6
  have := hd.7; have := hd.8; have := hd.9; have := hd.10; have := hd.11
  simp only [total, uniform] at *
  constructor <;> omega

/-- **Termination from stable steps.** Let `R` be a set of routes without
`.signature`. If, for every flag class with a route in `R`, plain F4 and its
restart are stable from the driver invariant (`StepStable`) and, on a
supported context and a route other than `.f4`, the labelled phase is stable
for a labelled invariant `I` keeping a valid arena (`LabelledStable`), then
`computeCore` settles on every route in `R` once the allowances dominate some
`L₀`. -/
theorem eventually_settled_of (hraw : ∀ r ∈ generators, RawValid context r)
    {I : Workspace → Signature.Checkpoint → Prop}
    (hv : ∀ s sig, I s sig → TableValid s.table context.variables ∧ Support.SupportValid s.support)
    (R : Route → Prop) (hR : ¬ R .signature)
    (hS : ∀ f : Flags, R f.route → StepStable context generators f)
    (hL : ∀ f : Flags, R f.route → f.route ≠ .f4 → Signature.supports context = true →
      LabelledStable context generators I f)
    (randomState : UInt64) :
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      R limits.route → Settled (computeCore context limits generators randomState) := by
  have hc : ∀ f : Flags, ∃ L₀ : Limits, ∀ L, Dominates L₀ L → R L.route → flags L = f →
      Settled (computeCore context L generators randomState) := fun f => by
    by_cases hf : R f.route
    · obtain ⟨L₀, h⟩ := settles_class hraw hv (hS f hf) (hL f hf) randomState
      exact ⟨L₀, fun L hd hr hL' => h L hd (fun he => hR (he ▸ hr)) hL'⟩
    · exact ⟨{}, fun L _ hr hL => absurd (hL ▸ hr : R f.route) hf⟩
  choose L₀ hL₀ using hc
  obtain ⟨B, hB⟩ := Finite.exists_le (fun f => total (L₀ f))
  exact ⟨uniform B, fun L hd hr => hL₀ (flags L) L (dominates_of (hB _) hd) hr rfl⟩

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.eventually_settled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.eventually_settled_of
