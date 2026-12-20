/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Settle.Progress
public import HexGroebnerTheory.Refines.Driver
import all HexGroebner.Runtime
import all HexGroebner.F4
import all HexGroebner.Monomial
import all HexGroebnerTheory.Refines.Settle.Assembly.Decode
import Mathlib.Data.Fintype.Order

@[expose] public section

/-! Termination of the F4 driver from stable steps.

`StepStable context generators f` is the hypothesis bundle: for the flag class
`f`, each phase of `F4.step` (`input`, `round`, `interreduce`) is `Stable` from
every workspace and checkpoint satisfying the driver invariant `Driver.Inv`,
with `Driver.Inv` as its success postcondition. `eventually_settled_of`: if the
bundle holds for every flag class, then every allowance dominating some `L₀`
makes `computeCore` on the plain F4 route return a candidate or a hard
representation cap.

The proof follows the trajectory of projected states (values and checkpoint).
It is well-founded (`next_wf`): every step from a non-`.complete` checkpoint
satisfying the invariant raises the phase rank (`Progress.step_rank`) or stays
in `.pairs` and makes `Round.Next` progress (`Progress.step_next`), and both
read the workspace only through its values. By well-founded induction each
projected state has an iteration count `N` and a requirement `C`, independent
of the allowances, such that every fitting run of the driver loop from it with
at least `N` iterations left returns a settled result. Each step adds one round
to `C`, so `N ≤ C.rounds + 1` and `limits.rounds + 4` iterations suffice. The
loop's `.complete` exit returns the state, whose basis `resumeWith` then
decodes (`decodeBasis_stable`); the candidate it builds copies
`limits.batchSize`, so only its error exits are tracked. The entry
checks of `resumeBasis` hold for the initial workspace, and the maximum over the
finitely many flag classes gives `L₀`.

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

variable {context : Context} {generators : Array RawPolynomial} {f : Flags}

theorem StepStable.step (h : StepStable context generators f) (cp : F4.Checkpoint)
    (hc : cp.phase ≠ .complete) :
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s') := by
  cases hp : cp.phase
  · exact h.input cp hp
  · exact h.round cp hp
  · exact h.interreduce cp hp
  · exact absurd hp hc

/-- One successful step of the projected trajectory from a non-`.complete`
checkpoint satisfying the invariant. -/
def Next (context : Context) (generators : Array RawPolynomial)
    (y x : Values × F4.Checkpoint) : Prop :=
  ∃ s L s', values s = x.1 ∧ Inv context generators x.2 s ∧ x.2.phase ≠ .complete ∧
    Driver.Step context L generators (s, x.2) (s', y.2) ∧ values s' = y.1

/-- The termination measure of a projected state: the remaining phase rank,
then the round measure of `Progress.state`. -/
private def key (context : Context) (x : Values × F4.Checkpoint) : ℕ × Round (Fin context.variables) :=
  (3 - Progress.rank x.2.phase, ⟨Progress.leads context x.1.table x.2.basis, x.2.queue.heap.size⟩)

/-- The leading monomials do not read the arena's `work` field. -/
private theorem leads_values (s : Workspace) (B : Array BasisElement) :
    Progress.leads context (values s).table B = Progress.leads context s.table B := rfl

private theorem rank_le (p : F4.Phase) : Progress.rank p ≤ 3 := by
  cases p <;> simp [Progress.rank]

/-- **The projected trajectory is well-founded.** -/
theorem next_wf : WellFounded (Next context generators) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) Round.Next) (key context)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt Round.next_wf))
  rintro ⟨vy, cpy⟩ ⟨vx, cpx⟩ ⟨s, L, s', hv, hI, hc, hstep, hv'⟩
  dsimp only at hv hI hc hstep hv'
  subst hv hv'
  rcases Progress.step_rank hstep with ⟨hp, hp'⟩ | ⟨hp, -⟩ | hr
  · have hn := (Progress.step_next (Driver.Inv.to_at hp hI) hp hstep hp').2
    show Prod.Lex _ _ (3 - Progress.rank cpy.phase, _) (3 - Progress.rank cpx.phase, _)
    rw [hp, hp']
    have e : ∀ x : Workspace × F4.Checkpoint, Progress.state context x =
        ⟨Progress.leads context (values x.1).table x.2.basis, x.2.queue.heap.size⟩ := fun x => by
      rw [leads_values]; rfl
    rw [e, e] at hn
    exact Prod.Lex.right _ hn
  · exact absurd hp hc
  · refine Prod.Lex.left _ _ ?_
    have := rank_le cpy.phase
    dsimp only at hr ⊢
    omega

/-- The state of the driver loop of `resumeBasis`: an early exit (a completed
state or a result) and the resumable state. -/
private abbrev LoopState := Option (Except ComputeResult ResumeState) × ResumeState

/-- An exit of the driver loop settles: a completed state once `resumeWith`
decodes it, or a result directly. -/
private def Exit (L : Limits) : Except ComputeResult ResumeState → Prop
  | .ok st => Settled (decodeComplete L st)
  | .error r => Settled r

/-- The identity of a resumable state on the plain F4 route. -/
private def Ident (context : Context) (generators : Array RawPolynomial) (st : ResumeState) : Prop :=
  st.context = context ∧ st.generators = generators ∧ st.route = .f4 ∧ st.signature.echelon = #[]

/-- The loop body of `resumeBasis` under allowances `L`: an exit with the
state at `.complete`, and one `F4.step` otherwise. -/
private structure Body (L : Limits) (body : ℕ → LoopState → Id (ForInStep LoopState)) : Prop where
  decode : ∀ y (st : ResumeState), st.route = .f4 → st.checkpoint.phase = .complete →
    (∀ e w, (decode { st with workspace := { table := { arity := st.context.variables } } } L).run
      st.workspace = (.error e, w) → Cap e) →
    ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res
  ok : ∀ y (st : ResumeState), st.route = .f4 → st.signature.echelon = #[] →
    st.checkpoint.phase ≠ .complete → ∀ cp w, (F4.step st.context L st.generators st.checkpoint).run st.workspace = (.ok cp, w) →
      body y (none, st) = .yield (none, { st with workspace := w, checkpoint := cp })
  error : ∀ y (st : ResumeState), st.route = .f4 → st.signature.echelon = #[] →
    st.checkpoint.phase ≠ .complete → ∀ e w, (F4.step st.context L st.generators st.checkpoint).run st.workspace = (.error e, w) →
      Cap e → ∃ b, body y (none, st) = .done b ∧ ∃ res, b.1 = some res ∧ Exit L res

private theorem decode_error {st : ResumeState} {L : Limits} {s w : Workspace} {e : ComputeError}
    (h : (decode st L).run s = (.error e, w)) :
    ∃ w', (F4.decodeBasis st.context L st.checkpoint.basis).run s = (.error e, w') := by
  unfold decode at h
  rw [run_bind] at h
  rcases hd : (F4.decodeBasis st.context L st.checkpoint.basis).run s with ⟨_ | p, w'⟩ <;>
    rw [hd] at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

private theorem cons_of_le {xs : List ℕ} {N : ℕ} (h : N + 1 ≤ xs.length) :
    ∃ y xs', xs = y :: xs' ∧ N ≤ xs'.length := by
  cases xs with
  | nil => simp at h
  | cons y xs' => exact ⟨y, xs', rfl, by simpa using h⟩

/-- **The driver loop settles.** Every projected state has an iteration count
`N` and a requirement `C`, chosen before the allowances, such that every run
of the loop from it with at least `N` iterations, under allowances with flags
`f` fitting `C`, ends with a settled result. -/
private theorem run (hS : StepStable context generators f) (x : Values × F4.Checkpoint) :
    ∃ N C, N ≤ C.rounds + 1 ∧ ∀ s, values s = x.1 → Inv context generators x.2 s →
      ∀ L, flags L = f → Fits L s C → ∀ st : ResumeState, Ident context generators st →
      st.workspace = s → st.checkpoint = x.2 → ∀ xs : List ℕ, N ≤ xs.length →
      ∀ body r, (ForIn.forIn xs (none, st) body : Id LoopState) = r →
        Body L body → ∃ res, r.1 = some res ∧ Exit L res := by
  induction x using (next_wf (context := context) (generators := generators)).induction with
  | h x ih =>
  obtain ⟨v, cp⟩ := x
  by_cases hreal : ∃ s, values s = v ∧ Inv context generators cp s
  swap
  · exact ⟨1, {}, by simp, fun s hv hs => absurd ⟨s, hv, hs⟩ hreal⟩
  obtain ⟨s₀, hv₀, hs₀⟩ := hreal
  by_cases hc : cp.phase = .complete
  · obtain ⟨c, out, hd⟩ := decodeBasis_stable context cp.basis f (fun _ => True) v
    refine ⟨0 + 1, c, by omega, ?_⟩
    intro s hv hs L hL hfit st hid hw hcp xs hxs body r hr hB
    obtain ⟨y, xs', rfl, -⟩ := cons_of_le hxs
    have hrun := hd s hv trivial L hL hfit
    rcases hdr : (F4.decodeBasis context L cp.basis).run s with ⟨r', w⟩
    rw [hdr] at hrun
    obtain ⟨b, hb, res, hres, hset⟩ := hB.decode y st hid.2.2.1 (hcp ▸ hc) (fun e w' he => by
      obtain ⟨w'', he⟩ := decode_error he
      dsimp only at he hcp
      rw [hid.1, hcp, hw] at he
      rw [hdr] at he
      cases he
      rcases out with e' | ⟨a, v'⟩
      · obtain ⟨h1, h2⟩ := hrun; cases h1; exact h2
      · obtain ⟨h1, -⟩ := hrun; cases h1)
    subst hr
    refine ⟨res, ?_, hset⟩
    rw [List.forIn_cons, hb]
    exact hres
  · obtain ⟨c, out, hstep⟩ := hS.step cp hc v
    rcases out with e | ⟨cp', v'⟩
    · refine ⟨0 + 1, c, by omega, ?_⟩
      intro s hv hs L hL hfit st hid hw hcp xs hxs body r hr hB
      obtain ⟨y, xs', rfl, -⟩ := cons_of_le hxs
      obtain ⟨h1, hcap⟩ := hstep s hv hs L hL hfit
      rcases hsr : (F4.step context L generators cp).run s with ⟨r', w⟩
      rw [hsr] at h1
      cases h1
      obtain ⟨b, hb, res, hres, hset⟩ := hB.error y st hid.2.2.1 hid.2.2.2 (hcp ▸ hc) e w
        (by rw [hid.1, hid.2.1, hcp, hw]; exact hsr) hcap
      subst hr
      refine ⟨res, ?_, hset⟩
      rw [List.forIn_cons, hb]
      exact hres
    · have hnext : Next context generators (v', cp') (v, cp) := by
        have h := hstep s₀ hv₀ hs₀ (ample f s₀ c) (flags_ample ..) (fits_ample ..)
        rcases hsr : (F4.step context (ample f s₀ c) generators cp).run s₀ with ⟨r', w⟩
        rw [hsr] at h
        obtain ⟨h1, h2, -, -⟩ := h
        cases h1
        exact ⟨s₀, ample f s₀ c, w, hv₀, hs₀, hc, hsr, h2⟩
      obtain ⟨N, C, hN, hrest⟩ := ih (v', cp') hnext
      refine ⟨N + 1, (c + { rounds := 1 }) + C, by simp; omega, ?_⟩
      intro s hv hs L hL hfit st hid hw hcp xs hxs body r hr hB
      obtain ⟨y, xs', rfl, hxs'⟩ := cons_of_le hxs
      have hc₁ : c ≤ (c + { rounds := 1 }) + C :=
        Need.le_trans (Need.le_add_left c _) (Need.le_add_left _ C)
      obtain ⟨h1, h2, h3, h4⟩ := hstep s hv hs L hL (hfit.mono hc₁)
      rcases hsr : (F4.step context L generators cp).run s with ⟨r', w⟩
      rw [hsr] at h1 h2 h3 h4
      cases h1
      have hb := hB.ok y st hid.2.2.1 hid.2.2.2 (hcp ▸ hc) cp' w (by rw [hid.1, hid.2.1, hcp, hw]; exact hsr)
      have hfit' : Fits L w C := hfit.rest (h3.mono (Need.le_add_left c _))
      subst hr
      refine hrest w h2 h4 L hL hfit' { st with workspace := w, checkpoint := cp' }
        ⟨hid.1, hid.2.1, hid.2.2.1, hid.2.2.2⟩ rfl rfl xs' hxs' body _ ?_ hB
      rw [List.forIn_cons, hb]
      rfl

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

/-- **One flag class.** The requirement of the initial projected state, plus
the entry checks of `resumeWith`, gives `L₀` for the flag class `f`. -/
private theorem settles_class (hS : StepStable context generators f) (randomState : UInt64) :
    ∃ L₀ : Limits, ∀ L, Dominates L₀ L → L.route = .f4 → flags L = f →
      Settled (computeCore context L generators randomState) := by
  obtain ⟨N, C, hN, h⟩ := run hS (values (Driver.start context), {})
  refine ⟨entry context C, fun L hd hroute hL => ?_⟩
  let w₀ : Workspace := { table := { arity := context.variables }, statistics := { route := L.route } }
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
  unfold computeCore
  dsimp only
  split
  · rename_i hsig; rw [hroute] at hsig; exact Bool.false_ne_true hsig
  have hu : (L.route == Route.auto && !Signature.supports context) = false := by rw [hroute]; rfl
  simp only [hu, Bool.false_eq_true, ↓reduceIte]
  have hpb' : ¬ (0 + ({ arity := context.variables } : MonomialTable).bytes > L.packedBytes) := by
    have := hpb; simp only [packedUsage, Driver.start] at this; omega
  have hvar' : ¬ (context.variables > L.variables) := by omega
  have hne : (L.route != L.route) = false := by rw [hroute]; rfl
  unfold resumeWith resumeBasis
  dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.not_lt_zero, hpb', hvar',
    Array.size_empty, max_self]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : forIn (m := Id) (List.range' _ _ _) _ _ = r
  obtain ⟨res, hres, hset⟩ := h w₀ rfl
    (Driver.Inv.of_at rfl (Refines.Round.initial_valid _)) { L with scheduling := L.scheduling } hL hfit
    _ ⟨rfl, rfl, hroute, rfl⟩ rfl rfl _
    (by simp; have := hfit.rounds; simp [w₀] at this; omega) _ r hf (by
      refine ⟨?_, ?_, ?_⟩
      · intro y st _ hc hcap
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
      · intro y st hr he hc cp w hrun
        have hph : (st.checkpoint.phase == F4.Phase.complete) = false := by
          cases h : st.checkpoint.phase <;> first | exact absurd h hc | rfl
        have hsig : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := by
          rw [hr]; rfl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = false := by rw [he]; simp
        dsimp only
        simp only [hph, hsig, hre, Bool.false_eq_true, ↓reduceIte]
        rw [hrun]
        rfl
      · intro y st hr he hc e w hrun hcap
        have hph : (st.checkpoint.phase == F4.Phase.complete) = false := by
          cases h : st.checkpoint.phase <;> first | exact absurd h hc | rfl
        have hsig : (st.route != Route.f4 && st.checkpoint.phase == F4.Phase.input &&
            (st.signature.phase == Signature.Phase.input ||
              st.signature.phase == Signature.Phase.rounds)) = false := by
          rw [hr]; rfl
        have hre : (st.checkpoint.phase == F4.Phase.input &&
            st.signature.phase == Signature.Phase.handover &&
            !st.signature.echelon.isEmpty) = false := by rw [he]; simp
        dsimp only
        simp only [hph, hsig, hre, Bool.false_eq_true, ↓reduceIte]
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

/-- **Termination from stable steps.** If every phase of `F4.step` is stable
from the driver invariant for every flag class of the plain F4 route, then
`computeCore` settles once the allowances dominate some `L₀`: the statement of
`eventually_settled` in `Refines.Statement`. -/
theorem eventually_settled_of
    (h : ∀ f : Flags, f.route = .f4 → StepStable context generators f) (randomState : UInt64) :
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      limits.route = .f4 → Settled (computeCore context limits generators randomState) := by
  have hc : ∀ f : Flags, ∃ L₀ : Limits, ∀ L, Dominates L₀ L → L.route = .f4 → flags L = f →
      Settled (computeCore context L generators randomState) := fun f => by
    by_cases hf : f.route = .f4
    · exact settles_class (h f hf) randomState
    · exact ⟨{}, fun L _ hr hL => absurd (hL ▸ hr : f.route = .f4) hf⟩
  choose L₀ hL₀ using hc
  obtain ⟨B, hB⟩ := Finite.exists_le (fun f => total (L₀ f))
  exact ⟨uniform B, fun L hd hr => hL₀ (flags L) L (dominates_of (hB _) hd) hr rfl⟩

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.eventually_settled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.eventually_settled_of
