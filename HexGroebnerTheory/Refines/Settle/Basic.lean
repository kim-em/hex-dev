/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Runtime
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# The settling judgment

`eventually_settled` asks for one allowance vector `L₀` such that every `Limits`
dominating it settles. This file defines the judgment it is proved in.

A run of a computation has *data* and *counters*. The data are the monomial table
(without its work counter) and the support scratch (`data`); the counters are the
`Statistics`. Once the allowances are large, the executable's data no longer depend on
the limits, but its counters can (chunking by the remaining work, for example), and the
starting counters differ between calls. So the judgment fixes the data and only bounds
the counters.

`Run x fl L₀ c d r d'` says: for every allowance vector `L` with flag profile `fl` that
dominates the thresholds `L₀`, and every start workspace with data `d` whose budgeted
counters leave headroom `c` below `L`, the computation `x L` returns `r`, ends with data
`d'`, and raises each budgeted counter by at most `c`. Thresholds take a maximum and
headroom adds through `bind` (`Run.bind`). `Settles x fl d Q` packages this
existentially, with `r` a success satisfying `Q` or a hard representation cap; it
composes like a Hoare triple through `bind`, `if`, `match`, `forIn` over lists and
ranges, and limit-indexed fuel loops (`Settles.fuel`).

The counters with an allowance are `work`, `allocatedBytes` (against `packedBytes`, together
with the table's bytes, which are data), `pairs`, `rounds`, `matrixEntries` and
`matrixRows`. The other allowances (`monomials`, `basis`, `variables`, `batchSize`,
`threads`) are compared only with data, so they are thresholds in `L₀`.
-/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner

/-! ## Allowances -/

/-- Same as `HexGroebnerTheory.Refines.HardCap`: the representation caps no allowance
raises. -/
def HardCap : MonomialError → Prop
  | .index | .exponent | .degree | .address => True
  | _ => False

/-- Same as `HexGroebnerTheory.Refines.Dominates`: `L₀ ≤ L` on every `Nat` field. -/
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

theorem Dominates.refl (L : Limits) : Dominates L L :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Dominates.trans {L₁ L₂ L₃ : Limits} (h : Dominates L₁ L₂) (h' : Dominates L₂ L₃) :
    Dominates L₁ L₃ :=
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2 h'.2, Nat.le_trans h.3 h'.3, Nat.le_trans h.4 h'.4,
    Nat.le_trans h.5 h'.5, Nat.le_trans h.6 h'.6, Nat.le_trans h.7 h'.7, Nat.le_trans h.8 h'.8,
    Nat.le_trans h.9 h'.9, Nat.le_trans h.10 h'.10, Nat.le_trans h.11 h'.11⟩

/-- All allowances zero. -/
def bot : Limits :=
  { work := 0, packedBytes := 0, monomials := 0, pairs := 0, rounds := 0, matrixEntries := 0,
    matrixRows := 0, basis := 0, «variables» := 0, batchSize := 0, threads := 0 }

theorem bot_dominates (L : Limits) : Dominates bot L :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Fieldwise maximum of the allowances (flags from `L₁`). -/
def sup (L₁ L₂ : Limits) : Limits :=
  { L₁ with
    work := max L₁.work L₂.work, packedBytes := max L₁.packedBytes L₂.packedBytes
    monomials := max L₁.monomials L₂.monomials, pairs := max L₁.pairs L₂.pairs
    rounds := max L₁.rounds L₂.rounds, matrixEntries := max L₁.matrixEntries L₂.matrixEntries
    matrixRows := max L₁.matrixRows L₂.matrixRows, basis := max L₁.basis L₂.basis
    «variables» := max L₁.variables L₂.variables, batchSize := max L₁.batchSize L₂.batchSize
    threads := max L₁.threads L₂.threads }

theorem Dominates.sup {L₁ L₂ L : Limits} (h₁ : Dominates L₁ L) (h₂ : Dominates L₂ L) :
    Dominates (Settle.sup L₁ L₂) L :=
  ⟨Nat.max_le.2 ⟨h₁.1, h₂.1⟩, Nat.max_le.2 ⟨h₁.2, h₂.2⟩, Nat.max_le.2 ⟨h₁.3, h₂.3⟩,
    Nat.max_le.2 ⟨h₁.4, h₂.4⟩, Nat.max_le.2 ⟨h₁.5, h₂.5⟩, Nat.max_le.2 ⟨h₁.6, h₂.6⟩,
    Nat.max_le.2 ⟨h₁.7, h₂.7⟩, Nat.max_le.2 ⟨h₁.8, h₂.8⟩, Nat.max_le.2 ⟨h₁.9, h₂.9⟩,
    Nat.max_le.2 ⟨h₁.10, h₂.10⟩, Nat.max_le.2 ⟨h₁.11, h₂.11⟩⟩

theorem Dominates.left {L₁ L₂ L : Limits} (h : Dominates (Settle.sup L₁ L₂) L) : Dominates L₁ L :=
  ((show Dominates L₁ (Settle.sup L₁ L₂) from ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
    Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
    Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩).trans h)

theorem Dominates.right {L₁ L₂ L : Limits} (h : Dominates (Settle.sup L₁ L₂) L) : Dominates L₂ L :=
  ((show Dominates L₂ (Settle.sup L₁ L₂) from ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩).trans h)

instance : Fintype Scheduling := ⟨{.degree, .sugar}, by intro x; cases x <;> simp⟩
instance : Fintype Route := ⟨{.f4, .signature}, by intro x; cases x <;> simp⟩

/-- The fields of `Limits` that are not allowances. `eventually_settled` fixes a profile,
then takes the maximum of the thresholds over the finitely many profiles (`uniform`). -/
structure Flags where
  scheduling : Scheduling
  route : Route
  nativeRows : Bool
  densePivots : Bool
  binaryPivots : Bool
  delayedReduction : Bool
  nativeMonomials : Bool
  gebauerMoller : Bool
  batchInterreduce : Bool
  deriving DecidableEq

instance : Finite Flags :=
  Finite.of_injective (fun f : Flags => (f.scheduling, f.route, f.nativeRows, f.densePivots,
      f.binaryPivots, f.delayedReduction, f.nativeMonomials, f.gebauerMoller, f.batchInterreduce))
    (by intro a b h; cases a; cases b; simp_all)

/-- The flag profile of an allowance vector. -/
def flags (L : Limits) : Flags :=
  ⟨L.scheduling, L.route, L.nativeRows, L.densePivots, L.binaryPivots, L.delayedReduction,
    L.nativeMonomials, L.gebauerMoller, L.batchInterreduce⟩

@[simp] theorem flags_sup (L₁ L₂ : Limits) : flags (sup L₁ L₂) = flags L₁ := rfl

/-- `p` holds for every allowance vector of profile `fl` dominating some threshold. -/
def Eventually (fl : Flags) (p : Limits → Prop) : Prop :=
  ∃ L₀, ∀ L, flags L = fl → Dominates L₀ L → p L

theorem Eventually.of_forall {fl : Flags} {p : Limits → Prop} (h : ∀ L, p L) : Eventually fl p :=
  ⟨bot, fun L _ _ => h L⟩

theorem Eventually.and {fl : Flags} {p q : Limits → Prop} (hp : Eventually fl p)
    (hq : Eventually fl q) : Eventually fl fun L => p L ∧ q L := by
  obtain ⟨L₁, h₁⟩ := hp
  obtain ⟨L₂, h₂⟩ := hq
  exact ⟨sup L₁ L₂, fun L hf hd => ⟨h₁ L hf hd.left, h₂ L hf hd.right⟩⟩

theorem Eventually.mono {fl : Flags} {p q : Limits → Prop} (hp : Eventually fl p)
    (h : ∀ L, flags L = fl → p L → q L) : Eventually fl q := by
  obtain ⟨L₀, h₀⟩ := hp
  exact ⟨L₀, fun L hf hd => h L hf (h₀ L hf hd)⟩

/-- A monotone property with a threshold for every profile has one threshold for all. -/
theorem uniform {P : Flags → Limits → Prop}
    (mono : ∀ fl L L', Dominates L L' → P fl L → P fl L') (h : ∀ fl, ∃ L, P fl L) :
    ∃ L, ∀ fl, P fl L := by
  choose g hg using h
  have key : ∀ l : List Flags, ∃ L, ∀ fl ∈ l, Dominates (g fl) L := by
    intro l
    induction l with
    | nil => exact ⟨bot, by simp⟩
    | cons fl l ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨sup (g fl) L, ?_⟩
      intro fl' hfl'
      rcases List.mem_cons.1 hfl' with rfl | hm
      · exact (Dominates.refl _).left
      · exact (hL fl' hm).trans (Dominates.refl _).right
  have := Fintype.ofFinite Flags
  obtain ⟨L, hL⟩ := key (Finset.univ : Finset Flags).toList
  exact ⟨L, fun fl => mono fl _ _ (hL fl (by simp)) (hg fl)⟩

/-! ## Headroom on budgeted counters -/

/-- Headroom on the six budgeted counters. -/
structure Cost where
  work : Nat := 0
  bytes : Nat := 0
  pairs : Nat := 0
  rounds : Nat := 0
  entries : Nat := 0
  rows : Nat := 0

instance : Add Cost where
  add c c' := ⟨c.work + c'.work, c.bytes + c'.bytes, c.pairs + c'.pairs, c.rounds + c'.rounds,
    c.entries + c'.entries, c.rows + c'.rows⟩

instance : Zero Cost := ⟨{}⟩

instance : LE Cost where
  le c c' := c.work ≤ c'.work ∧ c.bytes ≤ c'.bytes ∧ c.pairs ≤ c'.pairs ∧ c.rounds ≤ c'.rounds ∧
    c.entries ≤ c'.entries ∧ c.rows ≤ c'.rows

namespace Cost

@[simp] theorem add_work (c c' : Cost) : (c + c').work = c.work + c'.work := rfl
@[simp] theorem add_bytes (c c' : Cost) : (c + c').bytes = c.bytes + c'.bytes := rfl
@[simp] theorem add_pairs (c c' : Cost) : (c + c').pairs = c.pairs + c'.pairs := rfl
@[simp] theorem add_rounds (c c' : Cost) : (c + c').rounds = c.rounds + c'.rounds := rfl
@[simp] theorem add_entries (c c' : Cost) : (c + c').entries = c.entries + c'.entries := rfl
@[simp] theorem add_rows (c c' : Cost) : (c + c').rows = c.rows + c'.rows := rfl
@[simp] theorem zero_work : (0 : Cost).work = 0 := rfl
@[simp] theorem zero_bytes : (0 : Cost).bytes = 0 := rfl
@[simp] theorem zero_pairs : (0 : Cost).pairs = 0 := rfl
@[simp] theorem zero_rounds : (0 : Cost).rounds = 0 := rfl
@[simp] theorem zero_entries : (0 : Cost).entries = 0 := rfl
@[simp] theorem zero_rows : (0 : Cost).rows = 0 := rfl

/-- `L` leaves headroom `c` above the counters `s`. Packed bytes are checked with the
table's bytes added; those are data, so a cost includes the bytes of the tables it reaches. -/
structure Fits (c : Cost) (s : Statistics) (L : Limits) : Prop where
  work : s.work + c.work ≤ L.work
  bytes : s.allocatedBytes + c.bytes ≤ L.packedBytes
  pairs : s.pairs + c.pairs ≤ L.pairs
  rounds : s.rounds + c.rounds ≤ L.rounds
  entries : s.matrixEntries + c.entries ≤ L.matrixEntries
  rows : s.matrixRows + c.rows ≤ L.matrixRows

/-- The counters `t` exceed `s` by at most `c`. Unbudgeted counters are unconstrained. -/
structure Within (c : Cost) (s t : Statistics) : Prop where
  work : t.work ≤ s.work + c.work
  bytes : t.allocatedBytes ≤ s.allocatedBytes + c.bytes
  pairs : t.pairs ≤ s.pairs + c.pairs
  rounds : t.rounds ≤ s.rounds + c.rounds
  entries : t.matrixEntries ≤ s.matrixEntries + c.entries
  rows : t.matrixRows ≤ s.matrixRows + c.rows

theorem Fits.mono {c c' : Cost} {s : Statistics} {L : Limits} (h : c ≤ c') (hf : Fits c' s L) :
    Fits c s L := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by have := hf.1; omega, by have := hf.2; omega, by have := hf.3; omega,
    by have := hf.4; omega, by have := hf.5; omega, by have := hf.6; omega⟩

theorem Within.mono {c c' : Cost} {s t : Statistics} (h : c ≤ c') (hw : Within c s t) :
    Within c' s t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by have := hw.1; omega, by have := hw.2; omega, by have := hw.3; omega,
    by have := hw.4; omega, by have := hw.5; omega, by have := hw.6; omega⟩

theorem Fits.left {c c' : Cost} {s : Statistics} {L : Limits} (h : Fits (c + c') s L) :
    Fits c s L :=
  ⟨by have := h.1; simp at this; omega, by have := h.2; simp at this; omega,
    by have := h.3; simp at this; omega, by have := h.4; simp at this; omega,
    by have := h.5; simp at this; omega, by have := h.6; simp at this; omega⟩

/-- After spending at most `c`, headroom `c'` remains of `c + c'`. -/
theorem Fits.right {c c' : Cost} {s t : Statistics} {L : Limits} (h : Fits (c + c') s L)
    (hw : Within c s t) : Fits c' t L :=
  ⟨by have := h.1; have := hw.1; simp at *; omega, by have := h.2; have := hw.2; simp at *; omega,
    by have := h.3; have := hw.3; simp at *; omega, by have := h.4; have := hw.4; simp at *; omega,
    by have := h.5; have := hw.5; simp at *; omega, by have := h.6; have := hw.6; simp at *; omega⟩

theorem Within.trans {c c' : Cost} {s t u : Statistics} (h : Within c s t) (h' : Within c' t u) :
    Within (c + c') s u :=
  ⟨by have := h.1; have := h'.1; simp; omega, by have := h.2; have := h'.2; simp; omega,
    by have := h.3; have := h'.3; simp; omega, by have := h.4; have := h'.4; simp; omega,
    by have := h.5; have := h'.5; simp; omega, by have := h.6; have := h'.6; simp; omega⟩

theorem Within.refl (c : Cost) (s : Statistics) : Within c s s :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The allowances that leave headroom `c` above the counters `s`. -/
def limits (c : Cost) (s : Statistics) : Limits :=
  { bot with
    work := s.work + c.work, packedBytes := s.allocatedBytes + c.bytes, pairs := s.pairs + c.pairs
    rounds := s.rounds + c.rounds, matrixEntries := s.matrixEntries + c.entries
    matrixRows := s.matrixRows + c.rows }

theorem fits_of_dominates {c : Cost} {s : Statistics} {L : Limits}
    (h : Dominates (c.limits s) L) : Fits c s L :=
  ⟨h.work, h.packedBytes, h.pairs, h.rounds, h.matrixEntries, h.matrixRows⟩

end Cost

/-! ## Data and runs -/

/-- The data of a workspace: everything except the counters, including the table's
work field, which `Computation.intern` and its relatives overwrite with the counter. -/
abbrev Data := MonomialTable × SupportWorkspace

/-- The data of a workspace. -/
def data (w : Workspace) : Data := ({ w.table with work := 0 }, w.support)

/-- Run a computation from a workspace. -/
def exec {α : Type} (x : Computation α) (w : Workspace) : Except ComputeError α × Workspace :=
  x.run.run w

/-- `x` run from the workspace `w`: for every allowance vector `L` of profile `fl` that
dominates `L₀` and leaves headroom `c` above the counters of `w`, `x L` returns `r`, ends
with data `d'` and spends at most `c`. -/
def At {α : Type} (x : Limits → Computation α) (fl : Flags) (L₀ : Limits) (c : Cost)
    (w : Workspace) (r : Except ComputeError α) (d' : Data) : Prop :=
  ∀ L, flags L = fl → Dominates L₀ L → c.Fits w.statistics L →
    (exec (x L) w).1 = r ∧ data (exec (x L) w).2 = d' ∧
      c.Within w.statistics (exec (x L) w).2.statistics

/-- `x` run from every workspace with data `d` (`At`), with the same thresholds, headroom,
result and final data. -/
def Run {α : Type} (x : Limits → Computation α) (fl : Flags) (L₀ : Limits) (c : Cost)
    (d : Data) (r : Except ComputeError α) (d' : Data) : Prop :=
  ∀ w, data w = d → At x fl L₀ c w r d'

/-- The exits allowed once allowances are large: a success satisfying `Q`, or a hard
representation cap. Never exhaustion, an internal failure or invalid input. -/
def Exit {α : Type} (Q : α → Data → Prop) : Except ComputeError α → Data → Prop
  | .ok a, d => Q a d
  | .error (.representation e), _ => HardCap e
  | .error _, _ => False

/-- `x` settles from data `d` with postcondition `Q`: some thresholds and headroom fix its
result and final data (`Run`), and the result is an allowed exit (`Exit`). -/
def Settles {α : Type} (x : Limits → Computation α) (fl : Flags) (d : Data)
    (Q : α → Data → Prop) : Prop :=
  ∃ L₀ c r d', Run x fl L₀ c d r d' ∧ Exit Q r d'

/-! ## Running the monad -/

theorem exec_bind {α β : Type} (x : Computation α) (f : α → Computation β) (w : Workspace) :
    exec (x >>= f) w = match exec x w with
      | (.ok a, w') => exec (f a) w'
      | (.error e, w') => (.error e, w') := by
  simp only [exec, ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run w with ⟨_ | _, _⟩ <;> rfl

@[simp] theorem exec_pure {α : Type} (a : α) (w : Workspace) :
    exec (pure a : Computation α) w = (.ok a, w) := rfl

@[simp] theorem exec_throw {α : Type} (e : ComputeError) (w : Workspace) :
    exec (throw e : Computation α) w = (.error e, w) := rfl

@[simp] theorem exec_get (w : Workspace) : exec (get : Computation Workspace) w = (.ok w, w) := rfl

@[simp] theorem exec_set (w w' : Workspace) : exec (set w' : Computation PUnit) w = (.ok (), w') :=
  rfl

theorem exec_ite {α : Type} (p : Prop) [Decidable p] (x y : Computation α) (w : Workspace) :
    exec (if p then x else y) w = if p then exec x w else exec y w := by
  split <;> rfl

@[simp] theorem exec_modify (f : Workspace → Workspace) (w : Workspace) :
    exec (modify f : Computation PUnit) w = (.ok (), f w) := rfl

/-! ## `Run` -/

namespace Run

variable {α β : Type} {fl : Flags}

theorem mono {x : Limits → Computation α} {L₀ L₁ : Limits} {c c' : Cost} {d d' : Data}
    {r : Except ComputeError α} (h : Run x fl L₀ c d r d') (hL : Dominates L₀ L₁) (hc : c ≤ c') :
    Run x fl L₁ c' d r d' := by
  intro w hw L hf hd hfit
  obtain ⟨h1, h2, h3⟩ := h w hw L hf (hL.trans hd) (hfit.mono hc)
  exact ⟨h1, h2, h3.mono hc⟩

theorem pure (a : α) (d : Data) : Run (fun _ => (pure a : Computation α)) fl bot 0 d (.ok a) d := by
  intro w hw L _ _ _
  exact ⟨rfl, hw, Cost.Within.refl _ _⟩

theorem throw (e : ComputeError) (d : Data) :
    Run (fun _ => (throw e : Computation α)) fl bot 0 d (.error e) d := by
  intro w hw L _ _ _
  exact ⟨rfl, hw, Cost.Within.refl _ _⟩

theorem bind {x : Limits → Computation α} {f : Limits → α → Computation β} {L₁ L₂ : Limits}
    {c₁ c₂ : Cost} {d d₁ d₂ : Data} {a : α} {r : Except ComputeError β}
    (hx : Run x fl L₁ c₁ d (.ok a) d₁) (hf : Run (fun L => f L a) fl L₂ c₂ d₁ r d₂) :
    Run (fun L => x L >>= f L) fl (sup L₁ L₂) (c₁ + c₂) d r d₂ := by
  intro w hw L hfl hd hfit
  obtain ⟨h1, h2, h3⟩ := hx w hw L hfl hd.left hfit.left
  rw [exec_bind]
  revert h1 h2 h3
  rcases exec (x L) w with ⟨_ | a', w'⟩
  · intro h1; cases h1
  · intro h1 h2 h3
    cases h1
    obtain ⟨g1, g2, g3⟩ := hf w' h2 L hfl hd.right (hfit.right h3)
    exact ⟨g1, g2, h3.trans g3⟩

theorem bind_error {x : Limits → Computation α} {f : Limits → α → Computation β} {L₀ : Limits}
    {c : Cost} {d d' : Data} {e : ComputeError} (hx : Run x fl L₀ c d (.error e) d') :
    Run (fun L => x L >>= f L) fl L₀ c d (.error e) d' := by
  intro w hw L hfl hd hfit
  obtain ⟨h1, h2, h3⟩ := hx w hw L hfl hd hfit
  rw [exec_bind]
  revert h1 h2 h3
  rcases exec (x L) w with ⟨_ | a', w'⟩
  · intro h1 h2 h3; cases h1; exact ⟨rfl, h2, h3⟩
  · intro h1; cases h1

/-- Computations that agree once the allowances are large run alike. -/
theorem congr {x y : Limits → Computation α} {L₀ L₁ : Limits} {c : Cost} {d d' : Data}
    {r : Except ComputeError α} (hxy : ∀ L, flags L = fl → Dominates L₀ L → x L = y L)
    (h : Run y fl L₁ c d r d') : Run x fl (sup L₀ L₁) c d r d' := by
  intro w hw L hfl hd hfit
  rw [hxy L hfl hd.left]
  exact h w hw L hfl hd.right hfit

/-- Read the workspace: the continuation may depend on the actual start workspace. -/
theorem get_bind {f : Limits → Workspace → Computation α} {L₀ : Limits} {c : Cost} {d d' : Data}
    {r : Except ComputeError α} (h : ∀ w, data w = d → At (fun L => f L w) fl L₀ c w r d') :
    Run (fun L => get >>= f L) fl L₀ c d r d' := by
  intro w hw L hfl hd hfit
  rw [exec_bind]
  exact h w hw L hfl hd hfit

/-- A workspace update that keeps the counters within `c`. -/
theorem modify {f : Workspace → Workspace} {c : Cost} {d d' : Data}
    (h : ∀ w, data w = d → data (f w) = d' ∧ c.Within w.statistics (f w).statistics) :
    Run (fun _ => (modify f : Computation PUnit)) fl bot c d (.ok ()) d' := by
  intro w hw L _ _ _
  exact ⟨rfl, (h w hw).1, (h w hw).2⟩

end Run

/-- Overwrite the workspace read at the start (`Run.get_bind`). -/
theorem At.set {fl : Flags} {L₀ : Limits} {c : Cost} {w w' : Workspace}
    (h : c.Within w.statistics w'.statistics) :
    At (fun _ => (set w' : Computation PUnit)) fl L₀ c w (.ok ()) (data w') := by
  intro L _ _ _
  exact ⟨rfl, rfl, h⟩

theorem At.bind {α β : Type} {fl : Flags} {x : Limits → Computation α}
    {f : Limits → α → Computation β} {L₁ L₂ : Limits} {c₁ c₂ : Cost} {w : Workspace}
    {d₁ d₂ : Data} {a : α} {r : Except ComputeError β}
    (hx : At x fl L₁ c₁ w (.ok a) d₁) (hf : Run (fun L => f L a) fl L₂ c₂ d₁ r d₂) :
    At (fun L => x L >>= f L) fl (sup L₁ L₂) (c₁ + c₂) w r d₂ := by
  intro L hfl hd hfit
  obtain ⟨h1, h2, h3⟩ := hx L hfl hd.left hfit.left
  rw [exec_bind]
  revert h1 h2 h3
  rcases exec (x L) w with ⟨_ | a', w'⟩
  · intro h1; cases h1
  · intro h1 h2 h3
    cases h1
    obtain ⟨g1, g2, g3⟩ := hf w' h2 L hfl hd.right (hfit.right h3)
    exact ⟨g1, g2, h3.trans g3⟩

/-! ## `Settles` -/

namespace Settles

variable {α β : Type} {fl : Flags}

theorem of_run {x : Limits → Computation α} {L₀ : Limits} {c : Cost} {d d' : Data}
    {r : Except ComputeError α} {Q : α → Data → Prop} (h : Run x fl L₀ c d r d')
    (hr : Exit Q r d') : Settles x fl d Q :=
  ⟨L₀, c, r, d', h, hr⟩

theorem post {x : Limits → Computation α} {d : Data} {P Q : α → Data → Prop}
    (h : Settles x fl d P) (hPQ : ∀ a d', P a d' → Q a d') : Settles x fl d Q := by
  obtain ⟨L₀, c, r, d', h, hr⟩ := h
  refine ⟨L₀, c, r, d', h, ?_⟩
  match r, hr with
  | .ok a, hr => exact hPQ a d' hr
  | .error (.representation e), hr => exact hr

theorem pure {a : α} {d : Data} {Q : α → Data → Prop} (h : Q a d) :
    Settles (fun _ => (pure a : Computation α)) fl d Q :=
  of_run (Run.pure a d) h

theorem throw {e : MonomialError} {d : Data} {Q : α → Data → Prop} (h : HardCap e) :
    Settles (fun _ => (throw (.representation e) : Computation α)) fl d Q :=
  of_run (Run.throw _ d) h

theorem bind {x : Limits → Computation α} {f : Limits → α → Computation β} {d : Data}
    {P : α → Data → Prop} {Q : β → Data → Prop} (hx : Settles x fl d P)
    (hf : ∀ a d', P a d' → Settles (fun L => f L a) fl d' Q) :
    Settles (fun L => x L >>= f L) fl d Q := by
  obtain ⟨L₀, c, r, d', h, hr⟩ := hx
  match r, hr with
  | .ok a, hr =>
    obtain ⟨L₁, c₁, r₁, d₁, h₁, hr₁⟩ := hf a d' hr
    exact of_run (h.bind h₁) hr₁
  | .error (.representation e), hr => exact of_run h.bind_error hr

theorem map {x : Limits → Computation α} {g : α → β} {d : Data} {Q : β → Data → Prop}
    (h : Settles x fl d fun a d' => Q (g a) d') :
    Settles (fun L => g <$> x L) fl d Q := by
  simp only [map_eq_pure_bind]
  exact bind h fun a d' h => pure h

/-- Computations that agree once the allowances are large settle alike. -/
theorem congr {x y : Limits → Computation α} {d : Data} {Q : α → Data → Prop}
    (hxy : Eventually fl fun L => x L = y L) (h : Settles y fl d Q) : Settles x fl d Q := by
  obtain ⟨L₀, hxy⟩ := hxy
  obtain ⟨L₁, c, r, d', h, hr⟩ := h
  exact of_run (Run.congr (fun L hf hd => hxy L hf hd) h) hr

theorem ite {p : Prop} [Decidable p] {x y : Limits → Computation α} {d : Data}
    {Q : α → Data → Prop} (hx : p → Settles x fl d Q) (hy : ¬p → Settles y fl d Q) :
    Settles (fun L => if p then x L else y L) fl d Q := by
  by_cases hp : p
  · simpa only [hp, ite_true] using hx hp
  · simpa only [hp, ite_false] using hy hp

/-- Read the workspace when the continuation depends only on its data. -/
theorem get_bind {f : Limits → Workspace → Computation α} {g : Limits → Computation α}
    {d : Data} {Q : α → Data → Prop} (hfg : ∀ L w, data w = d → f L w = g L)
    (h : Settles g fl d Q) : Settles (fun L => get >>= f L) fl d Q := by
  obtain ⟨L₀, c, r, d', h, hr⟩ := h
  refine of_run (Run.get_bind (L₀ := L₀) (c := c) fun w hw => ?_) hr
  intro L hfl hd hfit
  simp only [hfg L w hw]
  exact h w hw L hfl hd hfit

/-- A counter update within headroom `c` that leaves the data alone. -/
theorem modify {f : Workspace → Workspace} {d : Data} {Q : PUnit → Data → Prop} (c : Cost)
    (hd : ∀ w, data w = d → data (f w) = d) (hc : ∀ w, c.Within w.statistics (f w).statistics)
    (h : Q () d) : Settles (fun _ => (modify f : Computation PUnit)) fl d Q :=
  of_run (Run.modify fun w hw => ⟨hd w hw, hc w⟩) h

/-- A `for` loop over a fixed list, with an invariant indexed by the remaining elements. -/
theorem forIn_list {γ : Type} {f : Limits → γ → β → Computation (ForInStep β)}
    (P : List γ → β → Data → Prop) {Q : β → Data → Prop} (nil : ∀ b d, P [] b d → Q b d)
    (cons : ∀ x xs b d, P (x :: xs) b d →
      Settles (fun L => f L x b) fl d fun r d' => match r with
        | .done b' => Q b' d'
        | .yield b' => P xs b' d') :
    ∀ xs b d, P xs b d → Settles (fun L => forIn xs b (f L)) fl d Q := by
  intro xs
  induction xs with
  | nil => intro b d h; simpa only [List.forIn_nil] using pure (nil b d h)
  | cons x xs ih =>
    intro b d h
    simp only [List.forIn_cons]
    refine bind (cons x xs b d h) fun r d' hr => ?_
    match r, hr with
    | .done b', hr => exact pure hr
    | .yield b', hr => exact ih b' d' hr

/-- A `for` loop over a fixed range `[start:stop]`. -/
theorem forIn_range {f : Limits → Nat → β → Computation (ForInStep β)}
    (P : List Nat → β → Data → Prop) {Q : β → Data → Prop} (start stop : Nat) {b : β} {d : Data}
    (nil : ∀ b d, P [] b d → Q b d)
    (cons : ∀ x xs b d, P (x :: xs) b d →
      Settles (fun L => f L x b) fl d fun r d' => match r with
        | .done b' => Q b' d'
        | .yield b' => P xs b' d')
    (h : P (List.range' start (stop - start)) b d) :
    Settles (fun L => forIn [start:stop] b (f L)) fl d Q := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  exact forIn_list P nil cons _ b d h

private theorem fuel_aux {f : Limits → β → Computation (ForInStep β)}
    (P : Nat → β → Data → Prop) {Q : β → Data → Prop}
    (step : ∀ k b d, P k b d →
      Settles (fun L => f L b) fl d fun r d' => match r with
        | .done b' => Q b' d'
        | .yield b' => ∃ k', k = k' + 1 ∧ P k' b' d') :
    ∀ k b d (s : Nat) (n : Limits → Nat), P k b d → Eventually fl (fun L => k < n L) →
      Settles (fun L => forIn (List.range' s (n L)) b fun _ => f L) fl d Q := by
  intro k
  induction k with
  | zero =>
    intro b d s n h hn
    refine congr (y := fun L => forIn (s :: List.range' (s + 1) (n L - 1)) b fun _ => f L)
      (hn.mono fun L _ h => ?_) ?_
    · rw [show n L = (n L - 1) + 1 by omega, List.range'_succ]; simp
    · simp only [List.forIn_cons]
      refine bind (step 0 b d h) fun r d' hr => ?_
      match r, hr with
      | .done b', hr => exact pure hr
      | .yield b', ⟨k', hk, _⟩ => omega
  | succ k ih =>
    intro b d s n h hn
    refine congr (y := fun L => forIn (s :: List.range' (s + 1) (n L - 1)) b fun _ => f L)
      (hn.mono fun L _ h => ?_) ?_
    · rw [show n L = (n L - 1) + 1 by omega, List.range'_succ]; simp
    · simp only [List.forIn_cons]
      refine bind (step (k + 1) b d h) fun r d' hr => ?_
      match r, hr with
      | .done b', hr => exact pure hr
      | .yield b', ⟨k', hk, hP⟩ =>
        cases hk
        exact ih b' d' (s + 1) (fun L => n L - 1) hP (hn.mono fun L _ h => by omega)

/-- A fuel loop `for _ in [:n L]` whose length grows with the allowances. `P k` bounds
the remaining iterations by `k`: each step either leaves the loop or yields with a
smaller bound, so once `n L` exceeds the starting bound the result no longer depends on
`n L`. -/
theorem fuel {f : Limits → β → Computation (ForInStep β)} (n : Limits → Nat)
    (P : Nat → β → Data → Prop) {Q : β → Data → Prop} {k : Nat} {b : β} {d : Data}
    (step : ∀ k b d, P k b d →
      Settles (fun L => f L b) fl d fun r d' => match r with
        | .done b' => Q b' d'
        | .yield b' => ∃ k', k = k' + 1 ∧ P k' b' d')
    (h : P k b d) (hn : Eventually fl fun L => k < n L) :
    Settles (fun L => forIn [:n L] b fun _ => f L) fl d Q := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  exact fuel_aux P step k b d 0 n h hn

/-- Large allowances: from a start workspace with data `d`, the run of `x` ends in an
allowed exit. The threshold adds the headroom to the starting counters. -/
theorem eventually {x : Limits → Computation α} {w : Workspace} {Q : α → Data → Prop}
    (h : Settles x fl (data w) Q) :
    Eventually fl fun L => Exit Q (exec (x L) w).1 (data (exec (x L) w).2) := by
  obtain ⟨L₀, c, r, d', h, hr⟩ := h
  refine ⟨sup L₀ (c.limits w.statistics), fun L hfl hd => ?_⟩
  obtain ⟨h1, h2, -⟩ := h w rfl L hfl hd.left (Cost.fits_of_dominates hd.right)
  rw [h1, h2]
  exact hr

end Settles

/-- info: 'HexGroebnerTheory.Refines.Settle.Settles.fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Settles.fuel

/-- info: 'HexGroebnerTheory.Refines.Settle.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uniform

end HexGroebnerTheory.Refines.Settle
