/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Scale

@[expose] public section

/-! Stability of a bounded computation under large allowances.

A workspace splits into *values* (`values`: the monomial arena without its
cumulative `work` copy, and the support scratch) and *counters* (its
`Statistics`). A requirement `Need` is shaped like `Limits`: its counter fields
(`work`, `packedBytes`, `pairs`, `rounds`, `matrixEntries`, `matrixRows`) are
amounts still to be spent, and its structural fields (`monomials`, `basis`,
`variables`, `batchSize`, `threads`) are lower bounds on the limits themselves.
`Fits L s c` says the allowances `L` cover the counters of `s` plus `c`; the
packed packedUsage of a workspace is `allocatedBytes + table.bytes`, as in
`Computation.allocate`.

`Stable f P x Q`: the requirement and the outcome of `x` are chosen from the
projected input (and the flags `f`) before quantifying over the workspaces with
that projection; for each such workspace satisfying `P` and all allowances `L`
with flags `f` that fit the requirement, `x L` returns that outcome (a result
with fixed output values and postcondition `Q`, or a hard representation cap);
on success its counters grow by at most the requirement.

A result that depends on a numeric allowance itself (for example
`Symbolic.matrixLimits`, which passes the remaining work, or the
`Candidate.batchSize` copied by `decode`) is not stable on its own: such a step
must be grouped with the code that consumes it into one stable block.
`ample f s c` is a concrete allowance with flags `f` fitting `c` at `s`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- The value part of a workspace: the monomial arena and the support scratch.
The arena's `work` field is a copy of the work counter and is projected out;
the remaining part is the `Statistics` counters. -/
structure Values where
  table : MonomialTable
  support : SupportWorkspace

/-- The values of a workspace. -/
def values (s : Workspace) : Values := ⟨{ s.table with work := 0 }, s.support⟩

/-- A `Limits`-shaped requirement. Counter fields are amounts to be spent on
top of the current counters; structural fields bound the limits directly. -/
structure Need where
  work : Nat := 0
  packedBytes : Nat := 0
  monomials : Nat := 0
  pairs : Nat := 0
  rounds : Nat := 0
  matrixEntries : Nat := 0
  matrixRows : Nat := 0
  basis : Nat := 0
  «variables» : Nat := 0
  batchSize : Nat := 0
  threads : Nat := 0

namespace Need

/-- Sequential composition: counter amounts add, structural bounds take the
maximum. -/
instance : Add Need where
  add c d := {
    work := c.work + d.work
    packedBytes := c.packedBytes + d.packedBytes
    monomials := max c.monomials d.monomials
    pairs := c.pairs + d.pairs
    rounds := c.rounds + d.rounds
    matrixEntries := c.matrixEntries + d.matrixEntries
    matrixRows := c.matrixRows + d.matrixRows
    basis := max c.basis d.basis
    «variables» := max c.variables d.variables
    batchSize := max c.batchSize d.batchSize
    threads := max c.threads d.threads }

/-- Componentwise maximum. -/
instance : Max Need where
  max c d := {
    work := max c.work d.work
    packedBytes := max c.packedBytes d.packedBytes
    monomials := max c.monomials d.monomials
    pairs := max c.pairs d.pairs
    rounds := max c.rounds d.rounds
    matrixEntries := max c.matrixEntries d.matrixEntries
    matrixRows := max c.matrixRows d.matrixRows
    basis := max c.basis d.basis
    «variables» := max c.variables d.variables
    batchSize := max c.batchSize d.batchSize
    threads := max c.threads d.threads }

@[simp] theorem add_work (c d : Need) : (c + d).work = c.work + d.work := rfl
@[simp] theorem add_packedBytes (c d : Need) : (c + d).packedBytes = c.packedBytes + d.packedBytes := rfl
@[simp] theorem add_monomials (c d : Need) : (c + d).monomials = max c.monomials d.monomials := rfl
@[simp] theorem add_pairs (c d : Need) : (c + d).pairs = c.pairs + d.pairs := rfl
@[simp] theorem add_rounds (c d : Need) : (c + d).rounds = c.rounds + d.rounds := rfl
@[simp] theorem add_matrixEntries (c d : Need) : (c + d).matrixEntries = c.matrixEntries + d.matrixEntries := rfl
@[simp] theorem add_matrixRows (c d : Need) : (c + d).matrixRows = c.matrixRows + d.matrixRows := rfl
@[simp] theorem add_basis (c d : Need) : (c + d).basis = max c.basis d.basis := rfl
@[simp] theorem add_variables (c d : Need) : (c + d).variables = max c.variables d.variables := rfl
@[simp] theorem add_batchSize (c d : Need) : (c + d).batchSize = max c.batchSize d.batchSize := rfl
@[simp] theorem add_threads (c d : Need) : (c + d).threads = max c.threads d.threads := rfl
@[simp] theorem max_work (c d : Need) : (max c d).work = max c.work d.work := rfl
@[simp] theorem max_packedBytes (c d : Need) : (max c d).packedBytes = max c.packedBytes d.packedBytes := rfl
@[simp] theorem max_monomials (c d : Need) : (max c d).monomials = max c.monomials d.monomials := rfl
@[simp] theorem max_pairs (c d : Need) : (max c d).pairs = max c.pairs d.pairs := rfl
@[simp] theorem max_rounds (c d : Need) : (max c d).rounds = max c.rounds d.rounds := rfl
@[simp] theorem max_matrixEntries (c d : Need) : (max c d).matrixEntries = max c.matrixEntries d.matrixEntries := rfl
@[simp] theorem max_matrixRows (c d : Need) : (max c d).matrixRows = max c.matrixRows d.matrixRows := rfl
@[simp] theorem max_basis (c d : Need) : (max c d).basis = max c.basis d.basis := rfl
@[simp] theorem max_variables (c d : Need) : (max c d).variables = max c.variables d.variables := rfl
@[simp] theorem max_batchSize (c d : Need) : (max c d).batchSize = max c.batchSize d.batchSize := rfl
@[simp] theorem max_threads (c d : Need) : (max c d).threads = max c.threads d.threads := rfl

/-- Componentwise order. -/
structure Le (c d : Need) : Prop where
  work : c.work ≤ d.work
  packedBytes : c.packedBytes ≤ d.packedBytes
  monomials : c.monomials ≤ d.monomials
  pairs : c.pairs ≤ d.pairs
  rounds : c.rounds ≤ d.rounds
  matrixEntries : c.matrixEntries ≤ d.matrixEntries
  matrixRows : c.matrixRows ≤ d.matrixRows
  basis : c.basis ≤ d.basis
  «variables» : c.variables ≤ d.variables
  batchSize : c.batchSize ≤ d.batchSize
  threads : c.threads ≤ d.threads

instance : LE Need := ⟨Le⟩

theorem le_refl (c : Need) : c ≤ c := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
  le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem le_trans {c d e : Need} (h : c ≤ d) (h' : d ≤ e) : c ≤ e :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5,
    h.6.trans h'.6, h.7.trans h'.7, h.8.trans h'.8, h.9.trans h'.9, h.10.trans h'.10,
    h.11.trans h'.11⟩

theorem le_add_left (c d : Need) : c ≤ c + d := by
  constructor <;> simp

theorem le_add_right (c d : Need) : d ≤ c + d := by
  constructor <;> simp

theorem le_max_left (c d : Need) : c ≤ max c d := by
  constructor <;> simp

theorem le_max_right (c d : Need) : d ≤ max c d := by
  constructor <;> simp

end Need

/-- The flags of `Limits` that a computation may branch on freely: the
scheduling, the route and every Boolean switch. The numeric allowances are
handled by `Need` instead; `batchProbe` matters only while `batchSize` does not
cover the heap, so no requirement mentions it. -/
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
  certifiedExit : Bool
  deriving DecidableEq

/-- The flags of a `Limits`. -/
def flags (L : Limits) : Flags :=
  ⟨L.scheduling, L.route, L.nativeRows, L.densePivots, L.binaryPivots, L.delayedReduction,
    L.nativeMonomials, L.gebauerMoller, L.batchInterreduce, L.certifiedExit⟩

/-- Packed packedUsage of a workspace, as checked by `Computation.allocate`. -/
def packedUsage (s : Workspace) : Nat := s.statistics.allocatedBytes + s.table.bytes

/-- The allowances `L` cover the counters of `s` plus the amounts of `c`, and
the structural bounds of `c`. -/
structure Fits (L : Limits) (s : Workspace) (c : Need) : Prop where
  work : s.statistics.work + c.work ≤ L.work
  packedBytes : packedUsage s + c.packedBytes ≤ L.packedBytes
  monomials : c.monomials ≤ L.monomials
  pairs : s.statistics.pairs + c.pairs ≤ L.pairs
  rounds : s.statistics.rounds + c.rounds ≤ L.rounds
  matrixEntries : s.statistics.matrixEntries + c.matrixEntries ≤ L.matrixEntries
  matrixRows : s.statistics.matrixRows + c.matrixRows ≤ L.matrixRows
  basis : c.basis ≤ L.basis
  «variables» : c.variables ≤ L.variables
  batchSize : c.batchSize ≤ L.batchSize
  threads : c.threads ≤ L.threads

/-- The counters of `s'` exceed those of `s` by at most the amounts of `c`. -/
structure Within (s s' : Workspace) (c : Need) : Prop where
  work : s'.statistics.work ≤ s.statistics.work + c.work
  packedBytes : packedUsage s' ≤ packedUsage s + c.packedBytes
  pairs : s'.statistics.pairs ≤ s.statistics.pairs + c.pairs
  rounds : s'.statistics.rounds ≤ s.statistics.rounds + c.rounds
  matrixEntries : s'.statistics.matrixEntries ≤ s.statistics.matrixEntries + c.matrixEntries
  matrixRows : s'.statistics.matrixRows ≤ s.statistics.matrixRows + c.matrixRows

/-- Allowances with flags `f` that fit `c` at `s` exactly. -/
def ample (f : Flags) (s : Workspace) (c : Need) : Limits where
  work := s.statistics.work + c.work
  packedBytes := packedUsage s + c.packedBytes
  monomials := c.monomials
  pairs := s.statistics.pairs + c.pairs
  rounds := s.statistics.rounds + c.rounds
  matrixEntries := s.statistics.matrixEntries + c.matrixEntries
  matrixRows := s.statistics.matrixRows + c.matrixRows
  basis := c.basis
  «variables» := c.variables
  batchSize := c.batchSize
  threads := c.threads
  scheduling := f.scheduling
  route := f.route
  nativeRows := f.nativeRows
  densePivots := f.densePivots
  binaryPivots := f.binaryPivots
  delayedReduction := f.delayedReduction
  nativeMonomials := f.nativeMonomials
  gebauerMoller := f.gebauerMoller
  batchInterreduce := f.batchInterreduce
  certifiedExit := f.certifiedExit

theorem flags_ample (f : Flags) (s : Workspace) (c : Need) : flags (ample f s c) = f := rfl

theorem fits_ample (f : Flags) (s : Workspace) (c : Need) : Fits (ample f s c) s c :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Hard representation caps, which no allowance raises: identifiers and
monomial counts below `2^32`, exponents at most `2^32 − 1`, total degree below
`2^64`, and allocations below `USize.size` (the meaning of `HardCap` in
`Refines.Statement`). This is a test of the error tag: `.index` is also the
tag of internal index failures, which `Settled` accepts as well. -/
def Cap : ComputeError → Prop
  | .representation .index | .representation .exponent | .representation .degree
  | .representation .address => True
  | _ => False

/-- A run from `s` matches the predicted outcome within requirement `c`: a
result with the predicted output values, counters within `c` and
postcondition `Q`, or the predicted hard cap. -/
def Returns {α : Type} (s : Workspace) (c : Need) (Q : α → Workspace → Prop) :
    Except ComputeError (α × Values) → Except ComputeError α × Workspace → Prop
  | .ok (a, v), r => r.1 = .ok a ∧ values r.2 = v ∧ Within s r.2 c ∧ Q a r.2
  | .error e, r => r.1 = .error e ∧ Cap e

/-- **Stability.** For every projected input `v` there are a requirement `c`
and an outcome `out`, neither depending on the allowances, such that every run
of `x L` from a workspace with values `v` satisfying `P`, under allowances `L`
with flags `f` that fit `c`, returns `out` within `c` (`Returns`). -/
def Stable {α : Type} (f : Flags) (P : Workspace → Prop) (x : Limits → Computation α)
    (Q : α → Workspace → Prop) : Prop :=
  ∀ v : Values, ∃ (c : Need) (out : Except ComputeError (α × Values)),
    ∀ s, values s = v → P s → ∀ L, flags L = f → Fits L s c → Returns s c Q out ((x L).run s)

namespace Fits

variable {L : Limits} {s s' : Workspace} {c d : Need}

theorem mono (h : Fits L s d) (hc : c ≤ d) : Fits L s c where
  work := by have := h.work; have := hc.work; omega
  packedBytes := by have := h.packedBytes; have := hc.packedBytes; omega
  monomials := hc.monomials.trans h.monomials
  pairs := by have := h.pairs; have := hc.pairs; omega
  rounds := by have := h.rounds; have := hc.rounds; omega
  matrixEntries := by have := h.matrixEntries; have := hc.matrixEntries; omega
  matrixRows := by have := h.matrixRows; have := hc.matrixRows; omega
  basis := hc.basis.trans h.basis
  «variables» := hc.variables.trans h.variables
  batchSize := hc.batchSize.trans h.batchSize
  threads := hc.threads.trans h.threads

/-- What remains of a fitting sequential requirement after the first part has
been spent. -/
theorem rest (h : Fits L s (c + d)) (hw : Within s s' c) : Fits L s' d where
  work := by have := h.work; have := hw.work; rw [Need.add_work] at *; omega
  packedBytes := by have := h.packedBytes; have := hw.packedBytes; rw [Need.add_packedBytes] at *; omega
  monomials := by have := h.monomials; rw [Need.add_monomials] at this; omega
  pairs := by have := h.pairs; have := hw.pairs; rw [Need.add_pairs] at *; omega
  rounds := by have := h.rounds; have := hw.rounds; rw [Need.add_rounds] at *; omega
  matrixEntries := by have := h.matrixEntries; have := hw.matrixEntries; rw [Need.add_matrixEntries] at *; omega
  matrixRows := by have := h.matrixRows; have := hw.matrixRows; rw [Need.add_matrixRows] at *; omega
  basis := by have := h.basis; rw [Need.add_basis] at this; omega
  «variables» := by have := h.variables; rw [Need.add_variables] at this; omega
  batchSize := by have := h.batchSize; rw [Need.add_batchSize] at this; omega
  threads := by have := h.threads; rw [Need.add_threads] at this; omega

end Fits

namespace Within

variable {s s' s'' : Workspace} {c d : Need}

theorem refl (s : Workspace) (c : Need) : Within s s c :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem mono (h : Within s s' c) (hc : c ≤ d) : Within s s' d :=
  ⟨by have := h.1; have := hc.work; omega, by have := h.2; have := hc.packedBytes; omega,
    by have := h.3; have := hc.pairs; omega, by have := h.4; have := hc.rounds; omega,
    by have := h.5; have := hc.matrixEntries; omega, by have := h.6; have := hc.matrixRows; omega⟩

theorem trans (h : Within s s' c) (h' : Within s' s'' d) : Within s s'' (c + d) := by
  have := h.1; have := h.2; have := h.3; have := h.4; have := h.5; have := h.6
  have := h'.1; have := h'.2; have := h'.3; have := h'.4; have := h'.5; have := h'.6
  constructor <;>
    simp only [Need.add_work, Need.add_packedBytes, Need.add_pairs, Need.add_rounds,
      Need.add_matrixEntries, Need.add_matrixRows] <;> omega

end Within

theorem Returns.mono {α : Type} {s : Workspace} {c d : Need} {Q : α → Workspace → Prop}
    {out : Except ComputeError (α × Values)} {r : Except ComputeError α × Workspace}
    (h : Returns s c Q out r) (hc : c ≤ d) : Returns s d Q out r := by
  rcases out with e | ⟨a, v⟩
  · exact h
  · exact ⟨h.1, h.2.1, h.2.2.1.mono hc, h.2.2.2⟩

theorem Returns.post {α : Type} {s : Workspace} {c : Need} {Q Q' : α → Workspace → Prop}
    {out : Except ComputeError (α × Values)} {r : Except ComputeError α × Workspace}
    (h : Returns s c Q out r) (hQ : ∀ a s, Q a s → Q' a s) : Returns s c Q' out r := by
  rcases out with e | ⟨a, v⟩
  · exact h
  · exact ⟨h.1, h.2.1, h.2.2.1, hQ _ _ h.2.2.2⟩

/-- The run of a bind in the computation monad. -/
theorem run_bind {α β : Type} (x : Computation α) (g : α → Computation β) (s : Workspace) :
    (x >>= g).run s = match x.run s with
      | (.ok a, s') => (g a).run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases x s with ⟨_ | a, s'⟩ <;> rfl

end HexGroebnerTheory.Refines.Settle
