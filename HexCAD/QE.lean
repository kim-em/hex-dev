/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.Solution
public import HexRealFormula.Prenex

@[expose] public section

/-!
Quantifier elimination and decomposition entry points.

`qe φ` eliminates the quantifiers of a prenex formula `φ : Prenex n`, whose binders are the
coordinates `n, n + 1, …` in prefix order. It projects the matrix polynomials with Collins'
operator, lifts a (partial) decomposition, folds the quantifiers, and describes the true free cells
by sign conditions on the projection factors of the free levels. If the plain projection is not
projection-definable, it retries with the augmented projection when augmentation is enabled and
there are free coordinates. Under McCallum's or Lazard's operator, an attempt whose projection
levels are not squarefree bases, or (McCallum) that meets a nullified factor, is rerun with Collins'
at the same augmentation; and when the requested operator's attempts give no definable answer, the
Collins variants not yet tried are run in turn, plain before augmented, until one gives a definable
answer: factors nullified over a free cell can hide signatures that Collins' larger projection
separates. `decompose` uses Collins' operator.

`decompose ps` builds the full sign-invariant decomposition of `ℝᴺ` for a
family, for exploration of semialgebraic sets.

Everything here is untrusted producer code.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

/-- Options of a run. -/
structure Options where
  /-- Whether to lift every cell or only those needed for the truth values. -/
  mode : Mode := .partial
  /-- Retry with the augmented projection when the plain projection is not
  projection-definable. -/
  augment : Bool := true
  /-- Projection operator. When McCallum's or Lazard's operator does not
  apply, the run falls back to Collins'. -/
  operator : Operator := .collins
  /-- The producer's primitivity check of McCallum and Lazard projected levels (`primCertM` in
  `Projection.build`): with `some d`, refuse a level whose members it cannot certify with this
  bound on the coefficient degrees it expands. Certificate replay applies its own checks and
  fixed bound. -/
  certified : Option Nat := none
  /-- The limit of the projection guard on the dense coefficients of each raw projection
  polynomial (`projectionName`, `Projection.buildFromM`), and of each projection member that
  certificate export recomputes (`Cert.proveM`). -/
  projectionSize : Nat := projectionLimit
  /-- How to raise `projectionSize`, quoted in the decline. -/
  projectionRemedy : String := "a larger `Options.projectionSize` raises it"
  deriving Inhabited

/-- A quantifier-free equivalent with the data of the run that produced it. -/
structure Result (n : Nat) where
  /-- The quantifier-free equivalent, over the free coordinates. -/
  formula : QF n
  /-- Number of projection factors at each level, lowest level first. -/
  projection : List Nat
  /-- The decomposition counters of the run. -/
  stats : Stats
  /-- The number of free cells: those of the last free coordinate, or the single empty cell
  when there are no free coordinates. -/
  freeCells : Nat
  /-- Whether the successful attempt used the augmented projection. -/
  augmented : Bool
  /-- The operator of the projection that produced the answer. -/
  operator : Operator

/-- A result with the lifting problem and decomposition that produced it,
for certificate export. -/
structure Run (n : Nat) where
  /-- The answer and data of the run. -/
  result : Result n
  /-- Number of coordinates of the matrix. -/
  arity : Nat
  /-- The lifting problem the run solved. -/
  problem : Problem arity
  /-- The cells of the decomposition, from the base phase up. -/
  tree : Array Tree
  /-- The free cells (`freeCells`): those of the last free coordinate, or the single empty cell
  when there are no free coordinates. -/
  cells : Array FreeCell

/-- Read a polynomial of level at most `n` in the first `n` coordinates. -/
def lower {N : Nat} (n : Nat) (p : Poly N) : Poly n :=
  MvPoly.ofTerms (p.termsList.map fun (m, c) =>
    (Vector.ofFn fun i : Fin n => m.toArray.getD i.val 0, c))

/-- Lift a problem from the empty prefix, running `tick` before each cell.
The space `ℝ⁰` is the single point `#[]`, at which the matrix is evaluated
directly. -/
def runLiftM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) {N : Nat} (P : Problem N) :
    ExceptT String m (Array Tree × Bool × Stats) := do
  if N = 0 then return (#[], holdsAt #[] P.matrix, {}) else
  match ← (liftStack tick P (N + 1) #[] #[]).run.run {} with
  | (.ok (ts, b), st) => return (ts, b, st)
  | (.error e, _) => throw e

/-- `runLiftM` without interruption points. -/
def runLift {N : Nat} (P : Problem N) : Except String (Array Tree × Bool × Stats) :=
  Id.run (runLiftM (pure ()) P).run

/-- Quantifier elimination for the matrix `matrix` whose first `n`
coordinates are free and whose remaining coordinates are bound by `qs`,
keeping the decomposition of the run, and running `tick` through projection
and lifting. -/
def qeRunM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit) {N : Nat} (n : Nat)
    (qs : Array Quantifier) (matrix : QF N) (opts : Options := {}) :
    ExceptT String m (Run n) := do
  unless n + qs.size = N do throw "the quantifier prefix does not match the matrix arity"
  -- Every attempt projects the same input, so its factor set is computed once.
  let fs ← (factorSetM tick matrix.polys : m _)
  -- The attempts run with the exact-evaluation preparation of the matrix as state: the first
  -- attempt that needs it makes it, later ones reuse it, and an attempt that throws (a refused
  -- operator) keeps it, as the state is below the exceptions.
  let attemptWith (augment : Nat) (op : Operator) :
      ExceptT String (StateT (Option (Prepared N)) m) (Option (Run n)) := do
    let proj ← MonadExcept.ofExcept
      (← (Projection.buildFromM tick fs augment op opts.certified opts.projectionSize
        opts.projectionRemedy).run)
    let factored ← (Matrix.ofQFM tick proj matrix).run
    -- The exact-evaluation fallback is needed only without a factored matrix. The attempt that
    -- first needs it prepares it here, under `tick`, rather than in a pure thunk forced during
    -- lifting; a later attempt reuses that preparation.
    let prepared : Thunk (Prepared N) ← match factored, ← get with
      | some _, _ => pure (Thunk.mk fun _ => prepare matrix)
      | none, some q => pure (.pure q)
      | none, none => do
        let q ← (prepareM tick matrix : m _)
        set (some q)
        pure (.pure q)
    let P : Problem N :=
      { free := n, quantifiers := qs, matrix := matrix, factored
        prepared
        projection := proj, mode := opts.mode }
    let (root, truth, st) ← MonadExcept.ofExcept (← (runLiftM tick P).run)
    tick
    let cells ← freeCellsM tick n root truth
    let factors := (proj.below n).toArray
    let rows := cells.map fun c => (c.signature, c.truth)
    match ← (solutionM tick (factors.map (lower n)) rows : m _) with
    | none => return none
    | some ψ =>
      -- Re-evaluate the answer at every free sample.
      for c in cells do
        tick
        unless (← holdsAtM tick c.sample ψ) == c.truth do
          throw "internal error: solution formula disagrees at a free sample"
      return some
        { result :=
            { formula := ψ, projection := proj.sizes, stats := st
              freeCells := cells.size, augmented := decide (augment > 0)
              operator := proj.operator }
          arity := N, problem := P, tree := root, cells }
  -- An attempt under `op`, and the operator that ran: a refused McCallum or Lazard attempt is
  -- rerun under Collins' at the same augmentation.
  let attempt (op : Operator) (augment : Nat) :
      ExceptT String (StateT (Option (Prepared N)) m) (Option (Run n) × Operator) := do
    tryCatch (return (← attemptWith augment op, op)) fun e =>
      if e == operatorRefused then return (← attemptWith augment .collins, .collins) else throw e
  let augments := if !opts.augment || n = 0 then [0] else [0, n]
  let attempts : ExceptT String (StateT (Option (Prepared N)) m) (Run n) := do
    -- Augmentations at which Collins' operator has already run without a definable answer.
    let mut tried : List Nat := []
    for augment in augments do
      let (r, op) ← attempt opts.operator augment
      if let some r := r then return r
      if op = .collins then tried := augment :: tried
    -- Nullified factors at free levels can hide signatures that Collins'
    -- larger projection separates.
    for augment in augments do
      unless tried.contains augment do
        if let some r ← attemptWith augment .collins then return r
    throw (if !opts.augment || n = 0 then "not projection-definable"
      else "not projection-definable after augmentation")
  ExceptT.mk (attempts.run.run' none)

/-- `qeRunM` without interruption points. -/
def qeRun {N : Nat} (n : Nat) (qs : Array Quantifier) (matrix : QF N)
    (opts : Options := {}) : Except String (Run n) :=
  Id.run (qeRunM (pure ()) n qs matrix opts).run

/-- `qeRunM` in `EIO ε`, compiled in this library. A caller in a library that is not
precompiled, such as the `cad` tactic, calls this rather than `qeRunM` at its own monad: the
compiler would specialize `qeRunM` to that monad in the caller's module, and the elimination
would then run in the interpreter. -/
@[noinline] def qeRunEIO {ε : Type} (tick : EIO ε Unit) {N : Nat} (n : Nat)
    (qs : Array Quantifier) (matrix : QF N) (opts : Options := {}) :
    EIO ε (Except String (Run n)) :=
  (qeRunM tick n qs matrix opts).run

/-- Quantifier elimination for the matrix `matrix` whose first `n`
coordinates are free and whose remaining coordinates are bound by `qs`. -/
def qeCore {N : Nat} (n : Nat) (qs : Array Quantifier) (matrix : QF N)
    (opts : Options := {}) : Except String (Result n) :=
  (qeRun n qs matrix opts).map (·.result)

/-- A quantifier-free formula equivalent to a prenex formula over `ℝ`. -/
def qe {n : Nat} (φ : Prenex n) (opts : Options := {}) : Except String (Result n) :=
  let v := φ.toView
  qeCore n v.prefix.toArray v.matrix opts

/-- The truth value of a sentence. -/
def truthValue (φ : Sentence) (opts : Options := {}) : Except String Bool := do
  match (← qe φ opts).formula with
  | .tt => return true
  | .ff => return false
  | _ => throw "internal error: sentence without a constant answer"

/-- A full sign-invariant decomposition of `ℝᴺ` for a family. -/
structure Decomposition (N : Nat) where
  /-- The projection factors the decomposition is sign-invariant for. -/
  projection : Projection N
  /-- The cells of the first coordinate with their descendants; empty for `N = 0`. -/
  cells : Array Tree
  /-- The decomposition counters. -/
  stats : Stats

/-- Lift the full decomposition of `ℝᴺ` for a projection set. -/
def decomposeWith {N : Nat} (proj : Projection N) : Except String (Decomposition N) := do
  let P : Problem N :=
    { free := N, quantifiers := #[], matrix := .tt, factored := some .tt, prepared := .pure .tt
      projection := proj, mode := .full }
  let (cells, _, stats) ← runLift P
  return { projection := proj, cells, stats }

/-- Build the full Collins decomposition of `ℝᴺ` sign-invariant for `ps`. -/
def decompose {N : Nat} (ps : List (Poly N)) : Except String (Decomposition N) := do
  let proj ← Projection.build ps
  decomposeWith proj

/-- Full samples of the top-dimensional and lower-dimensional cells of `ℝᴺ`. -/
def Decomposition.samples {N : Nat} (D : Decomposition N) : Array (Array RAN) :=
  (freeCells N D.cells true).map (·.sample)

end Hex.CAD
