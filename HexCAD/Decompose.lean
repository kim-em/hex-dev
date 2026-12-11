/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.Projection
public import HexCoverings.Search

@[expose] public section

/-!
Base phase, lifting and quantifier folds of a cylindrical algebraic
decomposition.

Over a sample prefix `s` of length `k` the stack of the level-`k` projection
factors is cut at their distinct real roots `e₀ < … < e_{m-1}` over `s`.
Cell `2i` is the open sector below `eᵢ` (cell `2m` the sector above the last
root) and cell `2i + 1` is the section at `eᵢ`. Sectors are sampled at the
simplest rational in the gap, sections at the root itself. The base phase is
the stack over the empty prefix.

Truth values are folded from the full samples upwards: a cell of a bound
coordinate is true when some (`∃`) or every (`∀`) cell of its stack is. In
*partial* mode (Collins and Hong 1991) a cell whose truth value is already
fixed by the atoms of level at most its own is not lifted, and the fold
over a stack stops at the first cell that decides it. Free coordinates are
always lifted to full stacks, so that their cells can be described by sign
conditions.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-- Sorted distinct real roots of the level-`k` factors over a prefix of
length `k`. -/
def stackRoots (s : Array RAN) (ps : List (Poly N)) : Array RAN :=
  let all := ps.foldl (fun acc p => acc ++ rootsOver s p) #[]
  let sorted := all.toList.mergeSort fun a b => decide (a ≤ b)
  sorted.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]

/-- Sample of cell `i` of the stack cut at the sorted roots `es`. -/
def cellSample (es : Array RAN) (i : Nat) : RAN :=
  if i % 2 = 1 then es[i / 2]!
  else ratBetween (if i = 0 then none else es[i / 2 - 1]?) es[i / 2]?

/-- A cell of the decomposition: its index in its stack, its sample
coordinate, its truth value (for cells of bound coordinates and full
samples) and its lifted stack. A cell that was not lifted has no children. -/
inductive Tree where
  | node (index : Nat) (sample : RAN) (truth : Bool) (children : Array Tree)
  deriving Inhabited

namespace Tree

def index : Tree → Nat | .node i _ _ _ => i
def sample : Tree → RAN | .node _ s _ _ => s
def truth : Tree → Bool | .node _ _ t _ => t
def children : Tree → Array Tree | .node _ _ _ cs => cs

end Tree

/-- A free cell: a cell of the last free coordinate, with its full sample and
the truth value of the formula on it. -/
structure FreeCell where
  sample : Array RAN
  truth : Bool
  deriving Inhabited

/-- Whether to lift every cell or only the cells needed for the truth values. -/
inductive Mode where
  | full | «partial»
  deriving DecidableEq, Repr, Inhabited

/-- Resource bounds. Exhaustion is reported, never a wrong answer. -/
structure Budget where
  /-- Maximum number of cells constructed. -/
  cells : Nat := 200000
  deriving Inhabited, Repr

/-- Decomposition counters. -/
structure Stats where
  /-- Cells constructed at each level (`cells[k]` in coordinate `x_k`). -/
  cells : Array Nat := #[]
  /-- Cells whose truth value was fixed before lifting. -/
  truncated : Nat := 0
  deriving Inhabited, Repr

/-- Total number of cells constructed. -/
def Stats.total (st : Stats) : Nat := st.cells.foldl (· + ·) 0

/-- The input of a lifting run. -/
structure Problem (N : Nat) where
  /-- Number of free coordinates; coordinates `free, …, N - 1` are bound. -/
  free : Nat
  /-- Quantifier of coordinate `free + j`, outermost first. -/
  quantifiers : Array Quantifier
  matrix : QF N
  prepared : Prepared N
  projection : Projection N
  mode : Mode
  budget : Budget

abbrev LiftM := ExceptT String (StateM Stats)

def countCell (k : Nat) : LiftM Unit := do
  let st ← get
  let cells := if st.cells.size ≤ k then st.cells ++ Array.replicate (k + 1 - st.cells.size) 0
    else st.cells
  set { st with cells := cells.modify k (· + 1) }

/-- Lift over the prefix `s` of length `k`. Returns the lifted stack and the
fold of its truth values (`true` for free levels, where it is unused). -/
def liftStack (P : Problem N) : Nat → Array RAN → LiftM (Array Tree × Bool)
  | 0, _ => throw "lifting fuel exhausted"
  | fuel + 1, s => do
    let k := s.size
    let es := stackRoots s (P.projection.level k)
    let bound := k ≥ P.free
    let q := P.quantifiers.getD (k - P.free) .existsReal
    let mut out : Array Tree := #[]
    let mut acc := match q with | .existsReal => false | .forallReal => true
    for i in [0:2 * es.size + 1] do
      countCell k
      if (← get).total > P.budget.cells then throw "cell budget exhausted"
      let x := cellSample es i
      let t := s.push x
      let node ← if t.size = N then
          pure (Tree.node i x (holdsAt t P.matrix) #[])
        else
          let fixed : Option Bool :=
            if P.mode = .partial && t.size ≥ P.free then
              match evalK t P.prepared with
              | .tt _ => some true | .ff _ => some false | .unknown => none
            else none
          match fixed with
          | some b => do
            modify fun st => { st with truncated := st.truncated + 1 }
            pure (Tree.node i x b #[])
          | none => do
            let (cs, b) ← liftStack P fuel t
            pure (Tree.node i x b cs)
      out := out.push node
      if bound then
        acc := match q with
          | .existsReal => acc || node.truth
          | .forallReal => acc && node.truth
        if P.mode = .partial then
          match q, acc with
          | .existsReal, true => break
          | .forallReal, false => break
          | _, _ => pure ()
    return (out, if bound then acc else true)

/-- The cells of the last free coordinate, in stack order, with their full
samples. A formula without free coordinates has the single empty cell. -/
partial def freeCells (free : Nat) (root : Array Tree) (rootTruth : Bool) : Array FreeCell :=
  if free = 0 then #[⟨#[], rootTruth⟩] else go #[] root
where
  go (s : Array RAN) (ts : Array Tree) : Array FreeCell :=
    ts.foldl (fun acc t =>
      let s' := s.push t.sample
      if s'.size = free then acc.push ⟨s', t.truth⟩ else acc ++ go s' t.children) #[]

end Hex.CAD
