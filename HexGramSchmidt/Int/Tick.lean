/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGramSchmidt.Int.Scaled

public section

/-!
Interruptible forms of the integer Gram rows and the Schur scaled
Gram-Schmidt pass. Each `fooM` runs in a caller's monad and calls the caller's
`tick` once per Gram row and once per Schur entry, and `fooM_id` states that at
`Id` with the trivial tick and charge it is the pure `foo`. Between two ticks there
is one row of inner products or one entry of the Schur recurrence (a σ-chain of at
most `n` exact divisions). The pure definitions and their proofs are unchanged.

Before each tick the twins also call the caller's `charge w` with an estimate `w` of
the limb products of the step that follows, so that a caller whose heartbeats count
allocations can account for GMP arithmetic, which allocates almost nothing. The
estimates are documented at each twin; they are not exact counts.
-/

namespace Hex
namespace GramSchmidt.Int

variable {M : Type → Type} [Monad M]

/-- The number of 64-bit limbs of `a`, as an estimate of its multiplication cost. -/
@[inline] def limbs (a : Int) : Nat := a.natAbs.log2 / 64 + 1

/-- The largest `limbs` of an entry of row `i` of `b`. -/
def rowLimbs (b : Matrix Int n m) (i : Fin n) : Nat :=
  (b.row i).foldl (fun w a => max w (limbs a)) 1

/-- `gramRows b`, running `tick` before each row. As in `gramRowsImpl`, each row
computes the inner products on and above the diagonal, and the lower triangle is
read from the transpose. Row `i` is charged `m · L_i · Σ_{j ≥ i} L_j`, where `L_i` is
`rowLimbs b i`: an estimate of its `n - i` inner products of length `m`. -/
@[expose] def gramRowsM (tick : M Unit) (charge : Nat → M Unit) (b : Matrix Int n m) :
    M (Array (Array Int)) := do
  let L := Array.ofFn (rowLimbs b)
  let S := L.foldr (fun w acc => acc.push (w + acc.back!)) #[0] |>.reverse
  let upper ← (Array.ofFn (fun i : Fin n => i)).mapM fun i => do
    charge (m * L[i.val]! * S[i.val]!)
    tick
    pure (Array.ofFn fun j : Fin n =>
      if i.val ≤ j.val then (b.row i).dotProduct (b.row j) else 0)
  pure (Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
    if i.val ≤ j.val then upper[i.val]![j.val]! else upper[j.val]![i.val]!)

theorem gramRowsM_id (b : Matrix Int n m) :
    Id.run (gramRowsM (pure ()) (fun _ => pure ()) b) = gramRows b := by
  rw [gramRows_eq_impl]
  have h : Id.run (gramRowsM (pure ()) (fun _ => pure ()) b) =
      let upper := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
        if i.val ≤ j.val then (b.row i).dotProduct (b.row j) else 0
      Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
        if i.val ≤ j.val then upper[i.val]![j.val]! else upper[j.val]![i.val]! := by
    simp only [gramRowsM, bind_pure_comp, map_pure, Array.mapM_pure, Array.map_ofFn,
      Id.run_pure, Function.comp_def]
  rw [h]
  apply Array.ext
  · simp [gramRowsImpl]
  · intro i hi href
    apply Array.ext
    · simp [gramRowsImpl]
    · intro j hj hrefj
      simp [gramRowsImpl, getElem!_pos]

/-- The largest `limbs` of an operand of the Schur entry `(i, j)`: the Gram entry
`gram[i][j]` and, for `p < j`, the entries `rows[i][p]`, `rows[j][p]` and `rows[p][p]`. -/
def schurLimbs (rows gram : Array (Array Int)) (i j : Nat) : Nat :=
  (List.range j).foldl (fun w p => max w (max (limbs (getArrayEntry rows i p))
    (max (limbs (getArrayEntry rows j p)) (limbs (getArrayEntry rows p p)))))
    (limbs (getArrayEntry gram i j))

/-- `scaledCoeffRowsSchur b`, running `tick` before each Gram row and before each
entry of the Schur recurrence. Entry `(i, j)` is charged `3 · (j + 1) · D²`, where `D` is
`schurLimbs rows gram i j`: an estimate of its `2j` products and `j - 1` exact divisions
of numbers of about `D` limbs. -/
@[expose] def scaledCoeffRowsSchurM (tick : M Unit) (charge : Nat → M Unit)
    (b : Matrix Int n m) : M (Array (Array Int)) := do
  let gram ← gramRowsM tick charge b
  let mut rows := zeroRows n
  for i in [0:n] do
    for j in [0:i + 1] do
      let D := schurLimbs rows gram i j
      charge (3 * (j + 1) * D * D)
      tick
      rows := setArrayEntry rows i j (schurScaledCoeffEntry rows gram i j)
  return rows

theorem scaledCoeffRowsSchurM_id (b : Matrix Int n m) :
    Id.run (scaledCoeffRowsSchurM (pure ()) (fun _ => pure ()) b) =
      scaledCoeffRowsSchur b := by
  have h := gramRowsM_id b
  simp only [Id.run] at h
  simp only [scaledCoeffRowsSchurM, scaledCoeffRowsSchur, Id.run, bind_pure_comp, h]
  rfl

/-- `data b`, through `scaledCoeffRowsSchurM`. -/
@[expose] def dataM (tick : M Unit) (charge : Nat → M Unit) (b : Matrix Int n m) :
    M (Data n) := do
  let rows ← scaledCoeffRowsSchurM tick charge b
  pure { d := gramDetVecFromScaledCoeffRows rows
         ν := rowsToMatrix rows n }

theorem dataM_id (b : Matrix Int n m) :
    Id.run (dataM (pure ()) (fun _ => pure ()) b) = data b := by
  have h := scaledCoeffRowsSchurM_id b
  simp only [Id.run] at h
  simp only [dataM, data, Id.run, bind_pure_comp, h]
  rfl

/-- `gramDetVec b`, through `dataM`. -/
@[expose] def gramDetVecM (tick : M Unit) (charge : Nat → M Unit) (b : Matrix Int n m) :
    M (Vector Nat (n + 1)) :=
  Data.d <$> dataM tick charge b

theorem gramDetVecM_id (b : Matrix Int n m) :
    Id.run (gramDetVecM (pure ()) (fun _ => pure ()) b) = gramDetVec b := by
  have h := dataM_id b
  simp only [Id.run] at h
  simp only [gramDetVecM, gramDetVec, Id.run, h]
  rfl

end GramSchmidt.Int
end Hex
