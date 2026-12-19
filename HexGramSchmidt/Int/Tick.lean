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
`Id` with the trivial tick it is the pure `foo`. Between two ticks there is one
row of inner products or one entry of the Schur recurrence (a σ-chain of at
most `n` exact divisions). The pure definitions and their proofs are
unchanged.
-/

namespace Hex
namespace GramSchmidt.Int

variable {M : Type → Type} [Monad M]

/-- `gramRows b`, running `tick` before each row. As in `gramRowsImpl`, each row
computes the inner products on and above the diagonal, and the lower triangle is
read from the transpose. -/
@[expose] def gramRowsM (tick : M Unit) (b : Matrix Int n m) : M (Array (Array Int)) := do
  let upper ← (Array.ofFn (fun i : Fin n => i)).mapM fun i => do
    tick
    pure (Array.ofFn fun j : Fin n =>
      if i.val ≤ j.val then (b.row i).dotProduct (b.row j) else 0)
  pure (Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
    if i.val ≤ j.val then upper[i.val]![j.val]! else upper[j.val]![i.val]!)

theorem gramRowsM_id (b : Matrix Int n m) :
    Id.run (gramRowsM (pure ()) b) = gramRows b := by
  rw [gramRows_eq_impl]
  have h : Id.run (gramRowsM (pure ()) b) =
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

/-- `scaledCoeffRowsSchur b`, running `tick` before each Gram row and before each
entry of the Schur recurrence. -/
@[expose] def scaledCoeffRowsSchurM (tick : M Unit) (b : Matrix Int n m) :
    M (Array (Array Int)) := do
  let gram ← gramRowsM tick b
  let mut rows := zeroRows n
  for i in [0:n] do
    for j in [0:i + 1] do
      tick
      rows := setArrayEntry rows i j (schurScaledCoeffEntry rows gram i j)
  return rows

theorem scaledCoeffRowsSchurM_id (b : Matrix Int n m) :
    Id.run (scaledCoeffRowsSchurM (pure ()) b) = scaledCoeffRowsSchur b := by
  have h := gramRowsM_id b
  simp only [Id.run] at h
  simp only [scaledCoeffRowsSchurM, scaledCoeffRowsSchur, Id.run, bind_pure_comp, h]
  rfl

/-- `data b`, through `scaledCoeffRowsSchurM`. -/
@[expose] def dataM (tick : M Unit) (b : Matrix Int n m) : M (Data n) := do
  let rows ← scaledCoeffRowsSchurM tick b
  pure { d := gramDetVecFromScaledCoeffRows rows
         ν := rowsToMatrix rows n }

theorem dataM_id (b : Matrix Int n m) : Id.run (dataM (pure ()) b) = data b := by
  have h := scaledCoeffRowsSchurM_id b
  simp only [Id.run] at h
  simp only [dataM, data, Id.run, bind_pure_comp, h]
  rfl

/-- `gramDetVec b`, through `dataM`. -/
@[expose] def gramDetVecM (tick : M Unit) (b : Matrix Int n m) : M (Vector Nat (n + 1)) :=
  Data.d <$> dataM tick b

theorem gramDetVecM_id (b : Matrix Int n m) :
    Id.run (gramDetVecM (pure ()) b) = gramDetVec b := by
  have h := dataM_id b
  simp only [Id.run] at h
  simp only [gramDetVecM, gramDetVec, Id.run, h]
  rfl

end GramSchmidt.Int
end Hex
