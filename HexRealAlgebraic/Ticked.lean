/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraic.Roots
public import HexNumberField.Ticked
public import HexNumberField.TickedLazy

public section

/-!
Ticked twins in real algebraic arithmetic: `ZPoly.realAlgebraicRootsM`, which runs
`ZPoly.algebraicRootsM?` and then the reality filter between two ticks and the final sort whole
after the last tick; and
canonical addition, multiplication and natural powers of real algebraic numbers, through
`AlgebraicNumber.addM`, `AlgebraicNumber.mulM` and `AlgebraicNumber.natPowM`, whose reality checks
run whole after them. For `n ≥ 2`, `AlgebraicNumber.natPowM` converts `x^n mod p` whole after a
tick, with repeated squaring through `mulM` as the fallback; exponents 0 and 1 return `1` and the
base without a tick.
-/

namespace Hex

namespace ZPoly

variable {m : Type → Type} [Monad m]

/-- `realAlgebraicRoots` through `algebraicRootsM?`. -/
@[expose] def realAlgebraicRootsM (tick : m Unit) (p : ZPoly) :
    m {r : Array RealAlgebraicNumber // r = p.realAlgebraicRoots} := do
  let r ← algebraicRootsM? tick p
  tick
  let real := (r.1.getD (Hex.panicWith #[] "ZPoly.algebraicRoots: certification failed")).filterMap
    RealAlgebraicNumber.ofAlgebraic?
  tick
  pure ⟨(real.toList.mergeSort fun a b => decide (a ≤ b)).toArray, by
    simp only [real, r.2]; rw [realAlgebraicRoots, algebraicRoots]⟩

end ZPoly

namespace AlgebraicNumber

variable {m : Type → Type} [Monad m]

/-- `natPowSq` by the same repeated squaring, through `mulM`. -/
@[expose] def natPowSqM (tick : m Unit) (a : AlgebraicNumber) : Nat → m AlgebraicNumber
  | 0 => pure 1
  | n + 1 => do
      let q ← natPowSqM tick a ((n + 1) / 2)
      let q2 ← mulM tick q q
      if (n + 1) % 2 = 0 then pure q2 else mulM tick q2 a
termination_by n => n
decreasing_by omega

/-- At `tick = pure ()` in `Id`, `natPowSqM` is `natPowSq`. -/
theorem natPowSqM_id (a : AlgebraicNumber) (n : Nat) :
    Id.run (natPowSqM (pure ()) a n) = natPowSq a n := by
  have hmul : ∀ x y : AlgebraicNumber, mulM (m := Id) (pure ()) x y = pure (x * y) :=
    fun x y => mulM_id x y
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rw [natPowSqM, natPowSq]; rfl
    | succ n =>
      have hq : natPowSqM (m := Id) (pure ()) a ((n + 1) / 2) =
          pure (natPowSq a ((n + 1) / 2)) :=
        ih ((n + 1) / 2) (by omega)
      rw [natPowSqM, natPowSq, hq, pure_bind, hmul, pure_bind]
      split
      · rfl
      · rw [hmul]; rfl

/-- `natPow`: exponents 0 and 1 return `1` and `a` without a tick; otherwise the conversion of
`x^n mod p` runs whole after a tick, and the fallback runs through `natPowSqM`. -/
@[expose] def natPowM (tick : m Unit) (a : AlgebraicNumber) : Nat → m AlgebraicNumber
  | 0 => pure 1
  | 1 => pure a
  | n + 2 => do
    tick
    match @PolyQuot.toAlgebraicNumber? a.p a.x a.checked (a.toQAdjoin ^ (n + 2)) a.rep
        a.rep_mk with
    | some b => pure b
    | none => natPowSqM tick a (n + 2)

/-- At `tick = pure ()` in `Id`, `natPowM` is `a ^ n`. -/
theorem natPowM_id (a : AlgebraicNumber) (n : Nat) :
    Id.run (natPowM (pure ()) a n) = natPow a n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    unfold natPowM natPow
    simp only [Id.run, pure_bind]
    split <;> rename_i h <;> simp only [h]
    · rfl
    · exact natPowSqM_id a (n + 2)

end AlgebraicNumber

namespace RealAlgebraicNumber

variable {m : Type → Type} [Monad m]

/-- `add` through `AlgebraicNumber.addM`. -/
@[expose] def addM (tick : m Unit) (a b : RealAlgebraicNumber) : m RealAlgebraicNumber := do
  let r ← AlgebraicNumber.addM tick a.toAlgebraic b.toAlgebraic
  pure (Internal.pack r)

/-- At `tick = pure ()` in `Id`, `addM` is `a + b`. -/
theorem addM_id (a b : RealAlgebraicNumber) : Id.run (addM (pure ()) a b) = a + b := by
  have h := AlgebraicNumber.addM_id a.toAlgebraic b.toAlgebraic
  simp only [Id.run, pure] at h
  simp only [addM, Id.run, bind, pure, h]
  rfl

/-- `mul` through `AlgebraicNumber.mulM`. -/
@[expose] def mulM (tick : m Unit) (a b : RealAlgebraicNumber) : m RealAlgebraicNumber := do
  let r ← AlgebraicNumber.mulM tick a.toAlgebraic b.toAlgebraic
  pure (Internal.pack r)

/-- At `tick = pure ()` in `Id`, `mulM` is `a * b`. -/
theorem mulM_id (a b : RealAlgebraicNumber) : Id.run (mulM (pure ()) a b) = a * b := by
  have h := AlgebraicNumber.mulM_id a.toAlgebraic b.toAlgebraic
  simp only [Id.run, pure] at h
  simp only [mulM, Id.run, bind, pure, h]
  rfl

/-- `natPow` through `AlgebraicNumber.natPowM`. -/
@[expose] def natPowM (tick : m Unit) (a : RealAlgebraicNumber) (n : Nat) :
    m RealAlgebraicNumber := do
  let r ← AlgebraicNumber.natPowM tick a.toAlgebraic n
  pure (Internal.pack r)

/-- At `tick = pure ()` in `Id`, `natPowM` is `a ^ n`. -/
theorem natPowM_id (a : RealAlgebraicNumber) (n : Nat) :
    Id.run (natPowM (pure ()) a n) = a ^ n := by
  have h := AlgebraicNumber.natPowM_id a.toAlgebraic n
  simp only [Id.run, pure] at h
  simp only [natPowM, Id.run, bind, pure, h]
  rfl

end RealAlgebraicNumber

end Hex
