/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebner.Symbolic
import all HexGroebner.Symbolic
import all HexGroebner.Polynomial
import all HexGroebner.Runtime

@[expose] public section

/-! Stability of the decoding steps of the symbolic solve
(`SymbolicMatrix.solve`): the modular inverse `Computation.inverse`, the
coefficient scaling `Polynomial.scale`, the decoding of one reduced row
`SymbolicMatrix.decode`, and the loop of `solve` decoding every reduced row.

These steps only charge work (`spend`) and reserve packed payload
(`allocate`); their results depend on the inputs alone. Hence they are
`Stable` for every flag class, for every precondition `P` that depends only on
the monomial arena and the support scratch, which they preserve. The
requirement is the sum of the charges along the path fixed by the inputs: for
`inverse`, one unit of work per square and multiply of the binary exponentiation
by `modulus - 2`; for `scale`, `p.size` work and `p.coefficients.size` bytes
(none when `factor` is `0` or `1` or `p` is zero); for `decode`, `row.size`
work and `row.columns.size` bytes, plus `inverse` and `scale` of the row when
`monic` is false and `multiplier ≠ 1`. The only failure is the address cap of
`allocate`, a hard cap.

The statements about `decode` and its loop mention the private
`SymbolicMatrix.decode` and are private; use them through `import all`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- **The modular inverse is stable**: it only charges work, along a path
fixed by `a` and the field. -/
theorem inverse_stable (field : PrimeField) (f : Flags) (a : UInt64) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => Computation.inverse field L a) (fun _ s' => P s') := by
  unfold Computation.inverse
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  dsimp only
  refine Stable.bind (Q := fun _ s => P s) (Stable.forIn_range (I := fun _ _ s => P s)
    (Q := fun _ s => P s) (Nat.zero_le _) ?_ fun _ _ h => h) fun r => Stable.pure _ fun _ h => h
  intro i _ _ acc
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  have inner : ∀ result : UInt64, Stable f P (fun L =>
      if acc.2.1 / 2 > 0 then do
        spend L 1
        pure (ForInStep.yield (field.barrett.mulMod acc.1 acc.1, acc.2.1 / 2, result))
      else pure (ForInStep.yield (acc.1, acc.2.1 / 2, result)))
      (fun _ s => P s) := fun result =>
    Stable.ite (fun _ => Stable.bind (Q := fun _ s => P s) (Stable.spend _ fun s h => hP s _ rfl rfl h)
      fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
  refine Stable.weaken (P := P) (Q := fun _ s => P s) ?_ (fun _ h => h)
    (fun r _ h => by cases r <;> exact h)
  refine Stable.ite (fun _ => ?_) fun _ => inner _
  exact Stable.bind (Q := fun _ s => P s) (Stable.spend _ fun s h => hP s _ rfl rfl h) fun _ => inner _

/-- **Scaling is stable**: it only charges work and reserves the scaled
coefficients, by amounts fixed by `p` and `factor`. -/
theorem scale_stable (context : Context) (f : Flags) (p : Polynomial) (factor : UInt64)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => p.scale context L factor) (fun _ s' => P s') := by
  unfold Polynomial.scale
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ =>
    Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => P s) (Stable.spend _ fun s h => hP s _ rfl rfl h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => P s) (Stable.allocate _ fun s h => hP s _ rfl rfl h) fun _ => ?_
  dsimp only
  exact Stable.bind (Q := fun _ s => P s) (Stable.forIn_range (I := fun _ _ s => P s)
    (Q := fun _ s => P s) (Nat.zero_le _) (fun _ _ _ _ => Stable.pure _ fun _ h => h)
    fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h

/-- **Decoding a reduced row is stable**: it charges the row, reserves its
support and, for a non-monic row with a nontrivial multiplier, undoes the
normalization with `inverse` and `scale`. -/
private theorem decode_stable (context : Context) (f : Flags) (columns : Array Nat) (row : SparseRow)
    (multiplier : UInt64) (sugar : Nat) (monic : Bool) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => SymbolicMatrix.decode context L columns row multiplier sugar monic)
      (fun _ s' => P s') := by
  unfold SymbolicMatrix.decode
  refine Stable.bind (Q := fun _ s => P s) (Stable.spend _ fun s h => hP s _ rfl rfl h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => P s) (Stable.allocate _ fun s h => hP s _ rfl rfl h) fun _ => ?_
  dsimp only
  refine Stable.bind (Q := fun _ s => P s) (Stable.forIn_range (I := fun _ _ s => P s)
    (Q := fun _ s => P s) (Nat.zero_le _) (fun _ _ _ _ => Stable.pure _ fun _ h => h)
    fun _ _ h => h) fun _ => ?_
  refine Stable.ite (fun _ => Stable.bind (Q := fun _ s => P s) (Stable.pure _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  exact Stable.bind (Q := fun _ s => P s) (inverse_stable _ _ _ hP) fun _ =>
    Stable.bind (Q := fun _ s => P s) (scale_stable _ _ _ _ hP) fun _ => Stable.pure _ fun _ h => h

/-- **Decoding every reduced row is stable**: the final loop of
`SymbolicMatrix.solve`, in its elaborated form. -/
private theorem decodeRows_stable (context : Context) (f : Flags) (columns : Array Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) (monic : Bool) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => do
      let mut output := #[]
      for (row, multiplier, sugar) in rows do
        output := output.push (← SymbolicMatrix.decode context L columns row multiplier sugar monic)
      return output) (fun _ s' => P s') := by
  dsimp only
  refine Stable.bind (Q := fun _ s => P s) (Stable.forIn_array (I := fun _ _ s => P s)
    (Q := fun _ s => P s) ?_ fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h
  rintro - ⟨row, multiplier, sugar⟩ - - acc
  exact Stable.bind (Q := fun _ s => P s) (decode_stable _ _ _ _ _ _ _ hP) fun _ =>
    Stable.pure _ fun _ h => h

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.inverse_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.inverse_stable
/--
info: 'HexGroebnerTheory.Refines.Settle.scale_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.scale_stable
/--
info: '_private.HexGroebnerTheory.Refines.Settle.Solve.Decode.0.HexGroebnerTheory.Refines.Settle.decode_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.decode_stable
/--
info: '_private.HexGroebnerTheory.Refines.Settle.Solve.Decode.0.HexGroebnerTheory.Refines.Settle.decodeRows_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.decodeRows_stable
