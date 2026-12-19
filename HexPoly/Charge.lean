/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
Heartbeat charges for big-integer work. GMP arithmetic allocates almost nothing, so a loop
of large integer or rational products burns almost no heartbeats and `maxHeartbeats` does
not bound it. The ticked loops (`DensePoly.mulM`, the long-division and Euclidean loops
and the pseudo-division twins) therefore report the limb products of each step through
`MonadCharge.charge`, with limb counts from `Weigh`.

In a monad that `BaseIO` lifts into, such as the `EIO` of the compiled entry points that
tactics call with `Core.checkSystem` as the tick, or `MetaM`, `charge w` adds
`⌈w / limbsPerHeartbeat⌉` raw heartbeats, so the next tick sees the work. In `Id` the
charge is `pure ()` (`charge_id`), so each `fooM_id` lemma keeps its statement; monad
transformers pass the charge to the inner monad. A generic caller that does not take
`[MonadCharge m]` gets the uncharged fallback instance, so the loops it reaches charge
nothing; callers on a tactic path must take `[MonadCharge m]` so that their `CoreM` or `EIO`
instances reach `instChargeIO`.
-/

namespace Hex

universe u v

/-- The size of a coefficient in 64-bit limbs: a product of `a` and `b` costs about
`weigh a * weigh b` limb products. Types without an instance weigh `0`. -/
class Weigh (R : Type u) where
  /-- Limbs of `a`. -/
  weigh : R → Nat

/-- Coefficients that are not big numbers weigh nothing. -/
instance (priority := low) instWeighZero {R : Type u} : Weigh R := ⟨fun _ => 0⟩

/-- Limbs of an integer: `⌊log₂ |a|⌋ / 64 + 1`. -/
@[inline] def Int.weigh (a : Int) : Nat := a.natAbs.log2 / 64 + 1

/-- Limbs of a rational: those of its numerator plus those of its denominator. -/
@[inline] def Rat.weigh (a : Rat) : Nat := a.num.natAbs.log2 / 64 + a.den.log2 / 64 + 2

instance : Weigh Int := ⟨Int.weigh⟩

instance : Weigh Rat := ⟨Rat.weigh⟩

/-- Limb products per raw heartbeat. One raw heartbeat of ordinary elaboration costs about
96 ns, and one 64-bit limb product of GMP multiplication or gcd about 0.12–0.17 ns
(measured on the shared host), so 512 limb products are charged as one raw heartbeat. -/
def limbsPerHeartbeat : Nat := 512

/-- A monad in which a loop can report the limb products of a step. -/
class MonadCharge (m : Type u → Type v) where
  /-- Report `w` limb products. -/
  charge : Nat → m PUnit

/-- No charge in `Id`, where the ticked loops are their pure functions. -/
instance instChargeId : MonadCharge Id := ⟨fun _ => pure PUnit.unit⟩

/-- In any monad that `BaseIO` lifts into (`EIO`, the monad of the compiled entry points
the tactics call, and `CoreM`, `MetaM` and the monads over them), a charge of `w` limb
products adds `⌈w / limbsPerHeartbeat⌉` raw heartbeats, so a run of small charges is not lost
to rounding. The runtime's counter is a `UInt64` and wraps modulo `2 ^ 64`, and weights can
count one shared big number many times, so a single charge is capped at `2 ^ 62` raw
heartbeats, more than 4·10¹⁵ heartbeats: the next tick still stops the run, and the charge
cannot wrap the counter. -/
instance instChargeIO {m : Type → Type v} [MonadLiftT BaseIO m] : MonadCharge m :=
  ⟨fun w => monadLift (IO.addHeartbeats
    (min (2 ^ 62) ((w + limbsPerHeartbeat - 1) / limbsPerHeartbeat)))⟩

/-- The uncharged fallback: in a monad with no other instance, or in generic code that
does not take `[MonadCharge m]`, a charge is `pure ()`. Callers on a tactic path must take
`[MonadCharge m]`, otherwise their big-integer work is not charged. -/
instance (priority := low) instChargeNone {m : Type u → Type v} [Monad m] : MonadCharge m :=
  ⟨fun _ => pure PUnit.unit⟩

instance {m : Type u → Type v} [MonadCharge m] [Monad m] {σ : Type u} :
    MonadCharge (StateT σ m) := ⟨fun w => (MonadCharge.charge w : m PUnit)⟩

instance {m : Type u → Type v} [MonadCharge m] {ρ : Type u} :
    MonadCharge (ReaderT ρ m) := ⟨fun w _ => MonadCharge.charge w⟩

instance {m : Type u → Type v} [MonadCharge m] [Monad m] {ε : Type u} :
    MonadCharge (ExceptT ε m) := ⟨fun w => (MonadCharge.charge w : m PUnit)⟩

instance {m : Type u → Type v} [MonadCharge m] [Monad m] :
    MonadCharge (OptionT m) := ⟨fun w => (MonadCharge.charge w : m PUnit)⟩

@[simp] theorem charge_id (w : Nat) : (MonadCharge.charge w : Id PUnit) = pure PUnit.unit :=
  rfl

end Hex
