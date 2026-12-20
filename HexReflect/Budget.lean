/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
The uninterruptible-evaluation guard of symbolic reflection.

Ring normalization (`Hex.Reflect.normalizeM`) polls `Core.checkSystem` at every
term of every product and at every step of every power (a product by the base,
or for a base with one term, which it squares, one bit of the exponent), so
`maxHeartbeats` and cancellation stop it promptly. Every native call between two polls costs time
proportional to operands that polled steps built, except a single bignum
operation whose result is far larger than its syntax: one GMP call, which
nothing can stop once it starts. The one dimension of a `Budget`,
`coefficientBits`, is a named *uninterruptible-evaluation guard* (decision
21(d), issue #11435): it bounds the size in bits of the result of one such
operation before it runs. In normalization that is a power of a numeral
literal; in a consumer such as the real-formula reifier, a rational that it
evaluates. The squaring of a one-term base is not charged: it polls between
squarings, and the session declines it by name only when a lower bound on the
bits of its result exceeds `kernelMaxBits`, past which the kernel refuses a
numeral.

It is a limit on a single operation, not a running total: the session records
the largest amount it has seen, and an operation above the limit is declined by
name with the limit, the requested size and the operation that asked for it. A
tactic front end that tries several methods goes on to the next one.

Everything else is bounded by `maxHeartbeats` and the cancellation token: the
reifier's walk polls `Core.checkSystem` at every node it visits, the translation
of a normalized polynomial into terms polls it at every term, proof
construction runs in `MetaM` loops that poll it, and kernel checking receives
both limits.
-/

namespace Hex.Reflect

/-- The uninterruptible-evaluation guards of a reflection request. -/
inductive BudgetDimension where
  /-- Bits of the result of one bignum operation. -/
  | coefficientBits
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- Every budget dimension, in declaration order. -/
def BudgetDimension.all : List BudgetDimension :=
  [.coefficientBits]

/-- Per-dimension amounts, used both for limits and for the largest amounts
seen. -/
structure Budget where
  /-- Bits of the result of one bignum operation. -/
  coefficientBits : Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- The largest amounts seen, one per dimension. -/
abbrev BudgetUsage := Budget

namespace Budget

/-- The amount recorded for one dimension. -/
def get (b : Budget) : BudgetDimension → Nat
  | .coefficientBits => b.coefficientBits

/-- Replace the amount recorded for one dimension. With a single dimension the
result does not read `b`; the argument keeps the per-dimension signature. -/
def set (b : Budget) : BudgetDimension → Nat → Budget
  | .coefficientBits, v => { b with coefficientBits := v }

/-- Nothing seen. -/
def zero : Budget :=
  { coefficientBits := 0 }

/-- The default limit: `coefficientBits` declines a power of a numeral literal
(or a rational a consumer evaluates) whose result could be larger than the
largest size whose end-to-end tactic run still stops promptly at a small
`maxHeartbeats`. The measurements are in `SPEC/hex-reflect.md`, "Budgets and
declines". -/
@[expose] def default : Budget :=
  { coefficientBits := 2 ^ 18 }

/-- Pointwise maximum. -/
def max (a b : Budget) : Budget :=
  { coefficientBits := Nat.max a.coefficientBits b.coefficientBits }

/-- Reading back a dimension just set gives the value set. -/
@[simp] theorem get_set_same (b : Budget) (d : BudgetDimension) (v : Nat) :
    (b.set d v).get d = v := by
  cases d <;> rfl

/-- Every dimension of `zero` is `0`. -/
@[simp] theorem get_zero (d : BudgetDimension) : zero.get d = 0 := by
  cases d <;> rfl

end Budget

/-- The report returned when an operation exceeds one guard. -/
structure BudgetExhausted where
  /-- The exceeded dimension. -/
  dimension : BudgetDimension
  /-- The limit of that dimension. -/
  limit : Nat
  /-- The largest amount seen before the operation. -/
  consumed : Nat
  /-- The amount of the operation. -/
  requested : Nat
  /-- The operation and its operand sizes, when the caller names them. -/
  step : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Limits together with the largest amounts seen. -/
structure BudgetState where
  /-- The limits checked against. -/
  initial : Budget
  /-- The largest amount charged so far in each dimension. -/
  consumed : BudgetUsage := Budget.zero
  deriving Repr, BEq, Inhabited

namespace BudgetState

/-- Start checking against `limits`. -/
def ofBudget (limits : Budget) : BudgetState :=
  { initial := limits }

/-- Whether a step of `amount` in dimension `d` is within its limit. -/
def fits (s : BudgetState) (d : BudgetDimension) (amount : Nat) : Bool :=
  amount ≤ s.initial.get d

/-- The exhaustion report for dimension `d` and a step of `amount`. -/
def exhausted (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    BudgetExhausted :=
  { dimension := d, limit := s.initial.get d, consumed := s.consumed.get d,
    requested := amount }

/-- Check a step without recording it. -/
def check (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    Except BudgetExhausted Unit :=
  if s.fits d amount then .ok () else .error (s.exhausted d amount)

/-- Record a step of `amount` in dimension `d`, keeping the largest amount
seen. -/
def charge (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    Except BudgetExhausted BudgetState :=
  if s.fits d amount then
    .ok { s with consumed := s.consumed.set d (Nat.max (s.consumed.get d) amount) }
  else
    .error (s.exhausted d amount)

/-- A step that `charge` records also passes `check`. -/
theorem check_of_charge {s s' : BudgetState} {d : BudgetDimension} {amount : Nat}
    (h : s.charge d amount = .ok s') : s.check d amount = .ok () := by
  unfold charge at h
  unfold check
  split at h
  · rename_i hfits
    rw [ite_eq_left hfits]
  · cases h

end BudgetState

/-- Lean's default `maxHeartbeats`, in thousands of heartbeats. -/
def defaultMaxHeartbeats : Nat := 200000

/-- The heartbeat limit, in Core's units (`maxHeartbeats * 1000`), from which a guard,
window or per-method allowance is derived. A `maxHeartbeats` of `0` means unlimited
and counts as the default limit here, so that a derived limit stays finite and no
method can keep the others from running. Only the last method that a front end tries
runs without a limit. -/
def effectiveMaxHeartbeats (max : Nat) : Nat :=
  if max == 0 then defaultMaxHeartbeats * 1000 else max

/-- The limit on the number of dense coefficients that one translation of a polynomial
allocates, an *uninterruptible-evaluation guard*: the translation allocates the dense
coefficients in one step, which neither heartbeats nor cancellation can stop, and an
out-of-memory allocation would end the Lean process. The limit is a coefficient count set to
the heartbeat limit in Core's units, `maxHeartbeats * 1000`; an unlimited `maxHeartbeats` of
`0` counts as the default limit (`effectiveMaxHeartbeats`), so the limit stays finite. A tactic
whose input needs more declines by name before it allocates, and a front end that tries
several methods goes on to the next one. -/
def denseLimit (maxHeartbeats : Nat) : Nat := effectiveMaxHeartbeats maxHeartbeats

/-- How to get past `denseLimit`, appended to its declines. -/
def denseRemedy : String :=
  s!"the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; \
    `maxHeartbeats 0` counts as {defaultMaxHeartbeats}, so a larger limit needs a value above \
    {defaultMaxHeartbeats}"

end Hex.Reflect
