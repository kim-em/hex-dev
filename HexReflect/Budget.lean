/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
Resource accounting for symbolic reflection.

A budget bounds every dimension of a reflection request independently. The
session records the initial budget, the consumed amounts, and derives the
remaining amounts; a check happens before an operation whose cost can exceed
the remaining amount, and exhaustion reports the dimension, limit, consumed
amount, and requested increment.

Every dimension bounds pure polynomial expansion inside Lean core (`toPoly`,
`toPolyC` and their bignum arithmetic), which neither heartbeats nor
cancellation can interrupt. Everything else is bounded by `maxHeartbeats` and
the cancellation token: the reifier's walk polls `Core.checkSystem` at every
node it visits, proof construction runs in `MetaM` loops that poll it, and
kernel checking receives both limits.
-/

namespace Hex.Reflect

/-- The independently bounded dimensions of a reflection request. -/
inductive BudgetDimension where
  /-- Converted monomials and polynomial terms. -/
  | terms
  /-- Coefficient size in bits. This dimension is a limit, not a running total. -/
  | coefficientBits
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- Every budget dimension, in declaration order. -/
def BudgetDimension.all : List BudgetDimension :=
  [.terms, .coefficientBits]

/-- Per-dimension amounts, used both for limits and for consumed usage. -/
structure Budget where
  /-- Converted monomials and polynomial terms. -/
  terms : Nat
  /-- Coefficient size in bits. -/
  coefficientBits : Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- Consumed amounts, one per dimension. -/
abbrev BudgetUsage := Budget

namespace Budget

/-- The amount recorded for one dimension. -/
def get (b : Budget) : BudgetDimension → Nat
  | .terms => b.terms
  | .coefficientBits => b.coefficientBits

/-- Replace the amount recorded for one dimension. -/
def set (b : Budget) : BudgetDimension → Nat → Budget
  | .terms, v => { b with terms := v }
  | .coefficientBits, v => { b with coefficientBits := v }

/-- Nothing consumed. -/
def zero : Budget :=
  { terms := 0, coefficientBits := 0 }

/-- The default limits for an interactive request. -/
@[expose] def default : Budget :=
  { terms := 100000, coefficientBits := 4096 }

/-- Pointwise difference, saturating at zero. -/
def sub (a b : Budget) : Budget :=
  { terms := a.terms - b.terms
    coefficientBits := a.coefficientBits - b.coefficientBits }

/-- Pointwise maximum. -/
def max (a b : Budget) : Budget :=
  { terms := Nat.max a.terms b.terms
    coefficientBits := Nat.max a.coefficientBits b.coefficientBits }

@[simp] theorem get_set_same (b : Budget) (d : BudgetDimension) (v : Nat) :
    (b.set d v).get d = v := by
  cases d <;> rfl

@[simp] theorem get_zero (d : BudgetDimension) : zero.get d = 0 := by
  cases d <;> rfl

theorem get_sub (a b : Budget) (d : BudgetDimension) :
    (a.sub b).get d = a.get d - b.get d := by
  cases d <;> rfl

end Budget

/-- The report returned when a request exceeds one budget dimension. -/
structure BudgetExhausted where
  /-- The exceeded dimension. -/
  dimension : BudgetDimension
  /-- The limit of that dimension. -/
  limit : Nat
  /-- The amount consumed before the request. -/
  consumed : Nat
  /-- The requested increment. -/
  requested : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Initial limits together with the running usage. -/
structure BudgetState where
  initial : Budget
  consumed : BudgetUsage := Budget.zero
  deriving Repr, BEq, Inhabited

namespace BudgetState

/-- Start accounting against `limits`. -/
def ofBudget (limits : Budget) : BudgetState :=
  { initial := limits }

/-- Remaining amounts, pointwise. -/
def remaining (s : BudgetState) : Budget :=
  s.initial.sub s.consumed

/-- Whether an increment of `amount` in dimension `d` fits the remaining
budget. Limit dimensions compare `amount` itself against the limit. -/
def fits (s : BudgetState) (d : BudgetDimension) (amount : Nat) : Bool :=
  match d with
  | .coefficientBits => amount ≤ s.initial.get d
  | .terms => s.consumed.get d + amount ≤ s.initial.get d

/-- The exhaustion report for dimension `d` and increment `amount`. -/
def exhausted (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    BudgetExhausted :=
  { dimension := d, limit := s.initial.get d, consumed := s.consumed.get d,
    requested := amount }

/-- Check an increment without consuming it. -/
def check (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    Except BudgetExhausted Unit :=
  if s.fits d amount then .ok () else .error (s.exhausted d amount)

/-- Consume an increment. Limit dimensions record the largest value seen. -/
def charge (s : BudgetState) (d : BudgetDimension) (amount : Nat) :
    Except BudgetExhausted BudgetState :=
  if s.fits d amount then
    match d with
    | .coefficientBits =>
      .ok { s with consumed := s.consumed.set d (Nat.max (s.consumed.get d) amount) }
    | .terms => .ok { s with consumed := s.consumed.set d (s.consumed.get d + amount) }
  else
    .error (s.exhausted d amount)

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

end Hex.Reflect
