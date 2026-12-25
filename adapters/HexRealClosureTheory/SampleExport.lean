/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ReconciledReplay

/-!
A nested sample exporter and checker. A run checks finitely many sign and packing claims
natively, in the final context and in the original live contexts, and returns
the obligations it reached as data: every value whose native sign it consulted
and every selected-sign replay it accepted. The exporter submits exactly those
obligations to `Live.Collection.realizeReplayWith`, so the realized family
covers every check the run reached by construction, and every claim holds at
one ordinary reader. A `Term` claim also records the arithmetic producing its
value, and `Native` routes the `Algebraic.Packing` records native arithmetic
retained into packing claims through `Packing.ofAlgebraic`.
-/

public section

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry}

namespace Sample

/-- An arithmetic expression over a context's values, recorded by the
operations a consumer performs. Its native value is computed by the context's
own operations; `Term.real` is the same expression in ℝ over the read leaves. -/
inductive Term (parent : Context registry) where
  | value (a : parent.Value)
  | nat (n : Nat)
  | add (a b : Term parent)
  | sub (a b : Term parent)
  | mul (a b : Term parent)
  | neg (a : Term parent)
  | inv (a : Term parent)
  | div (a b : Term parent)

instance {parent : Context registry} : Add (Term parent) := ⟨.add⟩
instance {parent : Context registry} : Sub (Term parent) := ⟨.sub⟩
instance {parent : Context registry} : Mul (Term parent) := ⟨.mul⟩
instance {parent : Context registry} : Neg (Term parent) := ⟨.neg⟩
instance {parent : Context registry} : Inv (Term parent) := ⟨.inv⟩
instance {parent : Context registry} : Div (Term parent) := ⟨.div⟩
instance {parent : Context registry} : NatCast (Term parent) := ⟨.nat⟩
instance {parent : Context registry} {n : Nat} : OfNat (Term parent) n := ⟨.nat n⟩

/-- The native value of an expression. -/
@[expose] def Term.eval {parent : Context registry} : Term parent → parent.Value
  | .value a => a
  | .nat n => n
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => -a.eval
  | .inv a => a.eval⁻¹
  | .div a b => a.eval / b.eval

/-- The expression in ℝ, reading each leaf with `read`. -/
@[expose] noncomputable def Term.real {parent : Context registry} (read : parent.Value → ℝ) :
    Term parent → ℝ
  | .value a => read a
  | .nat n => n
  | .add a b => a.real read + b.real read
  | .sub a b => a.real read - b.real read
  | .mul a b => a.real read * b.real read
  | .neg a => -a.real read
  | .inv a => (a.real read)⁻¹
  | .div a b => a.real read / b.real read

/-- Evaluate an expression natively in one pass, pushing the guards its
arithmetic reached onto `acc` in reverse order: every `.value` leaf, each negation's,
inverse's and quotient's native result, and each quotient's divisor. Each
negation, inverse and quotient must satisfy its native identity `-a + a = 0`,
`a⁻¹ * a - 1 = 0` or `(a / b) * b - a = 0`, with a nonzero divisor. An inverse of
zero or a division by zero is rejected. -/
@[expose] def Term.checkInto? {parent : Context registry} :
    Term parent → List parent.Value → Option (parent.Value × List parent.Value)
  | .value a, acc => some (a, a :: acc)
  | .nat n, acc => some ((n : parent.Value), acc)
  | .add a b, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      match b.checkInto? acc with
      | some (y, acc) => some (x + y, acc)
      | none => none
    | none => none
  | .sub a b, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      match b.checkInto? acc with
      | some (y, acc) => some (x - y, acc)
      | none => none
    | none => none
  | .mul a b, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      match b.checkInto? acc with
      | some (y, acc) => some (x * y, acc)
      | none => none
    | none => none
  | .neg a, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      let y := -x
      if y + x = 0 then some (y, y :: acc) else none
    | none => none
  | .inv a, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      let y := x⁻¹
      if y * x - 1 = 0 then some (y, y :: acc) else none
    | none => none
  | .div a b, acc =>
    match a.checkInto? acc with
    | some (x, acc) =>
      match b.checkInto? acc with
      | some (y, acc) =>
        if y = 0 then none else
          let q := x / y
          if q * y - x = 0 then some (q, q :: y :: acc) else none
      | none => none
    | none => none

/-- Evaluate an expression natively in one pass, returning its value and the
guards its arithmetic reached, in evaluation order (see `Term.checkInto?`). -/
@[expose] def Term.check? {parent : Context registry} (t : Term parent) :
    Option (parent.Value × List parent.Value) :=
  (t.checkInto? []).map fun result => (result.1, result.2.reverse)

section
variable {parent : Context registry}

/-- The accumulator only receives the guards; the result does not depend on it. -/
theorem Term.checkInto?_acc : ∀ (t : Term parent) (acc : List parent.Value),
    t.checkInto? acc = (t.checkInto? []).map fun result => (result.1, result.2 ++ acc)
  | .value a, acc => rfl
  | .nat n, acc => rfl
  | .add a b, acc | .sub a b, acc | .mul a b, acc => by
    simp only [Term.checkInto?]
    rw [Term.checkInto?_acc a acc]
    cases a.checkInto? [] with
    | none => rfl
    | some first =>
      simp only [Option.map_some]
      rw [Term.checkInto?_acc b (first.2 ++ acc), Term.checkInto?_acc b first.2]
      cases b.checkInto? [] <;> simp
  | .neg a, acc | .inv a, acc => by
    simp only [Term.checkInto?]
    rw [Term.checkInto?_acc a acc]
    cases a.checkInto? [] with
    | none => rfl
    | some first => simp only [Option.map_some]; split <;> simp
  | .div a b, acc => by
    simp only [Term.checkInto?]
    rw [Term.checkInto?_acc a acc]
    cases a.checkInto? [] with
    | none => rfl
    | some first =>
      simp only [Option.map_some]
      rw [Term.checkInto?_acc b (first.2 ++ acc), Term.checkInto?_acc b first.2]
      cases b.checkInto? [] with
      | none => rfl
      | some second => simp only [Option.map_some]; split <;> [rfl; (split <;> simp)]

/-- If `into []` checks `a` and then `b` with the accumulated list and combines their values with
`op`, then reversing the returned list of `into []` gives `op x y` with `gx ++ gy` when `a.check?`
and `b.check?` return `(x, gx)` and `(y, gy)`, and `none` otherwise. -/
private theorem Term.check?_binary (a b : Term parent)
    (op : parent.Value → parent.Value → parent.Value)
    (into : List parent.Value → Option (parent.Value × List parent.Value))
    (h : into [] = match a.checkInto? [] with
      | some (x, acc) =>
        match b.checkInto? acc with
        | some (y, acc) => some (op x y, acc)
        | none => none
      | none => none) :
    (into []).map (fun result => (result.1, result.2.reverse)) =
      match a.check?, b.check? with
      | some (x, gx), some (y, gy) => some (op x y, gx ++ gy)
      | _, _ => none := by
  rw [h]
  simp only [Term.check?]
  cases a.checkInto? [] with
  | none => rfl
  | some first =>
    obtain ⟨x, gx⟩ := first
    dsimp only
    rw [Term.checkInto?_acc b gx]
    cases b.checkInto? [] <;> simp

theorem Term.check?_value (a : parent.Value) : (Term.value a).check? = some (a, [a]) := rfl

theorem Term.check?_nat (n : Nat) :
    (Term.nat n : Term parent).check? = some ((n : parent.Value), []) := rfl

theorem Term.check?_add (a b : Term parent) : (Term.add a b).check? =
    match a.check?, b.check? with
    | some (x, gx), some (y, gy) => some (x + y, gx ++ gy)
    | _, _ => none :=
  Term.check?_binary a b (· + ·) (Term.add a b).checkInto? rfl

theorem Term.check?_sub (a b : Term parent) : (Term.sub a b).check? =
    match a.check?, b.check? with
    | some (x, gx), some (y, gy) => some (x - y, gx ++ gy)
    | _, _ => none :=
  Term.check?_binary a b (· - ·) (Term.sub a b).checkInto? rfl

theorem Term.check?_mul (a b : Term parent) : (Term.mul a b).check? =
    match a.check?, b.check? with
    | some (x, gx), some (y, gy) => some (x * y, gx ++ gy)
    | _, _ => none :=
  Term.check?_binary a b (· * ·) (Term.mul a b).checkInto? rfl

theorem Term.check?_neg (a : Term parent) : (Term.neg a).check? =
    match a.check? with
    | some (x, gx) =>
      let y := -x
      if y + x = 0 then some (y, gx ++ [y]) else none
    | none => none := by
  simp only [Term.check?, Term.checkInto?]
  cases a.checkInto? [] with
  | none => rfl
  | some first => simp only [Option.map_some]; split <;> simp

theorem Term.check?_inv (a : Term parent) : (Term.inv a).check? =
    match a.check? with
    | some (x, gx) =>
      let y := x⁻¹
      if y * x - 1 = 0 then some (y, gx ++ [y]) else none
    | none => none := by
  simp only [Term.check?, Term.checkInto?]
  cases a.checkInto? [] with
  | none => rfl
  | some first => simp only [Option.map_some]; split <;> simp

theorem Term.check?_div (a b : Term parent) : (Term.div a b).check? =
    match a.check?, b.check? with
    | some (x, gx), some (y, gy) =>
      if y = 0 then none else
        let q := x / y
        if q * y - x = 0 then some (q, gx ++ gy ++ [y, q]) else none
    | _, _ => none := by
  simp only [Term.check?, Term.checkInto?]
  cases a.checkInto? [] with
  | none => rfl
  | some first =>
    simp only [Option.map_some]
    rw [Term.checkInto?_acc b first.2]
    cases b.checkInto? [] with
    | none => rfl
    | some second =>
      simp only [Option.map_some]
      split
      · simp [*]
      · split <;> simp [*]

end

section
variable {parent : Context registry} {read : parent.Value → ℝ} {domain : parent.Value → Prop}

private theorem agreement_left {xs ys : List parent.Value}
    (agree : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (xs ++ ys)) :
    Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) xs :=
  agree.mono fun _ inside => List.mem_append_left _ inside

private theorem agreement_right {xs ys : List parent.Value}
    (agree : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) (xs ++ ys)) :
    Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) ys :=
  agree.mono fun _ inside => List.mem_append_right _ inside

/-- A closed reader agreeing on the guards of an accepted expression reads its
native value as the expression in ℝ. -/
theorem Term.read_check (closed : Transport.Closed read domain) :
    ∀ (t : Term parent) {v : parent.Value} {gs : List parent.Value}, t.check? = some (v, gs) →
      Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int)) gs →
      v = t.eval ∧ domain v ∧ read v = t.real read
  | .value a, v, gs, accepted, agree => by
    simp only [Term.check?_value, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨rfl, (agree a (List.mem_singleton_self a)).1, rfl⟩
  | .nat n, v, gs, accepted, _ => by
    simp only [Term.check?_nat, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨rfl, closed.natCast n, closed.read_natCast n⟩
  | .add a b, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_add, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_add, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_add, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha (agreement_left agree)
        obtain ⟨ey, dy, ry⟩ := Term.read_check closed b hb (agreement_right agree)
        refine ⟨by subst ex ey; rfl, closed.add _ _ dx dy, ?_⟩
        rw [closed.read_add _ _ dx dy, rx, ry]
        rfl
  | .sub a b, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_sub, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_sub, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_sub, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha (agreement_left agree)
        obtain ⟨ey, dy, ry⟩ := Term.read_check closed b hb (agreement_right agree)
        refine ⟨by subst ex ey; rfl, closed.sub _ _ dx dy, ?_⟩
        rw [closed.read_sub _ _ dx dy, rx, ry]
        rfl
  | .mul a b, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_mul, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_mul, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_mul, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha (agreement_left agree)
        obtain ⟨ey, dy, ry⟩ := Term.read_check closed b hb (agreement_right agree)
        refine ⟨by subst ex ey; rfl, closed.mul _ _ dx dy, ?_⟩
        rw [closed.read_mul _ _ dx dy, rx, ry]
        rfl
  | .neg a, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_neg, ha] at accepted
    | some first =>
      obtain ⟨x, gx⟩ := first
      simp only [Term.check?_neg, ha] at accepted
      split at accepted
      · next zero =>
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha (agreement_left agree)
        have dv := (agree (-x) (by simp)).1
        have sum : read (-x + x) = 0 := by rw [zero, closed.read_zero]
        rw [closed.read_add _ _ dv dx] at sum
        refine ⟨by subst ex; rfl, dv, ?_⟩
        change read (-x) = -a.real read
        rw [← rx]
        linarith
      · cases accepted
  | .inv a, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_inv, ha] at accepted
    | some first =>
      obtain ⟨x, gx⟩ := first
      simp only [Term.check?_inv, ha] at accepted
      split at accepted
      · next zero =>
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha (agreement_left agree)
        have dv := (agree x⁻¹ (by simp)).1
        have unit : read (x⁻¹ * x - 1) = 0 := by rw [zero, closed.read_zero]
        rw [closed.read_sub _ _ (closed.mul _ _ dv dx) closed.one, closed.read_mul _ _ dv dx,
          closed.read_one, sub_eq_zero] at unit
        refine ⟨by subst ex; rfl, dv, ?_⟩
        change read x⁻¹ = (a.real read)⁻¹
        rw [← rx]
        exact eq_inv_of_mul_eq_one_left unit
      · cases accepted
  | .div a b, v, gs, accepted, agree => by
    cases ha : a.check? with
    | none => simp [Term.check?_div, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_div, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_div, ha, hb] at accepted
        split at accepted
        · cases accepted
        next divisorZero =>
        split at accepted
        · next residual =>
          simp only [Option.some.injEq, Prod.mk.injEq] at accepted
          obtain ⟨rfl, rfl⟩ := accepted
          obtain ⟨ex, dx, rx⟩ := Term.read_check closed a ha
            (agreement_left (agreement_left agree))
          obtain ⟨ey, dy, ry⟩ := Term.read_check closed b hb
            (agreement_right (agreement_left agree))
          have divisor := agree y (by simp)
          have dv := (agree (x / y) (by simp)).1
          have product : read (x / y * y - x) = 0 := by rw [residual, closed.read_zero]
          rw [closed.read_sub _ _ (closed.mul _ _ dv dy) dx, closed.read_mul _ _ dv dy,
            sub_eq_zero] at product
          have nonzero : read y ≠ 0 := fun zero => divisorZero (divisor.2.2.mp zero)
          refine ⟨by subst ex ey; rfl, dv, ?_⟩
          change read (x / y) = a.real read / b.real read
          rw [← rx, ← ry]
          exact eq_div_of_mul_eq nonzero product
        · cases accepted

end

/-- One sign claim of a sample in one context: the sign of a value, the sign
of an arithmetic expression together with its native value's reading, the
signs of further queries at the selected root of a checked descriptor, or a
packing record reached at the level adjoining a checked descriptor's root. -/
inductive Claim (parent : Context registry) where
  | sign (value : parent.Value) (expected : Int)
  | term (t : Term parent) (expected : Int)
  | selected (descriptor : Descriptor parent.Value Signature parent.sign parent.signature)
      (queries : List parent.Poly) (expected : List Int)
  | packing {descriptor : Descriptor parent.Value Signature parent.sign parent.signature}
      (entry : Packing descriptor)

/-- Build a packing record natively: check the joint signs of the
representative and of the original minus the representative at the selected
root, accepting only a zero difference. -/
@[expose] def Packing.build? {parent : Context registry}
    (descriptor : Descriptor parent.Value Signature parent.sign parent.signature)
    (original representative : parent.Poly) : Option (Packing descriptor) :=
  match descriptor.buildSigns [representative, original - representative] with
  | .ok signs =>
    match observed : signs.values.toList with
    | [sign, 0] => some ⟨original, representative, sign, signs, observed⟩
    | _ => none
  | .error _ => none

/-- Concatenate the obligations of two runs. -/
@[expose] def Obligations.append {parent : Context registry} (first second : Obligations parent) :
    Obligations parent :=
  ⟨first.guards ++ second.guards, first.replays ++ second.replays⟩

/-- Check one claim natively and return the obligations it reached: the
consulted value, or the selected-sign replay built for the queries. -/
@[expose] def Claim.check? {parent : Context registry} : Claim parent → Option (Obligations parent)
  | .sign a expected => if parent.sign a = expected then some { guards := [a] } else none
  | .term t expected =>
    match t.check? with
    | some (v, gs) => if parent.sign v = expected then some { guards := gs ++ [v] } else none
    | none => none
  | .selected d queries expected =>
    match d.buildSigns queries with
    | .ok signs =>
      if signs.values.toList = expected then some { replays := [⟨d, queries, signs⟩] } else none
    | .error _ => none
  | .packing entry => some { guards := Transport.Inventory.coefficients entry.original ++
      Transport.Inventory.coefficients entry.representative, replays := [entry.frozen] }

/-- Check every claim, concatenating the reached obligations in claim order. -/
@[expose] def check? {parent : Context registry} : List (Claim parent) → Option (Obligations parent)
  | [] => some {}
  | claim :: rest => do
    let first ← claim.check?
    let later ← check? rest
    return first.append later

/-- The meaning of a claim at an ordinary reader. A selected or packing claim
also requires the descriptor alone to determine one root under `read`. -/
@[expose] noncomputable def Claim.Holds {parent : Context registry} (read : parent.Value → ℝ) :
    Claim parent → Prop
  | .sign a expected => (SignType.sign (read a) : Int) = expected
  | .term t expected => read t.eval = t.real read ∧ (SignType.sign (t.real read) : Int) = expected
  | .selected d queries expected =>
    DescriptorRealized d read ∧
      ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper (d.raw.queries ++ queries)
        (d.raw.signs ++ expected)
  | .packing (descriptor := d) entry =>
    DescriptorRealized d read ∧
      ∀ x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs,
        entry.Equation read x

theorem Obligations.Satisfied.left {parent : Context registry} {first second : Obligations parent}
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : (first.append second).Satisfied read domain) : first.Satisfied read domain :=
  ⟨satisfied.1.mono fun a inside => by
      rcases List.mem_append.mp inside with guard | replay
      · exact List.mem_append_left _ (List.mem_append_left _ guard)
      · obtain ⟨r, member, found⟩ := List.mem_flatMap.mp replay
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, List.mem_append_left _ member, found⟩),
    fun replay member => satisfied.2 replay (List.mem_append_left _ member)⟩

theorem Obligations.Satisfied.right {parent : Context registry} {first second : Obligations parent}
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (satisfied : (first.append second).Satisfied read domain) : second.Satisfied read domain :=
  ⟨satisfied.1.mono fun a inside => by
      rcases List.mem_append.mp inside with guard | replay
      · exact List.mem_append_left _ (List.mem_append_right _ guard)
      · obtain ⟨r, member, found⟩ := List.mem_flatMap.mp replay
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, List.mem_append_right _ member, found⟩),
    fun replay member => satisfied.2 replay (List.mem_append_right _ member)⟩

/-- A closed reader satisfying the obligations reached by an accepted claim
satisfies the claim. -/
theorem Claim.holds {parent : Context registry} (claim : Claim parent)
    {obligations : Obligations parent} (accepted : claim.check? = some obligations)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (satisfied : obligations.Satisfied read domain) : claim.Holds read := by
  cases claim with
  | sign a expected =>
    simp only [Claim.check?] at accepted
    split at accepted
    · next same =>
      cases accepted
      have entry := satisfied.1 a (List.mem_append_left _ (List.mem_singleton_self a))
      exact entry.2.1.trans same
    · cases accepted
  | term t expected =>
    simp only [Claim.check?] at accepted
    split at accepted
    · next v gs traced =>
      split at accepted
      · next same =>
        simp only [Option.some.injEq] at accepted
        subst accepted
        have agree : Transport.Inventory.Agreement read domain parent.sign
            (fun x : ℝ => (SignType.sign x : Int)) (gs ++ [v]) := satisfied.1.mono
          fun _ inside => List.mem_append_left _ inside
        obtain ⟨evaluated, -, real⟩ := Term.read_check closed t traced (agreement_left agree)
        subst evaluated
        refine ⟨real, ?_⟩
        rw [← real]
        exact (agree _ (by simp)).2.1.trans same
      · cases accepted
    · cases accepted
  | selected d queries expected =>
    simp only [Claim.check?] at accepted
    split at accepted
    · next signs built =>
      split at accepted
      · next same =>
        cases accepted
        have realized := satisfied.2 _ (List.mem_singleton_self _)
        change ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper
          (d.raw.queries ++ queries) (d.raw.signs ++ signs.values.toList) at realized
        rw [same] at realized
        refine ⟨descriptor_realized d closed (satisfied.1.mono fun _ inside => ?_), realized⟩
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_singleton_self _,
          List.mem_append_right _ inside⟩)
      · cases accepted
    · cases accepted
  | packing entry =>
    simp only [Claim.check?, Option.some.injEq] at accepted
    subst accepted
    have agreement : Transport.Inventory.Agreement read domain parent.sign
        (fun x : ℝ => (SignType.sign x : Int)) entry.inventory := fun a inside => by
      apply satisfied.1 a
      rcases List.mem_append.mp inside with joint | stored
      · exact List.mem_append_right _ (by simpa using joint)
      · exact List.mem_append_left _ stored
    refine ⟨descriptor_realized _ closed (agreement.mono fun _ inside =>
      List.mem_append_left _ (List.mem_append_right _ inside)), fun x root => ?_⟩
    exact entry.realized closed agreement root

/-- A closed reader satisfying the obligations reached by an accepted run satisfies
every checked claim. -/
theorem holds {parent : Context registry} (claims : List (Claim parent))
    {obligations : Obligations parent} (accepted : check? claims = some obligations)
    {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (satisfied : obligations.Satisfied read domain) : ∀ claim ∈ claims, claim.Holds read := by
  induction claims generalizing obligations with
  | nil => intro claim member; cases member
  | cons first rest ih =>
    simp only [check?] at accepted
    cases checked : first.check? with
    | none => simp [checked] at accepted
    | some head =>
      cases later : check? rest with
      | none => simp [checked, later] at accepted
      | some tail =>
        simp only [checked, later, bind, Option.bind, pure, Option.some.injEq] at accepted
        subst accepted
        intro claim member
        rcases List.mem_cons.mp member with same | inside
        · subst same
          exact claim.holds checked closed satisfied.left
        · exact ih later satisfied.right claim inside

/-- A kernel-assembly packing record (`Algebraic.Packing`) at the native level
adjoining `d`: the record native arithmetic in the extension by `d` retains
for one packing, binding its original polynomial to the actual native
reduction and packed value. -/
@[expose] def Native {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature) : Type := by
  cases parent with
  | @pack E _ _ _ _ _ _ _ _ _ _ sign clean codec binding chain =>
    exact Algebraic.Packing (Algebraic.Context.adjoin (d : Descriptor E Signature sign binding) clean)

/-- The native reduction at the level adjoining `d`. -/
@[expose] def reduce {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature) :
    parent.Poly → parent.Poly := by
  cases parent with
  | @pack E _ _ _ _ _ _ _ _ _ _ sign clean codec binding chain =>
    exact (Algebraic.Context.adjoin (d : Descriptor E Signature sign binding) clean).reduce

/-- Route a retained native record into a tower packing record through
`Packing.ofAlgebraic`. -/
@[expose] def Native.toPacking {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature} :
    Native d → Packing d := by
  cases parent with
  | pack chain => exact Packing.ofAlgebraic chain d

/-- Retain the native record of packing `p` at the level adjoining `d`: the
native reduction, its scalar sign and the joint replay binding the original. -/
@[expose] def Native.build? {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature) (p : parent.Poly) :
    Option (Native d) := by
  cases parent with
  | @pack E _ _ _ _ _ _ _ _ _ _ sign clean codec binding chain =>
    exact
      let native := Algebraic.Context.adjoin (d : Descriptor E Signature sign binding) clean
      let r := native.reduce p
      Algebraic.Packing.build? native.reduce rfl [⟨r, native.signPoly r, rfl⟩] p

/-- The packing claims of retained native records. -/
@[expose] def Native.claims {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature}
    (entries : List (Native d)) : List (Claim parent) :=
  entries.map fun entry => .packing entry.toPacking

/-- A routed record's representative is the native reduction of its original
polynomial, not a caller-supplied representative. -/
theorem Native.reduced {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature} (entry : Native d) :
    entry.toPacking.representative = reduce d entry.toPacking.original := by
  cases parent with
  | pack chain =>
    obtain ⟨original, representative, -⟩ := Packing.ofAlgebraic_original chain d entry
    change (Packing.ofAlgebraic chain d entry).representative =
      reduce d (Packing.ofAlgebraic chain d entry).original
    rw [original, representative]
    exact Algebraic.Packing.reduced entry

/-- The native packed value a retained record binds, as a value of the
extension by `d`. -/
@[expose] def Native.value {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature} :
    Native d → (parent.adjoin d).context.Value := by
  cases parent with
  | pack chain =>
    exact fun entry => cast (congrArg Context.Value (Context.adjoin_native chain d).1).symm
      (Algebraic.Packing.value entry)

private theorem cast_apply {A B C : Type} (h : C = B) (f : A → B) (g : A → C)
    (same : HEq f g) (x : A) : cast h (g x) = f x := by
  subst h
  cases same
  rfl

/-- A retained record's value is the extension's native packing of its
original polynomial, the operation behind the extension's arithmetic. -/
theorem Native.value_eq {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature} (entry : Native d) :
    entry.value = (parent.adjoin d).pack entry.toPacking.original := by
  cases parent with
  | pack chain =>
    obtain ⟨original, -, -⟩ := Packing.ofAlgebraic_original chain d entry
    show cast _ (Algebraic.Packing.value entry) =
      ((Context.pack chain).adjoin d).pack (Packing.ofAlgebraic chain d entry).original
    rw [original, Algebraic.Packing.native entry]
    exact cast_apply _ _ _
      (Context.pack_spec chain d _ (Context.adjoin_some (.pack chain) d)) _

/-- A routed native record's claim, wherever it holds, equates at the selected
root the original polynomial with its native reduction, with the native sign. -/
theorem Native.holds {parent : Context registry}
    {d : Descriptor parent.Value Signature parent.sign parent.signature} (entry : Native d)
    {read : parent.Value → ℝ} (holds : (Claim.packing entry.toPacking).Holds read) :
    ∀ x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs,
      entry.toPacking.Equation read x ∧
        entry.toPacking.representative = reduce d entry.toPacking.original :=
  fun x root => ⟨holds.2 x root, entry.reduced⟩

end Sample

/-- Packing records at every level of a context's stored suffix, routed from
the native records retained at each level descriptor. -/
@[expose] def Origin.Packings.ofNative {context : Context registry}
    (records : ∀ {parent : Context registry},
      (d : Descriptor parent.Value Signature parent.sign parent.signature) → List (Sample.Native d))
    (origin : Origin context) : origin.Packings :=
  Origin.Packings.build (fun d => (records d).map Sample.Native.toPacking) origin

namespace Live

variable {base : BaseContext.PackedContext registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- One original live context of a nested sample: its requested operands, the
claims made in it, and the packing records reached at the levels of its stored
suffix. -/
structure Entry (registry : BaseContext.Registry) where
  owner : Context registry
  frame : Frame owner
  claims : List (Sample.Claim owner) := []
  packings : owner.origin.Packings := Origin.Packings.none owner.origin

/-- A nested sample input. -/
abbrev Nested (registry : BaseContext.Registry) := List (Entry registry)

/-- The live request of a nested input. -/
@[expose] def Nested.request (nested : Nested registry) : Request registry :=
  nested.map fun entry => ⟨entry.owner, entry.frame⟩

/-- Claims recorded in each original owner, at its request position. -/
abbrev Request.Claims (request : Request registry) : Type :=
  (index : Fin request.length) →
    List (Sample.Claim (request.owners[index.val]'(by simp [Request.owners])))

/-- The claims of a nested input at their request positions. -/
@[expose] def Nested.claims : (nested : Nested registry) → (Nested.request nested).Claims
  | [], index => nomatch index
  | entry :: _, ⟨0, _⟩ => entry.claims
  | _ :: rest, ⟨n + 1, valid⟩ => Nested.claims rest ⟨n, Nat.lt_of_succ_lt_succ valid⟩

/-- The owner-level packing records of a nested input at their request positions. -/
@[expose] def Nested.packings : (nested : Nested registry) → (index : Fin nested.request.length) →
    (nested.request.owners[index.val]'(by simp [Request.owners])).origin.Packings
  | [], index => nomatch index
  | entry :: _, ⟨0, _⟩ => entry.packings
  | _ :: rest, ⟨n + 1, valid⟩ => Nested.packings rest ⟨n, Nat.lt_of_succ_lt_succ valid⟩

/-- Check every owner's claims natively in one pass over the nested input,
keeping the obligations each owner's check reached, with its owner-level
packing records, at its request position. -/
@[expose] def Nested.check? : (nested : Nested registry) → Option nested.request.Obligations
  | [] => some fun index => nomatch index
  | entry :: rest =>
    match Sample.check? entry.claims, Nested.check? rest with
    | some first, some later => some fun
      | ⟨0, _⟩ => { sample := first, packings := entry.packings }
      | ⟨n + 1, valid⟩ => later ⟨n, Nat.lt_of_succ_lt_succ valid⟩
    | _, _ => none

theorem Nested.check?_eq : ∀ {nested : Nested registry} {owned : nested.request.Obligations},
    nested.check? = some owned →
      ∀ index, Sample.check? (Nested.claims nested index) = some (owned index).sample ∧
        (owned index).packings = Nested.packings nested index
  | [], _, _, index => nomatch index
  | entry :: rest, owned, accepted, index => by
    unfold Nested.check? at accepted
    split at accepted
    · next first later head tail =>
      cases accepted
      match index with
      | ⟨0, _⟩ => exact ⟨head, rfl⟩
      | ⟨n + 1, valid⟩ => exact Nested.check?_eq tail ⟨n, Nat.lt_of_succ_lt_succ valid⟩
    · cases accepted

/-- The nested exporter: check every owner's claims natively, then gather the
owners into one shared context with the ordered gather. Final-context claims
are checked there with `Sample.check?`. -/
@[expose] def Nested.export? (base : BaseContext.PackedContext registry)
    (nested : Nested registry) :
    Option (Collection base nested.request × nested.request.Obligations) :=
  match nested.check? with
  | none => none
  | some owners =>
    match nested.request.gather? base with
    | none => none
    | some collection => some (collection, owners)

/-- `Nested.export?` with the reconciled gather, which also accepts owners
requiring provider-key permutations. -/
@[expose] def Nested.exportReconciled? (base : BaseContext.PackedContext registry)
    (nested : Nested registry) :
    Option (Collection base nested.request × nested.request.Obligations) :=
  match nested.check? with
  | none => none
  | some owners =>
    match nested.request.gatherReconciled? base with
    | none => none
    | some collection => some (collection, owners)

/-- A successful export is an actual gather with natively accepted owner claims. -/
theorem Nested.export?_spec {base : BaseContext.PackedContext registry} {nested : Nested registry}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.export? base nested = some (collection, owned)) :
    nested.request.gather? base = some collection ∧ nested.check? = some owned := by
  unfold Nested.export? at exported
  split at exported
  · cases exported
  · next owners checked =>
    split at exported
    · cases exported
    · next result gathered =>
      cases exported
      exact ⟨gathered, checked⟩

/-- A successful reconciled export is an actual reconciled gather with natively
accepted owner claims. -/
theorem Nested.exportReconciled?_spec {base : BaseContext.PackedContext registry}
    {nested : Nested registry}
    {collection : Collection base nested.request} {owned : nested.request.Obligations}
    (exported : Nested.exportReconciled? base nested = some (collection, owned)) :
    nested.request.gatherReconciled? base = some collection ∧ nested.check? = some owned := by
  unfold Nested.exportReconciled? at exported
  split at exported
  · cases exported
  · next owners checked =>
    split at exported
    · cases exported
    · next result gathered =>
      cases exported
      exact ⟨gathered, checked⟩

/-- Owner claims hold at a reader realizing each owner's obligations through
its inclusion. -/
theorem Collection.ownerHolds {request : Request registry} (collection : Collection base request)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample)
    {read : collection.shared.input.context.Value → ℝ}
    {domain : collection.shared.input.context.Value → Prop}
    (closed : ∀ index : Fin request.length,
      let inclusion := collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩
      Transport.Closed (fun a => read (inclusion.value a)) (fun a => domain (inclusion.value a)))
    (owners : collection.OwnerRealized owned read domain) :
    ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
      claim.Holds fun a =>
        read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) :=
  fun index => Sample.holds (ownerClaims index) (ownerChecked index) (closed index) (owners index).1

/-- A packing record reached in the final context at the refreshed descriptor
of a selected root holds at that root's carried generator: the reader reads
the record's original polynomial at the carried value as its representative,
with the recorded sign. -/
theorem Collection.packed (collection : Collection base request)
    {read : collection.shared.input.context.Value → ℝ} (selected : collection.Selected read)
    {parent : Context registry} (root : Root parent)
    (descriptor : Descriptor parent.Value Signature parent.sign parent.signature)
    (selection : root.selection = .selected descriptor)
    {pre post : Request registry} (split : request = pre ++ rootRequest root ++ post) :
    ∃ (predecessor child : Frame collection.shared.input.context)
      (fresh : Descriptor collection.shared.input.context.Value Signature
        collection.shared.input.context.sign collection.shared.input.context.signature)
      (value : collection.shared.input.context.Value),
      collection.frames[pre.length]? = some predecessor ∧
      collection.frames[pre.length + 1]? = some child ∧
      predecessor.descriptors = [fresh] ∧ child.values = [value] ∧
      ∀ entry : Sample.Packing fresh, (Sample.Claim.packing entry).Holds read →
        entry.Equation read (read value) := by
  obtain ⟨predecessor, child, fresh, value, first, second, only, values, rooted⟩ :=
    selected root descriptor selection split
  exact ⟨predecessor, child, fresh, value, first, second, only, values,
    fun _ holds => holds.2 _ rooted⟩

/-- Reached final-context obligations are satisfied by a reader agreeing on
their guards and realizing their replays, as every exporter entry point gives. -/
theorem Sample.Obligations.satisfied_of {parent : Context registry}
    {reached : Sample.Obligations parent} {read : parent.Value → ℝ} {domain : parent.Value → Prop}
    (guards : Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) reached.guards)
    (replays : ∀ replay ∈ reached.replays, Transport.Inventory.Agreement read domain parent.sign
      (fun x : ℝ => (SignType.sign x : Int)) replay.inventory ∧ replay.Realized read) :
    reached.Satisfied read domain := by
  refine ⟨fun a inside => ?_, fun replay member => (replays replay member).2⟩
  rcases List.mem_append.mp inside with guard | reachedReplay
  · exact guards a guard
  · obtain ⟨replay, member, found⟩ := List.mem_flatMap.mp reachedReplay
    exact (replays replay member).1 a found

/-- Completeness of the nested exporter at any lawful canonical model of an
actual gather, ordered or reconciled. For final-context claims and owner claims
that the native checker accepts, one ordinary reader satisfies every law of
`Collection.realizeReplayWith` for exactly the obligations the checker reached,
and every claim holds: final-context claims at the reader, and each owner's
claims at the reader pulled back through that owner's retained inclusion. -/
theorem Collection.realizeClaimsWith {request : Request registry}
    (collection : Collection base request)
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    {reader : OwnerReader registry K}
    (model : Shared.Model (reader := reader) collection.shared following reference)
    (lawful : model.Lawful request.inventory)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, parameters, levels, packed, exported, selected, owners,
      replays⟩ :=
    collection.realizeReplayWith model lawful packings reached.replays owned reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, parameters, levels, packed, exported, selected, owners,
    satisfied, Sample.holds claims checked realized.closed satisfied,
    collection.ownerHolds ownerClaims ownerChecked
      (fun index => realized.ownerClosed ⟨index.val, by simp [Request.owners]⟩) owners⟩

/-- `Collection.realizeClaimsWith` for an actual ordered gather. -/
theorem Collection.realizeClaims {request : Request registry}
    (collection : Collection base request) (following : base.Realization)
    (produced : request.gather? base = some collection)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  classical
  let model := collection.model following following.reference.model produced
  exact collection.realizeClaimsWith model (model.lawful request.inventory) packings claims
    checked ownerClaims ownerChecked

/-- `Collection.realizeClaimsWith` for an actual reconciled gather. -/
theorem Collection.realizeReconciledClaims {request : Request registry}
    (collection : Collection base request) (following : base.Realization)
    (produced : request.gatherReconciled? base = some collection)
    (packings : collection.shared.input.context.origin.Packings)
    (claims : List (Sample.Claim collection.shared.input.context))
    {reached : Sample.Obligations collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample) :
    ∃ read : collection.shared.input.context.Value → ℝ,
      ∃ domain : collection.shared.input.context.Value → Prop,
      let target := collection.shared.input.context
      collection.shared.Realized following request.inventory
        (reached.guards ++ (collection.carried ++ collection.owned owned)) read domain ∧
      (∀ a, target.origin.Parameter (collection.shared.base_eq.symm ▸ following) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      collection.Exported read domain ∧ collection.Selected read ∧
      collection.OwnerRealized owned read domain ∧ reached.Satisfied read domain ∧
      (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  classical
  let model := collection.reconciledModel following following.reference.model produced
  exact collection.realizeClaimsWith model (model.lawfulReconciled request.inventory) packings
    claims checked ownerClaims ownerChecked

/-- Completeness after an enlargement of an ordered gather, from the ordered
canonical predecessor model (the reconciled case is
`Enlargement.realizeReconciledClaims_model`): claims checked in the enlarged target and owner claims hold
at the one reader of `Enlargement.realizeReplay_model`, which also satisfies
every law of `Enlargement.ModelRealized`, reads every target parameter as
positive, binds the target's levels and packing records, and realizes every
owner (`Collection.OwnerRealized`). -/
theorem Enlargement.realizeClaims_model {request : Request registry}
    {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original) (old : Shared.Model original.shared following reference)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (values : List original.shared.input.context.Value)
    (claims : List (Sample.Claim result.collection.shared.input.context))
    {reached : Sample.Obligations result.collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      let target := result.collection.shared.input.context
      result.ModelRealized old values
        (reached.guards ++ (result.collection.carried ++ result.collection.owned owned))
        read domain ∧
      (∀ a, target.origin.Parameter
          (result.collection.shared.base_eq.symm ▸ following.infinitesimal) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      result.collection.OwnerRealized owned read domain ∧
      reached.Satisfied read domain ∧ (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((result.collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, parameter, bound, packed, exported, selected, owners, replays⟩ :=
    result.realizeReplay_model old produced packings reached.replays owned values reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, parameter, bound, packed, exported, selected, owners, satisfied,
    Sample.holds claims checked realized.closed satisfied,
    result.collection.ownerHolds ownerClaims ownerChecked
      (fun index => realized.ownerClosed ⟨index.val, by simp [Request.owners]⟩) owners⟩

/-- `Enlargement.realizeClaims_model` from a reconciled canonical predecessor
model. -/
theorem Enlargement.realizeReconciledClaims_model {request : Request registry}
    {original : Collection base request}
    {following : base.Realization} {reference : Tower.Model (Context.ofBase base) K}
    (result : Enlargement original)
    (old : Shared.Model (reader := OwnerReader.reconciled following reference)
      original.shared following reference)
    (produced : original.enlarge? = some result)
    (packings : result.collection.shared.input.context.origin.Packings)
    (values : List original.shared.input.context.Value)
    (claims : List (Sample.Claim result.collection.shared.input.context))
    {reached : Sample.Obligations result.collection.shared.input.context}
    (checked : Sample.check? claims = some reached)
    (ownerClaims : request.Claims) {owned : request.Obligations}
    (ownerChecked : ∀ index, Sample.check? (ownerClaims index) = some (owned index).sample) :
    ∃ read : result.collection.shared.input.context.Value → ℝ,
      ∃ domain : result.collection.shared.input.context.Value → Prop,
      let target := result.collection.shared.input.context
      result.ModelRealized old values
        (reached.guards ++ (result.collection.carried ++ result.collection.owned owned))
        read domain ∧
      (∀ a, target.origin.Parameter
          (result.collection.shared.base_eq.symm ▸ following.infinitesimal) a →
        domain a ∧ 0 < read a) ∧
      target.origin.Bound read domain ∧ target.origin.Packed read domain packings ∧
      result.collection.Exported read domain ∧ result.collection.Selected read ∧
      result.collection.OwnerRealized owned read domain ∧
      reached.Satisfied read domain ∧ (∀ claim ∈ claims, claim.Holds read) ∧
      ∀ index : Fin request.length, ∀ claim ∈ ownerClaims index,
        claim.Holds fun a =>
          read ((result.collection.shared.maps.get ⟨index.val, by simp [Request.owners]⟩).value a) := by
  obtain ⟨read, domain, realized, parameter, bound, packed, exported, selected, owners, replays⟩ :=
    result.realizeReconciledReplay_model old produced packings reached.replays owned values
      reached.guards
  have satisfied : reached.Satisfied read domain :=
    Sample.Obligations.satisfied_of
      (fun a guard => realized.additional a (List.mem_append_left _ guard)) replays
  exact ⟨read, domain, realized, parameter, bound, packed, exported, selected, owners, satisfied,
    Sample.holds claims checked realized.closed satisfied,
    result.collection.ownerHolds ownerClaims ownerChecked
      (fun index => realized.ownerClosed ⟨index.val, by simp [Request.owners]⟩) owners⟩

end Live
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.holds

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeClaims

/-- info: 'Hex.RealClosure.Tower.Live.Collection.realizeReconciledClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.realizeReconciledClaims

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeClaims_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeClaims_model

/-- info: 'Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledClaims_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Enlargement.realizeReconciledClaims_model

/-- info: 'Hex.RealClosure.Tower.Live.Collection.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Live.Collection.packed

/-- info: 'Hex.RealClosure.Tower.Sample.Term.read_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Term.read_check

/-- info: 'Hex.RealClosure.Tower.Sample.Native.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Native.reduced

/-- info: 'Hex.RealClosure.Tower.Sample.Native.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Native.value_eq
