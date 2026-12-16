/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BisectionFrontier
public import HexOrderedFn.Infinitesimal
public meta import HexRealClosure.BisectionFrontier
public meta import HexOrderedFn.Infinitesimal

/-!
Elaboration-time checks of the bisection frontier: pending intervals, endpoint signs and close
roots for positive, negative and fractional scalings.
-/

namespace Hex.RealClosure.Bisection.Tests

private def pending (scalar : Rat) : Option (Array Bool) := do
  let head := DensePoly.scale scalar
    (linearFactor (-3 : Rat) * linearFactor 1 * linearFactor 2 * linearFactor 3)
  let initial ← Frontier.prepare? Sturm.orderSign head (-4) 4
  let result ← initial.refine?
  let quotient := DensePoly.scale scalar
    (linearFactor (-3 : Rat) * linearFactor 1 * linearFactor 3)
  return #[decide (result.nodes = 2), decide (result.removed = [2]),
    decide (result.head = quotient), decide (result.cells.length = 3),
    decide (result.chain.head == quotient),
    decide (result.cells.all fun cell => cell.count == 1),
    decide (result.cells.any fun cell => cell.lower == -4 && cell.upper == 0),
    decide ((select result.items).isNone)]

/-- info: some #[true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval pending 3

/-- info: some #[true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval pending (-3)

/-- info: some #[true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval pending (1 / 2)

private def close : Option (Array Bool) := do
  let epsilon : RationalFn Rat := RationalFn.X
  let sign := OrderedFn.Infinitesimal.sign OrderedFn.orderSign
  let head := linearFactor epsilon * linearFactor (2 * epsilon)
  let initial ← Frontier.prepare? sign head 0 1
  let result ← initial.refine?
  return #[decide (result.nodes = 6), decide (result.removed = []),
    decide (result.head = head), decide (result.cells.length = 7),
    decide (result.cells.any fun cell => cell.count == 2),
    decide ((select result.items).isSome),
    decide (result.chain.head == head)]

/-- info: some #[true, true, true, true, true, true, true] -/
#guard_msgs in
#eval close

private def retained : Option (Array Bool) := do
  let head := linearFactor (1 : Rat)
  let initial ← Frontier.prepare? Sturm.orderSign head 0 2
  let result ← initial.refine?
  return #[decide (result.nodes = 0), decide (result.removed = []),
    decide (result.cells.length = 1), decide (result.cells.all fun cell => cell.count == 1)]

/-- info: some #[true, true, true, true] -/
#guard_msgs in
#eval retained

private def multiple : Option (Array Bool) := do
  let head := linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2 * linearFactor 3
  let initial ← Frontier.prepare? Sturm.orderSign head (-4) 4
  let result ← initial.refine?
  let active := linearFactor (1 : Rat) * linearFactor 3
  return #[decide (result.nodes = 2), decide (result.removed = [0, 2]),
    decide (result.head = active), decide (result.cells.length = 3),
    decide (result.cells.any fun cell => cell.count == 0),
    decide (result.chain.head == active),
    decide ((result.cells.map (·.count)).sum = 2), decide ((select result.items).isNone)]

/-- info: some #[true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval multiple

private def rootFallback : Option (Array Bool) := do
  let epsilon : RationalFn Rat := RationalFn.X
  let sign := OrderedFn.Infinitesimal.sign OrderedFn.orderSign
  let active := linearFactor epsilon * linearFactor (2 * epsilon)
  let head := linearFactor (0 : RationalFn Rat) * active
  let initial ← Frontier.prepare? sign head (-1) 1
  let result ← initial.refine?
  return #[decide (result.nodes = 8), decide (result.removed = [0]),
    decide (result.head = active), decide (result.cells.length = 9),
    decide (result.cells.any fun cell => cell.count == 2),
    decide ((select result.items).isSome),
    decide (result.chain.head == active),
    decide ((result.cells.map (·.count)).sum = 2)]

/-- info: some #[true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval rootFallback

private def pendingMultiple : Option (Array Bool) := do
  let head := linearFactor (-3 : Rat) * linearFactor (-2) * linearFactor (-1) *
    linearFactor 1 * linearFactor 2 * linearFactor 3
  let initial ← Frontier.prepare? Sturm.orderSign head (-4) 4
  let result ← initial.refine?
  let active := linearFactor (-3 : Rat) * linearFactor (-1) * linearFactor 1 * linearFactor 3
  return #[decide (result.nodes = 3), decide (result.removed = [-2, 2]),
    decide (result.head = active), decide (result.cells.length = 4),
    decide (result.chain.head == active),
    decide (result.cells.all fun cell => cell.count == 1), decide ((select result.items).isNone)]

/-- info: some #[true, true, true, true, true, true, true] -/
#guard_msgs in
#eval pendingMultiple

/-- Every cell's cached count against a fresh preparation of its endpoints on
the frontier's final head, and no emitted point inside any cell. -/
private def recounted {sign : Rat → Int} (result : Frontier sign) : Bool :=
  result.cells.all fun cell =>
    (Sturm.prepare sign result.head (.finite cell.lower) (.finite cell.upper)).map
        Sturm.countPrepared == some cell.count &&
      result.removed.all fun r => !(cell.lower < r && r < cell.upper)

/- A root cut at `6` transports the earlier count-one cells `(0, 2)` and
`(2, 4)` of `(X - 1)(X - 3)(X - 5)(X - 6)` to the quotient. Transport is only
sound for cells disjoint from the cut: had the cut been at `1`, the cell
`(0, 2)` would keep count one over the quotient `(X - 3)(X - 5)(X - 6)`,
which has no root there. The frontier never transports the cell it cuts, and
each transported count agrees with a fresh recount. -/
private def transported : Option (Array Bool) := do
  let head := linearFactor (1 : Rat) * linearFactor 3 * linearFactor 5 * linearFactor 6
  let initial ← Frontier.prepare? Sturm.orderSign head 0 8
  let result ← initial.refine?
  let quotient := linearFactor (1 : Rat) * linearFactor 3 * linearFactor 5
  return #[decide (result.removed = [6]), decide (result.head = quotient),
    decide (result.chain.head == quotient),
    decide ((result.cells.map fun cell => (cell.lower, cell.upper, cell.count)) =
      [(0, 2, 1), (2, 4, 1), (4, 6, 1), (6, 8, 0)]),
    recounted result]

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval transported

/- Transport needs the cut outside the pending cell. On `(X - 1)(X - 3)`, the
cell `(0, 2)` has count one. Transported across a cut at `1` to the quotient
`X - 3`, it would keep count one, but a fresh recount gives zero, and
`recounted`'s check fails. The frontier never makes that transport. On
`(-2, 4)` it cuts the cell containing `1`, and the halves it counts on the
quotient agree with fresh recounts. -/
private def overlapping : Option (Array Bool) := do
  let head := linearFactor (1 : Rat) * linearFactor 3
  let quotient := linearFactor (3 : Rat)
  let cell : Cell Sturm.orderSign head := ⟨0, 2, 1⟩
  let stale := cell.transport quotient
  let fresh ← (Sturm.prepare Sturm.orderSign quotient (.finite stale.lower)
    (.finite stale.upper)).map Sturm.countPrepared
  let initial ← Frontier.prepare? Sturm.orderSign head (-2) 4
  let result ← initial.refine?
  return #[decide (stale.count = 1), decide (fresh = 0),
    decide (result.removed = [1]), decide (result.head = quotient),
    decide ((result.cells.map fun cell => (cell.lower, cell.upper, cell.count)) =
      [(-2, 1, 0), (1, 4, 1)]),
    recounted result]

/-- info: some #[true, true, true, true, true, true] -/
#guard_msgs in
#eval overlapping

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval [
  (do let f ← Frontier.prepare? Sturm.orderSign
        (DensePoly.scale 3 (linearFactor (-3 : Rat) * linearFactor 1 * linearFactor 2 *
          linearFactor 3)) (-4) 4
      let r ← f.refine?
      return recounted r) == some true,
  (do let f ← Frontier.prepare? Sturm.orderSign
        (linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2 * linearFactor 3) (-4) 4
      let r ← f.refine?
      return recounted r) == some true,
  (do let f ← Frontier.prepare? Sturm.orderSign
        (linearFactor (-3 : Rat) * linearFactor (-2) * linearFactor (-1) *
          linearFactor 1 * linearFactor 2 * linearFactor 3) (-4) 4
      let r ← f.refine?
      return recounted r) == some true,
  (do let f ← Frontier.prepare? Sturm.orderSign
        (linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2) (-4) 4
      let r ← f.refine?
      return recounted r) == some true,
  (do let f ← Frontier.prepare? Sturm.orderSign (linearFactor (1 : Rat)) 0 2
      let r ← f.refine?
      return recounted r) == some true,
  (do let f ← Frontier.prepare? Sturm.orderSign
        (linearFactor (1 : Rat) * linearFactor 3 * linearFactor 5 * linearFactor 6) 0 8
      let r ← f.refine?
      return recounted r) == some true]

end Hex.RealClosure.Bisection.Tests
