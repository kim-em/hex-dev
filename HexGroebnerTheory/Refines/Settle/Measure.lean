/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Measure.Round
public import HexGroebnerTheory.Refines.Settle.Measure.Hull
public import HexGroebnerTheory.Refines.Settle.Measure.Reducers
public import HexGroebnerTheory.Refines.Settle.Measure.Closure

/-! Termination measures of F4 (part 2, round termination).

* `Settle.Round.next_wf`, `Settle.Round.not_chain`: rounds that either add a
  leading monomial outside the monomial ideal of the basis or keep the leading
  monomials and shrink the queue cannot go on forever.
* `Settle.Hull.reach_finite` (König's lemma) and
  `Settle.Reducers.hull_spec`: the monomials reachable from a finite seed
  through reducer supports form a finite set, depending only on the monomial
  order, the basis and the seed.
* `Settle.Closure.Run.exhausted_hull`: the closure loop of
  `SymbolicMatrix.prepareWith` with fuel at least the size of that set
  processes every queued monomial. -/

/--
info: 'HexGroebnerTheory.Refines.Settle.Round.next_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Round.next_wf

/--
info: 'HexGroebnerTheory.Refines.Settle.Reducers.hull_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Reducers.hull_spec

/--
info: 'HexGroebnerTheory.Refines.Settle.Closure.Run.exhausted_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Closure.Run.exhausted_hull
