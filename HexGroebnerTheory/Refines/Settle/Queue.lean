/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Queue.Basic
public import HexGroebnerTheory.Refines.Settle.Queue.Install
public import HexGroebnerTheory.Refines.Settle.Queue.F4
public import HexGroebnerTheory.Refines.Settle.Queue.Rows

/-! `Stable` lemmas for the critical-pair queue, pair installation and the
multiplied pair rows, for the termination proof `eventually_settled`.

Every limit-dependent decision is pinned by a requirement computed from the
projected input:

* `select_stable` (`Settle.Queue.Basic`): `batchSize := queue.heap.size`, so
  the batch cap never stops the selection; it still stops at a priority change.
  `resolve_stable`, `push_stable`, `pop_stable` and `chain_stable` cover the
  heap and resolved-set operations and the chain criteria (through
  `divisors_stable`).
* `install_stable` (`Settle.Queue.Install`): one pair per earlier index on the
  Buchberger route; on the Gebauer–Möller route, `n` pairs and
  `n * (2 * (variables + 1)) + n` work after the eligibility-gap charge for the
  `n` considered indices, so the plan covers all of them (`fit ≥ n`) and the
  scan charge takes its bulk branch.
* The private `F4.install_stable`, `F4.unit_stable` and `F4.degree_stable`
  (`Settle.Queue.F4`, reached with `import all`): `F4.install` requires
  `basis := basis.size`.
* `prepare_stable` (`Settle.Queue.Rows`): `PairRows.prepare` for pairs with
  nonzero members in range (`PairsIn`), keeping the arena, the cache and the
  canonical basis valid (`RowsValid`), with `PairRows.Prepared`.

Postconditions keep the facts the next stable step needs (every property of
the arena and the scratch for the work-only operations, a valid arena for
installation) and the run itself (`Ran`) from a workspace satisfying the
caller's precondition (for example `Round.Carry` for installation), from which the merged run contracts
(`Queue.select_ok` via `Ran.selection`, `Coverage.install_inv`,
`Coverage.select_inv`, `Round.install_spec`, …) follow. -/

/--
info: 'HexGroebnerTheory.Refines.Settle.select_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.select_stable

/--
info: 'HexGroebnerTheory.Refines.Settle.install_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.install_stable

/--
info: 'HexGroebnerTheory.Refines.Settle.prepare_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.prepare_stable
