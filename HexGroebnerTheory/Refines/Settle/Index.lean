/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Support
public import HexGroebnerTheory.Refines.Settle.Index.Minimal
public import HexGroebnerTheory.Refines.Settle.Index.Divisors
public import HexGroebnerTheory.Refines.Settle.Index.Columns
public import HexGroebnerTheory.Refines.Settle.Index.Find

/-! `Stable` lemmas for the reducer-index, support-scratch and column-map
primitives of F4 symbolic preprocessing, for the termination proof
`eventually_settled`.

Each primitive is stable on every workspace (no precondition): its result and
output values are functions of the projected input values, the arguments and
the flags, its charges are covered by an explicit requirement, and its only
failures under that requirement are hard representation caps. Each
postcondition `∃ s, P s ∧ …` carries the merged correctness facts of a run
from some workspace satisfying the precondition. Callers instantiate `P` with
the facts the continuation needs about the input (for example
`fun s => SupportValid s.support ∧ s.table = t`); the witness satisfies them,
so they transfer to the output through the carried facts.

* `resetSupport_stable`, `queueSupport_stable`, `sortSupport_stable`
  (`Settle.Index.Support`, with `Support.SupportValid` facts);
* `minimal_stable` (`Settle.Index.Minimal`, with `Index.minimal_spec`);
* `divisors_stable` (`Settle.Index.Divisors`, with `Index.divisors_answer`);
* `find_stable` (`Settle.Index.Find`, with `Index.find_answer`);
* `columnMap_stable` (`Settle.Index.Columns`, with `Columns.build_ok`).

The read-only scans keep work locally; `forIn_shift` and `fromZero_bound`
(`Settle.Index.Basic`) show such a loop, under a large enough bound, is a
shift by the starting work of a fixed run from zero. -/
