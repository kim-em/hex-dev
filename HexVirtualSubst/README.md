# HexVirtualSubst

Mathlib-free quadratic virtual substitution over the shared
[`HexRealFormula`](../HexRealFormula/README.md) language. The
[SPEC](../SPEC/Libraries/hex-virtual-subst.md) defines the contract.

The eliminator runs on the list kernel form of formulas, so the same
definitions are evaluated by compiled code and by `decide +kernel`. The
eliminated variable is always the last coordinate.

```lean
import HexVirtualSubst

open Hex.VirtualSubst Hex.RealFormula

-- ∀ x y, x² + y² ≥ 2*x*y, as a prefix and a list-form matrix of arity 2.
#guard Kernel.decide? [.forallReal, .forallReal]
  (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .ge) == some true

-- ∃ x, a*x > 1 with free a: the output holds exactly when a ≠ 0.
#eval Kernel.elim 1 (.atom [([1, 1], 1), ([0, 0], -1)] .gt)
```

- `testPoints n φ` is the complete guarded elimination set: `−∞`, and for every
  distinct atom polynomial its quadratic roots `(-b ± √D)/(2a)` (guarded by
  `a ≠ 0 ∧ D ≥ 0`), its linear root `-c/b` (guarded by `a = 0 ∧ b ≠ 0`), and the
  interval immediately right of each root.
- `substitute n t φ` applies the finite-root, root-plus-ε and negative-infinity
  sign tables, producing integer-polynomial atoms only.
- `Gauss.eliminate?` tries each top-level equation `b*x + c = 0` with `b` a
  nonzero integer (`Gauss.linear?`), within a shared capped work estimate,
  until one's output fits the size checks. `Gauss.substFormula` substitutes
  `x := -c/b` exactly at any degree, scaling each atom by an even power of `b`.
  The eliminator tries a pivot before the degree check.
- `Kernel.elimSet` restricts the elimination set to the finite roots of a
  top-level equation (`Kernel.rootPoints`) when one of its coefficients in the
  eliminated variable is a nonzero constant (`Kernel.nonvanishing`), and is
  `testPoints` otherwise.
- `Order.order` ranks the coordinates of a block of like quantifiers, a Gauss
  pivot first and then the least degree; `Formula.swap` exchanges two
  coordinates. `Kernel.qe` eliminates each block in that order.
- `Kernel.elim`, `Kernel.elimForall`, `Kernel.qe` and `Kernel.decide?` are the
  budgeted list-form entry points; `Kernel.nested` and `Kernel.decideTree`
  eliminate quantified subformulas under connectives, innermost first, and each
  side of a `Tree.iff` once; `elim` and `qe` are the public `QF` and
  `Prenex` wrappers. Declines carry a stable `Reason` such as
  `degreeExceeded coordinate degree bound`. Atoms are normalized before the
  degree check, and each `Budget` field limits one elimination step.

- `Kernel.checkElim`, `Kernel.checkPrefix` and `Kernel.decideCert` check
  certificates: a proposed output per quantifier, in prefix order, is accepted
  when it is within the node and term budgets and is the regenerated exact
  output or equivalent to it by the sign truth table over its distinct
  normalized polynomials, within `maxRows` rows. `Kernel.failure` diagnoses a
  rejection. A proposal's trace first rewrites the exact output by checked
  folding, rational scaling and guard-local identities. `produce` is the
  untrusted reference producer (repeated conjuncts and disjuncts removed,
  constants folded).
- `Kernel.checkRefute`, `Kernel.proveForall` and `Kernel.refuteSentence` check
  refutations: exact elimination steps, disjunction splits, and leaves closing
  a branch by a `false` conjunct, a sign clash, or a linear combination with
  squares. `produceRefute` is the reference producer.

The equivalence theorems are in `HexVirtualSubstTheory`. Fixtures are emitted
by `conformance/HexVirtualSubst/EmitFixtures.lean` and checked against pinned
Z3 by `scripts/oracle/virtual_subst_z3.py`; compiled benches are in
`bench/HexVirtualSubst/Bench.lean`.
