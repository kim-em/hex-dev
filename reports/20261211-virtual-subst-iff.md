# virtual_subst: biconditional as a scoped node

`Hex.RealFormula.Scoped.iff` is now a constructor. Before this change it was a
definition that unfolded to `(¬p ∨ q) ∧ (¬q ∨ p)` at reification time, so
`Kernel.nested` saw each side of `↔` twice and eliminated every quantifier
under it twice. Now `Kernel.Tree.iff` eliminates each side once, and
`Scoped.toPrenex` expands the node to the same prenex output as before.

## Measurement

`python3 scripts/bench/virtual_subst_routes.py --samples 4` ran on 2026-12-11.
This is the shared fresh-module harness: each run is pinned to one leased CPU
with no SMT sibling, the two arms of a pair run adjacently, and the AB/BA order
alternates. The host was shared and the run was release-quality, with no
validity exceptions.

The pair `QuadRoot-expanded-iff` compares two modules, each proving three
copies of SPEC example 2 by the reflection (nested) route:

- **Before** writes the goal as two implications. That reifies to the scoped
  tree that `↔` used to unfold to, so the kernel checks the old,
  doubly-eliminated decision.
- **After** writes the goal with `↔`, so the kernel checks the new
  `Tree.iff` decision.

| arm | module median | per goal |
|---|---|---|
| two implications (before) | 15.21 s | 5.07 s |
| `↔` node (after) | 12.30 s | 4.10 s |

The four paired deltas were −2.93, −2.93, −2.20 and −2.95 s per module, a
median of −0.98 s per goal. This is an end-to-end module difference: besides
the kernel's second elimination, the two-implication arm writes each operand
twice, so the reifier and its ring reflection also process twice the source. The
module's `.olean` shrinks from 658 kB to 347 kB.

In the same run, the other route pairs stayed within about 0.1 s per goal of
reflection, as in `reports/20261211-virtual-subst-precompile.md`.
