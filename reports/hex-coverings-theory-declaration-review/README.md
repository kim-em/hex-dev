# Covering theory declaration review

The review covers `HexCoveringsTheory` at source commit `a46356eb02`.

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt). Lake elaborates it with `lake lean` from the
repository root. The producer imports `HexCoveringsTheory`, its conformance
module, its proof probe examples, the downstream libraries `HexCADTheory` and
`HexRealTactic`, the conformance module of `HexCADTheory`, and the manual
chapter `HexManual.Chapters.HexCoverings`.

It selects the constants owned by the `HexCoveringsTheory` root and drops the
imported conformance and probe modules from the inventory. A private
declaration is classified by its user-facing name, so a handwritten private
helper is inventoried like a public one, and each row records whether it is
private. Each row records the incoming references from named constants across
the imported environment, including test and generated declarations. It also
records the transitive kernel axioms of each inventoried constant.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexCoveringsTheory` | 2,549 | 904 (278 private) | 17 (0 private) |

The [zero-reference dispositions](zero-references.md) give the evidence for
each of the 17. None is removed. They are supported by uses the inventory
cannot see, or by an exported contract:
- named `simp only` arguments and `@[simp]` rules;
- elaborator registration;
- a mutual `partial def` called through its compiled implementation;
- structure fields read by destructuring;
- SPEC-named theorems.

The executables `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`,
`HexCoverings.ReplayTime` and `HexCoverings.Sweep` are outside the producer's
import closure. Each links an executable, so importing them would rebuild
their native code. They refer to these `HexCoveringsTheory` declarations by
name, and every one of them is public:

- `Hex.Coverings.Chain.Kron.value`: `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`
- `Hex.Coverings.Chain.base`: `HexCoverings.ReplayTime`, `HexCoverings.Sweep`
- `Hex.Coverings.Tactic.Quote`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.bound`: `HexCoverings.ReplayProfile`, `HexCoverings.ReplayTime`
- `Hex.Coverings.Tactic.Quote.boundary`: `HexCoverings.Characterization`
- `Hex.Coverings.Tactic.Quote.cell`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.chain`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.cover`: `HexCoverings.ReplayProfile`, `HexCoverings.Sweep`
- `Hex.Coverings.Tactic.Quote.fact`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.known`: `HexCoverings.Sweep`
- `Hex.Coverings.Tactic.Quote.make`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.model`: `HexCoverings.Sweep`
- `Hex.Coverings.Tactic.Quote.node`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.op`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.point`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.resCerts`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.Quote.sample`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.ReifiedQF.value`: `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.counterexample`: `HexCoverings.Sweep`
- `Hex.Coverings.Tactic.listExpr`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.localReals`: `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.pairExpr`: `HexCoverings.ReplayProfile`
- `Hex.Coverings.Tactic.reifyQF`: `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.BPoly.spec`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.BasisSpec.pair`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.Cell.cover`: `HexCoverings.ReplayProfile`, `HexCoverings.Sweep`
- `HexCoveringsTheory.Covering.FamsOK.pair`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.Covering.FamsOK.single`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.Covering.Lifting.child`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.Covering.Lifting.fams`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.Covering.PtOK.count`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.McGood.order`: `HexCoverings.ReplayProfile`, `HexCoverings.ReplayTime`
- `HexCoveringsTheory.PathGood.sign`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.RootStack.count`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.RootStack.root`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.RootStack.same`: `HexCoverings.ReplayProfile`
- `HexCoveringsTheory.bound`: `HexCoverings.ReplayProfile`, `HexCoverings.ReplayTime`
- `HexCoveringsTheory.term`: `HexCoverings.Characterization`, `HexCoverings.ReplayProfile`

The counts depend on the import closure and on the producer's filter for
generated declarations. Anonymous examples, elaborator registration,
reductions and compiler substitution can leave no named reference. A named
reference can come from a test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
