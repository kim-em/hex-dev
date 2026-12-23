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
each of the 17. They are supported by uses the inventory
cannot see, or by an exported contract:
- named `simp only` arguments and `@[simp]` rules;
- elaborator registration;
- a mutual `partial def` called through its compiled implementation;
- structure fields read by destructuring;
- SPEC-named theorems.

The inventory covers the import closure of the main library. It excludes the separate lint
target `HexCoveringsTheory.LintTests` and the four executables `HexCoverings.Characterization`,
`HexCoverings.ReplayProfile`, `HexCoverings.ReplayTime` and `HexCoverings.Sweep`. Their direct
references to `HexCoveringsTheory` were collected separately by elaborating each root module
with a command that records the constants its own declarations use. All of the referenced
constants are public.

- `HexCoverings.Characterization`: `Hex.Coverings.Tactic.ReifiedQF`, `Hex.Coverings.Tactic.localReals`, `Hex.Coverings.Tactic.reifyQF`.
- `HexCoverings.ReplayProfile`: `Hex.Coverings.Tactic.Quote`, `Hex.Coverings.Tactic.Quote.bpoly`, `Hex.Coverings.Tactic.Quote.cover`, `Hex.Coverings.Tactic.Quote.fact`, `Hex.Coverings.Tactic.Quote.make`, `Hex.Coverings.Tactic.Quote.op`, `Hex.Coverings.Tactic.Quote.rchain`, `Hex.Coverings.Tactic.Quote.resCerts`, `Hex.Coverings.Tactic.Quote.sample`, `Hex.Coverings.Tactic.Quote.witness`, `Hex.Coverings.Tactic.Quote.zpoly`, `Hex.Coverings.Tactic.ReifiedQF`, `Hex.Coverings.Tactic.listExpr`, `Hex.Coverings.Tactic.localReals`, `Hex.Coverings.Tactic.pairExpr`, `Hex.Coverings.Tactic.reifyQF`.
- `HexCoverings.ReplayTime` and `HexCoverings.Sweep` make no direct reference. They elaborate
  goals that run the `nra` tactic, which reaches the library through `evalNra`.

The counts depend on the import closure and on the producer's filter for
generated declarations. Anonymous examples, elaborator registration,
reductions and compiler substitution can leave no named reference. A named
reference can come from a test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
