# HexRealClosure declaration review

The inventory is taken at source commit `349a2f35d4`.

The [compiled inventory](declaration-use.json) comes from [audit.lean.txt](audit.lean.txt),
which Lake elaborates with `lake lean` from the repository root. The producer imports the
modules of the reverse import closure of the 110 `HexRealClosure` modules: the libraries
`HexRealClosureTheory`, `HexRealCoefficients`, `HexRCF`, `HexRealTactic` and `KernelReplay`,
the `HexRealCoefficientsSamples` adapter library, the example module
`RealClosureConsumer.Tower`, their conformance and test modules, the `HexRealClosure`
conformance and bench modules, and the manual chapters that import the library. It does not
import the `HexManual` umbrella, which only assembles the chapters with `{include}`, or the
modules that define their own `main`: the roots of the Lake executable targets listed below,
the manual renderer `Main`, and the standalone script
`scripts/bench/RealClosureSignatures.lean`.

The producer inventories only the constants of the 110 library modules. The conformance,
bench and test modules that share the `HexRealClosure` prefix are treated as users. A
private declaration is classified by its user-facing name, so a handwritten private helper
is inventoried like a public one, and each row records whether it is private. Each row
counts the incoming references from named constants across the imported environment,
including test and generated declarations, and lists the modules they come from. It also
records the transitive kernel axioms of each inventoried constant.

Each row of the inventory has the fields `name`, `module`, `kind`, `line` (of the
declaration range), `generated`, `private`, `userCount` (the number of named constants that
reference it), `userModules` (their modules, without repetition) and `axioms`. The names of
the users are not recorded: the rows hold 433,756 declaration-to-declaration references, and
listing them would make the file about 32 MB. Every disposition that depends on its users
concerns a constant with no user, apart from the two removed declarations whose users are
given in the dispositions. To regenerate the full lists, check out `349a2f35d4`, which
contains neither the producer nor this directory, create
`reports/hex-real-closure-declaration-review/`, copy `audit.lean.txt` from this change into
it, replace its line `("userCount", toJson users.size),` by
`("users", toJson (users.map Name.toString)),`, and elaborate it from the repository root with
`lake lean reports/hex-real-closure-declaration-review/audit.lean.txt`.

| Library | Constants | Source-located | Source-located with zero named users |
| --- | ---: | ---: | ---: |
| `HexRealClosure` | 6,887 | 2,308 (158 private) | 254 (13 private) |

The source-located constants are the rows that have a declaration range and pass the
producer's filter, which drops internal names, auxiliary recursors, `noConfusion`, matchers,
constructors and recursors. The [zero-reference dispositions](zero-references.md) give the
evidence for each of the 254, grouped by reason.

Two kinds of use can leave no reference in the inventory. A quoted name (``` ``n ```) is a
`Name` literal. When `simp` rewrites with a lemma proved by `rfl`, its
`implicitDefEqProofs` option (on by default) lets it omit the proof of that step, so the proof
term need not mention the lemma. Five private `rfl` lemmas named in a `simp` call of their own
module have no user in the inventory.

The inventory covers the import closure of the producer. It excludes the roots of the 28 Lake
executable targets in the reverse closure (`HexRCF.InverseFixture` and 27 `HexRealClosure` bench and
conformance drivers, among them `HexRealClosure.Bench`) and anonymous
`#guard` and `example` commands. A missed reference of this kind can only make a used
constant look unused, so every zero-reference constant was also searched for by name in
the whole repository, by fully qualified name and by its last component, and every use
found is recorded in the dispositions. A line of the SPEC, the overview, the manual or
another module counts as evidence only when it names the constant with a qualifier that
matches the constant's namespace, so that a lemma of the same last name in another namespace
is not mistaken for it. In the constant's own module docstring, the bare name suffices.

The axiom union of the inventory is `propext`, `Classical.choice` and `Quot.sound`.

## Private helpers

The inventory has 158 private source-located declarations: 115 theorems, 41 definitions and
2 inductive types. This change makes `BaseTower.bindings_empty` private as well.

Of the 115 theorems, 47 are private proofs named `…_proof`, 2 of them with docstrings: 45
are the proofs of the public theorem of the same name without the suffix, which carries the
docstring, `invZero_proof` is the proof of `Algebraic.Element.inv_zero`, and
`swap_value_proof` is the rewriting step shared by the `swap` lemmas of `BaseEvaluate`. Of the
other 68 theorems, 7 carry docstrings. The remaining 61 are routine rewriting and bookkeeping
steps (unfolding equations, list and cast lemmas, and the exchange-word lemmas of
`BaseTower`) and are exempt from the docstring requirement.

Of the 43 private definitions and inductive types, 3 have docstrings at the inventory commit,
and the 9 that encode an invariant or a choice of algorithm require docstrings and have them:
`BaseTower.word`, `Tower.CatalogItem`, `Tower.Catalog.find`, `Tower.findCachedRoot`,
`BaseContext.FieldEmbedding.Cleared`, `Tower.Sample.between`, `Tower.Sample.sectors`,
`Tower.Sample.matchesRegion` and `Tower.descriptorDecEq`. The other 31 are exempt:

- 8 `local notation` abbreviations in `FactOperations`, `ReplayOperations` and
  `InverseReplay`;
- 5 private structure fields: `BaseContext.Catalog.entries`, `Tower.Catalog.base`,
  `Tower.Catalog.entries`, `Tower.CatalogItem.digest` and `Tower.CatalogItem.context`;
- the private `DecidableEq` instance of `TowerIdentity` and the structural decision
  procedure `Tower.replayDecEq` behind it;
- 16 small loops, getters and predicates: `Tower.findInclusion`,
  `BaseContext.Catalog.findPrefix`, `Tower.readKeysLoop`, `Tower.readKeys`, the two `require`
  functions of `BaseJson` and `TowerContext`, `BaseContext.Chain.realPrefix`,
  `Tower.Live.mapRaw`, and `Tower.Sample.afterCuts`, `bounded`, `leftRay`, `rightRay`,
  `sameEndpoint`, `requested`, `requestedCut` and `sameRoot`.

## Lint

`HexRealClosureTheory.LintTests` runs Batteries' `#lint- only … in HexRealClosure` with 15
explicitly selected linters: `deprecatedNoSince`, `docBlame`, `impossibleInstance`,
`nonClassInstance`, `simpComm`, `synTaut`, `unusedHavesSuffices`, `defsWithUnderscore`,
`tacticDocs`, `tacticAlt`, `subsetDotNotationLinter`, and four scoped copies
`realClosureDocBlameThm`, `realClosureSimpNF`, `realClosureStructureInType` and
`realClosureUnusedArguments`, declared `@[env_linter disabled]` so that they run only when
selected. `HexRealClosure` has no Batteries dependency, so it cannot carry `@[nolint]`; the
copies carry the exclusions instead:

- `docBlameThm` skips the generated `ofNat_ctorIdx` theorems and the three `ext_iff`
  theorems that `@[ext]` generates from `Algebraic.Element.ext`, `BaseContext.Element.ext`
  and `BaseContext.Polynomial.ext`.
- `simpNF` skips the generated constructor injectivity equations `injEq`.
- `structureInType` skips `BaseContext.Catalog` and `Tower.Catalog`, whose private fields
  the linter looks up under their public names, and `BaseContext.RealContext.Step`. All of
  `Step`'s fields are propositions, but it is data: the providers passed to
  `RealPrefix.extend?` and the constructed catalogs return it inside `Option`.
- `unusedArguments` skips `Yun.decompose` and `Yun.check`. Their order instances are
  unused on purpose: they are the characteristic-zero precondition.

The run reports no findings in 2575 declarations with 15 linters.

## Native computation

The library contains no `native_decide`, `@[extern]`, `@[implemented_by]`, `axiom` or
`sorry`, and it calls no external process. Its two `@[csimp]` theorems,
`BaseContext.PackedContext.extend_eq_impl` (`HexRealClosure/BaseContext.lean:449`) and
`Isolation.Route.complete_eq_impl` (`HexRealClosure/IsolationRoots.lean:226`), replace a
definition by a proved-equal implementation.

## Irreducibility and field claims

The library's field instances are on rational function fields and their packed carriers:
`BaseContext.towerData` builds the iterated rational function field over `Rat` with its
`Lean.Grind.Field` structure, `BaseContext.towerField` exposes it on `BaseContext.BaseTower`
(`HexRealClosure/BaseTower.lean:36–49`), and the anonymous `Lean.Grind.Field` instances on
`RealPrefix.Carrier` and `PackedContext.Carrier` (`HexRealClosure/BaseContext.lean:729` and
`858`) return the field instance of the packed carrier.

For the extension by a selected real root of a defining polynomial, the irreducibility
criterion does not apply. Its elements (`Algebraic.Element` and `Element`) have `Inv` and
`Div` instances (`HexRealClosure/Algebraic.lean:741–742`,
`HexRealClosure/Element.lean:193–194`) but no field instance, the library never requires or
asserts that a defining polynomial is irreducible, and the zero test of a tower element goes
through sign determination (Ben-Or–Kozen–Reif) at the selected root.

## Performance

There is no committed Phase-6 benchmark baseline for this library on this harness, so the
comparison is pinned to `dab03cf584`, the `main` commit before any Phase-6 edit. It compares
`hexrealclosure_bench` at that commit with the build at `1486aa01c1`, the Phase-6 source of
this change before the docstrings of the private helpers were added. The protocol, the
results and the comparison of the generated code of `1486aa01c1` with the final source,
through `7419f591ab` and `e2365989a4`, are in
[hex-real-closure-phase6-comparison](../bench-results/hex-real-closure-phase6-comparison/).
All 24 registrations pass, one of them after its single unchanged rerun. No result hash
differs between the arms.

## Removed and made private

- Removed `Tower.Sample.Partition.sector?_success` and `Tower.Sample.Family.sector?_success`.
  Each is implied by the `sector?_none` theorem of the same structure, which characterises
  when `sector?` returns `none`.
- Removed the definition `Tower.Inclusion.extendBase`, which has no caller; its only other
  occurrence at the inventory commit is the `TowerInclusion` module docstring
  (`HexRealClosure/TowerInclusion.lean:19`). Its removal leaves `Tower.Conversion.extendBase_context` without
  a user, and the removal of that leaves `Tower.Conversion.extendBase` used only by its own
  `Conversion.extendBase._sunfold`; both are removed as well.
- Made `BaseContext.BaseTower.bindings_empty` private. Its only use is a `simp only` call in
  the same module.
