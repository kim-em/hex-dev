# Real closure theory declaration review

The review covers `HexRealClosureTheory`: the umbrella module, its library modules and the
34 test modules listed in [testmods.txt](testmods.txt).

## Method

[audit.lean.txt](audit.lean.txt) imports `HexRealClosureTheory` and the test modules, and
writes one row per constant of a `HexRealClosureTheory` module: its name, its kind, its
module, whether Lean marks it as an internal detail, and the constants of `Hex*` modules that
its type and value name.

[closure.py.txt](closure.py.txt) reads those rows and computes the constants that its roots
reach through the type and value references. The roots are:

- the headline theorem `Tower.Context.roots_correct`, given on the command line below;
- every backticked name in the SPEC and the library README ([spec-names.txt](spec-names.txt));
- every word that the library's sources mark with one or two backticks, among them the names
  the meta code quotes to build a proof term ([quoted.txt](quoted.txt));
- the textual candidates of [attr.txt](attr.txt): the `@[command_elab]` elaborator
  `elaborate` of `ReprProviderTests`, `Context.signFacts`, and the sign-evidence readers
  and decoders that conformance code uses. Nine of the reader entries lack the trailing `?` of the reader's
  name (`Context.readEvidenceWith`, for `Context.readEvidenceWith?`) and resolve to no
  constant. The closure reaches each of those `?` readers from the other roots;
- every constant of a test module in [testmods.txt](testmods.txt). These constants are roots
  and are not themselves review candidates;
- every constant named by a Lean source outside the `HexRealClosureTheory/` directory: other
  libraries, conformance modules, adapters and probes. A one-component word counts only in a
  file that opens or enters the constant's namespace.

The committed lists are the exact inputs. They are textual candidates, extracted from the
sources at `ff22ccd15b`, before the docstrings and deletions of the Phase 6 changes, with

```
for f in $(git ls-tree -r --name-only ff22ccd15b HexRealClosureTheory/ | grep '\.lean$'); do
  git show ff22ccd15b:$f; done |
  grep -ohE '``?[A-Za-z_][A-Za-z0-9_.'"'"'?!]*' | sed 's/^`*//' | sort -u > quoted.txt
for f in HexRealClosureTheory/SPEC/hex-real-closure-theory.md HexRealClosureTheory/README.md; do
  git show ff22ccd15b:$f; done |
  grep -ohE '`[A-Za-z_][A-Za-z0-9_.'"'"'?!]*`' | tr -d '`' | sort -u > spec-names.txt
```

The first also picks up backticked words of comments and docstrings, which can only add
roots. A candidate that names no constant of the library roots nothing.
Because [quoted.txt](quoted.txt) is that extraction at `ff22ccd15b`, it still lists
`Suffix.prefixes_models`, since renamed `Suffix.prefixesModels`.

The audit was run from the repository root at `ff22ccd15b`, with `audit.lean.txt` copied to
`audit.lean`, `closure.py.txt` to `closure.py` and the root lists beside them:

```
lake env lean --run audit.lean          # writes dump.tsv
python3 closure.py dump.tsv . HexRealClosureTheory Hex.RealClosure Tower.Context.roots_correct \
  quoted.txt spec-names.txt attr.txt > outside.txt
```

The audit counts non-internal constants and leaves out the equation lemmas, matchers,
`proof_n` auxiliaries, `injEq`, `sizeOf_spec` and similar declarations that Lean generates.
Constructors and recursors are not counted either.

Some uses leave no constant in any term the audit reads:

- a `rfl` lemma used by `simp` or `dsimp`;
- a field read by dot notation in a file that does not open the namespace;
- a use inside an `example`, or inside a `#print axioms` check, with or without its
  `#guard_msgs` wrapper. None of these adds a constant to the environment.

Each constant outside the closure was therefore searched for by name across the repository,
both by its last component as a word and by its qualified name. The readers listed in
[dispositions.tsv](dispositions.tsv) are the findings of that search.

## Result

| Library | Constants | In the closure | Outside |
| --- | ---: | ---: | ---: |
| `HexRealClosureTheory` | 3334 | 2773 | 561 |

[outside.txt](outside.txt) lists the 561:

- 338 are declarations that the structure, inductive and definition commands generate:
  `casesOn`, `recOn`, `noConfusionType`, `congr_simp`, the constructor `elim`s and similar.
  The audit's filter does not remove these, and they need no action.
- 223 are handwritten or derived declarations. [dispositions.tsv](dispositions.tsv) gives each
  one a disposition and its evidence:

| Disposition | Count |
| --- | ---: |
| keep-api | 187 |
| field | 16 |
| generated | 7 |
| delete | 8 |
| privatize | 5 |

**keep-api.** The declaration is public API. Each row names its evidence:

- a used member of a lemma family, such as a homomorphism's `map_add`/`map_mul` set or a
  `toValue_*` set;
- a name stated in the module docstring, the SPEC or `HexRealClosure/OVERVIEW.md`;
- a `@[simp]` lemma;
- a use in an `example` or a test, which the row cites by module and line;
- a `#print axioms` check;
- a reader in `adapters/` or `conformance/`;
- for a lemma with no use, the public operation it characterises: its correctness, inversion
  or filter-form statement. Five rows are of this kind, and a sixth, `Yun.remaining`, occurs
  in the statement of the public `Invariant.loop_weight`.

**field.** The declaration is a structure field, and the row names where the structure is
built and read. Two kinds of field are kept although nothing reads them by projection:

- `Shared.Realized.coherent` and `Shared.Realized.baseFixed` are laws of a public conclusion
  structure. The SPEC promises that the exported reader satisfies every owner law of
  `Shared.Realized`, and both theorems that build the structure prove them.
- The six fields of `KernelReplay.FiniteData.Reconstruction` outside the closure belong to
  the result of
  `FiniteData.reconstruct`. That function, `NativeChain.reconstruct` and
  `NativeChain.reconstructModels` are kept as the deferred native reconstruction contract of
  issue #11889. `NativeChain.reconstructModels` is `unsafe` and has no caller.
  `NativeChain.reconstruct` is called only by `reconstructModels`. `FiniteData.reconstruct`
  is called by `NativeChain.reconstruct` and by the proof probe
  `bench/HexRealClosureTheory/ProofProbe/Examples.lean`, which checks that it rejects an
  unsaturated discovery.

**generated.** These are declarations generated by Lean that the audit's filter keeps:

- `brecOn.eq` and `brecOn.go` of the inductives `Chain.Realization`,
  `RealChain.Realization` and `Inclusions.Models`;
- `decEq` from `deriving instance DecidableEq for Except`. `ExceptDecidableEq` now defines
  the explicit exposed instance `Except.instDecidableEqExposed` instead, so this `decEq` no
  longer exists.

**delete.** After these eight deletions, no source outside `reports/` refers to any of them:

- `Expression.candidate_mul_eq_one_of_split`, which `candidate_mul_eq_one_of_nonzero`
  supersedes. Its `#print axioms` check goes with it.
- `Expression.cofactor_root`, used only by the previous one.
- `Expression.cofactor_squarefree`, which is `(cofactor_laws a ha).1`.
- `Transport.node_rows`, an unused `rfl` lemma. Its `#print axioms` check goes with it.
- `Rebinding.canonical_eq_source`, an unused corollary of `Root.canonical_unique`.
- `Yun.check_product_real`, the unused real specialisation of `check_product_map`.
- The fields `FiniteData.Discovery.requests` and `FiniteData.Support.requests`, which are
  written but never read. The `requests` accumulator of `collectSupport.go` existed only to
  fill its field and goes with it. `collectDependencies.go` keeps its accumulator, because
  its trace line reports the inserted count.

The `reports/` directory keeps earlier declaration-review data of other libraries that names
`candidate_mul_eq_one_of_split` and `cofactor_root`. That data records those reviews and is
not changed here.

**privatize.** Five lemmas are used only inside their own module, so they are made private:

- `LocalSign.sign_eq_of_rootFree`;
- `Tower.Inclusion.Model.fieldHom_value`;
- `Union.adjoin_finite`;
- `Yun.loop_bound_map`;
- `Yun.remaining_succ`.

Making `Yun.loop_bound_map` private also removes its `#print axioms` check. The public
`Yun.decompose_bound`, which it proves, keeps its own check.

## Private declarations

[SPEC/design-principles.md](../../SPEC/design-principles.md) (lines 285-290) asks for a
docstring on every private helper that encodes an invariant, an algorithmic choice or a
non-trivial specification, and exempts routine private plumbing.
[private.tsv](private.tsv) reviews the private declarations against that rule. It has one
row for each of the 641 private declarations, other than `private initialize`, of
`HexRealClosureTheory/` (569), `adapters/HexRealClosureTheory/` (9),
`conformance/HexRealClosureTheory/` (41) and `conformance/KernelReplay/` (22). It also has one
row for each of the four deleted declarations.
Each row gives the declaration's location, its disposition and, for a routine row, the
reason it is routine. The six `private initialize` declarations, which register environment
extensions used as caches, are not rows: five are in `HexRealClosureTheory/` and one in
`conformance/KernelReplay/`.

| Disposition | Count |
| --- | ---: |
| routine: fixture/test | 234 |
| routine: aux step | 98 |
| routine: trivial getter/abbrev | 15 |
| routine: unfolding/rfl/simp lemma | 3 |
| documented (existing docstring) | 61 |
| documented (docstring added) | 230 |
| deleted: no use | 4 |

- **fixture/test** rows are declarations of a test or conformance module. Twenty-six of
  them already have a docstring.
- **aux step** rows are proof helpers. Each row names the public declarations whose proofs
  they serve.
- **trivial getter/abbrev** rows are accessors, abbreviations, dependent casts, `Expr`
  wrappers and short checks.
- **unfolding/rfl/simp** rows are lemmas proved by `rfl` or a single `simp`.
- **documented** rows are the remaining private declarations, and each of them has a
  docstring. In some cases the docstring replaces an existing `--` comment.

Every aux step, getter and unfolding row was checked by hand against one test, reading its
body. A row stays routine only if it is pure plumbing: a cast or transport, an unfolding, an
arithmetic or list fact, or a step that only restates its parent's hypotheses. A row is
documented if it specifies the guard or result of a named operation, fixes an order, offset or
convention that other code reads, is relied on by a soundness lemma for its meaning, or encodes
a choice such as a transparency setting, fuel, an ordering or a fast path. Doubtful rows are
documented. The reason column of each routine row says why it is routine.

Ordinary imports hide private names; `import all` makes them available in the importing
module's private scope. The four deleted declarations had no use in their own file, or in any
other file of the four trees. Their locations are given at `cceea3368f`:

- the two `prefixContext` abbreviations of `GatherTests` and `BaseFactoryTests`;
- `compare_eq` and `compare_gt` of `Sample`.

## Phase 6 criteria

The exit criteria of [PLAN/Phase6.md](../../PLAN/Phase6.md), with their evidence:

- **Mathlib linter.** [LintTests.lean](../../HexRealClosureTheory/LintTests.lean) ends with
  `#lint- docBlame docBlameThm in HexRealClosureTheory`. That command runs every default
  linter, `docBlame` and `docBlameThm` on the declarations of the library's modules. The
  `HexRealClosureTheoryLintTests` library builds the file (`ci: lib`). The
  library and its adapters, conformance, kernel-replay and bench sources build without
  linter warnings.
- **Docstrings.** `docBlame` and `docBlameThm` cover the public declarations. Private
  declarations are covered by the review under "Private declarations" above.
- **Dead declarations.** The public constants are reviewed in
  [dispositions.tsv](dispositions.tsv) and the private ones in [private.tsv](private.tsv).
  Every declaration with no use is deleted, except public characterising lemmas of public
  operations (listed in [dispositions.tsv](dispositions.tsv) with their operation) and the
  #11889 contract described under **field** above.
- **Performance regression.** Not applicable. `HexRealClosureTheory` has no benchmarked
  computational path and no benchmark baseline: `bench/HexRealClosureTheory/` holds only the
  proof probe. Its executable definitions are thin wrappers over `HexRealClosure` operations,
  such as `Context.quotientCompare` and `Context.decodeEvidenceWith`, and its meta code,
  including the deferred kernel-proof generator of
  [#11889](https://github.com/kim-em/hex-dev/issues/11889), runs while proofs are elaborated.
  The SPEC asks for no timing sweeps of ordinary theorem applications.
- **Native computation.** None of the library, adapters, conformance, kernel-replay or bench
  sources uses `native_decide`, `implemented_by`, `@[extern]` or `axiom`, as the SPEC requires
  ("No `native_decide`, introduced axiom or trusted oracle is permitted"). The kernel-replay
  audit `auditedAxioms` accepts only `propext`, `Classical.choice` and `Quot.sound`.
- **Lean-checked claims.** Every exposed claim is a Lean theorem, including the real closedness
  of the tower union (`Union.realClosed`). No claim relies on an external oracle. The library
  makes no irreducibility claim: its towers carry no irreducibility hypothesis.

`HexRealClosureTheory/` raises no `maxHeartbeats`. Raised limits remain only in six
kernel-replay modules under `conformance/KernelReplay/`.

The SPEC contracts still open are carried in
[reports/deferrals/HexRealClosureTheory.md](../deferrals/HexRealClosureTheory.md).
