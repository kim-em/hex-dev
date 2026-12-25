# CI doctrine

Normative rules for every GitHub Actions workflow under
`.github/workflows/`. Read this before editing any workflow file or
adding a new one.

The rules in this file are tight on purpose. CI for this repository
is shared with several other repositories under the same personal
account; a fan-out here pushes queue waits up to a day across all
of them. The rules below cap that exposure at the source.

## Triggers

Every workflow uses **exactly** this trigger shape:

```yaml
on:
  push:
    branches: [main]
  pull_request:
  # plus workflow_dispatch: where useful
```

The bare `on: [push, pull_request]` form is forbidden. It fires
twice on every PR commit (once for the push event, once for the
pull-request synchronize event) and once on every push to every
agent/feature branch even before a PR exists. Restricting `push:` to
`main` and relying on `pull_request:` for everything else makes each
PR commit fire each workflow exactly once.

`workflow_dispatch:` is allowed wherever an ad-hoc manual run is
useful (currently the consolidated `ci.yml`).

Other triggers (`schedule:`, `repository_dispatch:`, `release:`,
`merge_group:`) are case-by-case; they must be documented in the
workflow file with a comment explaining why they're justified.
`ci.yml` has one daily `schedule:` run on `main`, the nightly tier of
§ Tiers. It holds the checks taken off every pull request and `main` push
to keep their latency down (the unfiltered bench verify with the ECM
factor-policy replay, and HexManual), so they still run at least daily
on the default branch. It is one run per day on one runner, outside the
pull-request queue, and it saves no caches.
`merge_group:` is **not** in use on this repo: GitHub's merge queue
is unavailable on the personal-account plan that owns the repo, so
adding a `merge_group:` trigger would just be dead configuration.
Revisit if the account ever moves to a plan that supports the queue.

## Concurrency

Every workflow MUST set:

```yaml
concurrency:
  group: ${{ github.workflow }}-${{ github.ref }}
  cancel-in-progress: true
```

The group is `<workflow>-<ref>` so different workflows don't cancel
each other but repeated commits to the same branch do. Without this,
agent branches that re-push during a session leave a tail of queued
runs that will all eventually pick up runners — pure waste.

`cancel-in-progress: true` is the default the project wants; do not
flip it to `false` without a documented reason. Conformance "almost
finished" on a now-superseded commit is not worth keeping.

`ci.yml` documents three deviations.

- It cancels in progress only for pull requests: a `main` run must finish to
  save the build cache and publish the Lake artifact cache, and merges arrive
  faster than a cold build.
- Every `main` push gets its own group (`<workflow>-main-<run id>`). A group
  keeps only its newest pending run, so with one shared `main` group each
  merge replaced the pending run, the replacement went to the back of the
  hosted queue behind every pull request, and `main` almost never ran or saved
  the cache. With one group per push, each `main` run keeps its place in the
  queue, and the main-push guard below makes the redundant ones cheap.
- Scheduled and dispatched runs use their own groups
  (`<workflow>-schedule-<ref>`, `<workflow>-workflow_dispatch-<ref>`), so a
  nightly run neither displaces a pending dispatch nor is displaced by one.

### Main-push guard

The first step of a `main` push run, before checkout, reads the current tip of
`main` through the GitHub API (read-only `actions` and `contents`
permissions). It exits green, with every later step skipped, only if another
`ci.yml` push run on `main`, in progress or successful, is building or has
built a commit that contains that tip (the GitHub compare API reports
`identical` or `ahead`). Runs the guard skipped are green but built nothing,
so a successful run counts only if its library build step succeeded.

Otherwise the run records the tip at once as an artifact named
`main-building-<sha>`, which the API lists while the run is still in progress,
checks the tip out, and builds, tests, saves and publishes that commit, not the
one that triggered it: the cache keys, the Lake artifact-cache revision (the
checked-out `HEAD`), the Conway provenance and every other commit-derived
record use it. Runs without the artifact, from before the guard, count as
building their triggering commit. The job summary records both the
triggering and the built commit. API errors never skip a run: they fall
through to a build of the tip, or of the triggering commit if the tip cannot be
read. Other events build `github.sha` as before.

Because a run skips only when the tip it would build is already covered, the
newest commit on `main` is always built by some run.

One exception runs after a skip: the Redlog install for the HexVirtualSubst
oracle. Every `main` push, skipped or not, checks out the Redlog setup script and
restores its cache. On a miss it runs the setup and saves the install. Merges
usually arrive as skipped pushes, so a save gated on the guard would never run.
The cache key is the hash of the setup script, which holds every pin, plus
the runner OS, architecture and environment (hosted or burst). After a pin
change, runs in a runner environment build cold until a `main` push there saves
the new key. Every later run in that environment then hits the cache.

Races, all benign:

- Two `main` runs starting together can both build, since the in-progress
  check is best-effort. Their snapshot keys carry the run ID, so both saves
  succeed as separate entries; the dependency-object key is shared, and the
  second save of an existing key is refused by `actions/cache` with a warning,
  not overwritten. Publishing the same revision twice uploads identical
  content-addressed artifacts.
- The tip can move after the guard reads it. The run builds the commit it
  checked out; the newer push has its own queued run.
- A revert is an ordinary new commit on `main`: it descends from what it
  reverts, so no earlier success covers it and it is built.
- Between a run's guard and its artifact upload there are a few seconds in
  which a second run sees it building only its triggering commit. The second
  run may then build too, which is the acceptable duplicate above.

## Job-count budget

**Each workflow runs in exactly one ubuntu job, and the project uses
exactly one workflow (`ci.yml`).** The exceptions are documented with them
(§ Release consumer check, § Nightly-testing lane). Parallelism *within* that job is
allowed only through GitHub Actions' in-job parallel steps (`background:`
plus `wait-all:`): they run on the same runner, so they never raise the
number of runners a PR holds — which is the quantity the shared
~20-runner cap actually constrains. Extra jobs, `needs:` fan-out, and
`strategy.matrix` remain forbidden.

Concretely:

- `ci.yml`: one `build` ubuntu job. It runs the structural and source
  lints, then elaborates the hex graph **once** (`lake build` of the
  libraries, the bench exes, the conformance `#guard` drivers, and the
  emit-fixture exes — including the `HexBerlekampZassenhausTheory`
  bridge required by integer-factorization correctness — followed by a
  separate memory-bounded `lake build HexManual HexManual.Theme` on the tiers
  that build the manual, see § Tiers). The conformance build
  is memory-scheduled: the few conformance modules measured above 6 GiB of
  peak memory are checked one at a time after their imports, and the rest
  build two Lake jobs at a time; see the comment in `ci.yml` for the
  measured figures. On pushes to `main`, and on manual dispatches with the
  `conway_rebuild` input, Conway and its companion first warm external
  imports, then clean their restored outputs and measure their initial builds;
  the remaining targets reuse those outputs. Pull requests skip this
  supplementary timing observation and proceed directly to the shared build. These hosted
  observations use explicit resource limits and do not enforce the
  designated-machine Conway ceiling. It then runs the two
  independent verification tails concurrently as `background:` steps: the
  per-library `bench verify` smoke gate per
  [SPEC/benchmarking.md §CI integration](benchmarking.md), and the
  conformance/oracle suite (FLINT, PARI, Conway) with the BZ gates. A
  `wait-all:` joins them and a fail-closed sentinel step fails the job
  unless every tail the tier runs signalled success. The oracle tail sets
  `HEX_REQUIRE_ORACLES=1`, so a missing FLINT, PARI, or Conway Python package
  is a hard failure rather than a successful `SKIP`. While bench verify,
  which has a wallclock cap, is still running, the oracle tail uses half the
  runner's CPUs (at least one worker); when bench verify exits, for any
  reason, it widens to one worker per CPU for the remaining tuples.
  **Bench verify runs on ubuntu**: per
  [SPEC/benchmarking.md §CI integration](benchmarking.md), `verify` is a
  smoke gate (does the bench module compile and run?), not a timing
  measurement; timing-relevant runs are collected manually on the shared host.

  On pull requests, the verification work is scoped by the libraries that
  own changed source, bench, conformance, fixture, oracle, or single-library
  script paths. The classifier
  (`scripts/ci/classify_changed_libraries.py`) uses `libraries.yml`
  ownership and the pull request's diff against its merge base. A script
  named after one library is owned by it: `scripts/ci/check_<lib>_*` (for
  example `check_groebner_matrix.py`) and `scripts/bench/[test_]<lib>_*`
  (for example `sign_det_joint.py`), matched by the longest library name the
  script name starts with. Changes to shared infrastructure (`Hex/`, the rest
  of `scripts/ci/` and `.github/`, Lake configuration, common oracle helpers,
  bench scripts named after no library) and unclassified non-documentation
  paths select every library. It reports both the selected library names and
  the paths that caused the selection. Manual paths (`HexManual.lean` and
  `HexManual/**`) do not select libraries or widen a mixed change's filter.
  The classifier produces two scopes:
  - the **owner scope** (`library_filter`): the owning libraries only. It
    scopes bench verify and the slower library-specific script tests in the
    lint steps, so a change to `HexPoly` runs only `HexPoly`'s bench.
  - the **downstream scope** (`oracle_filter`): the owners plus every
    library that transitively depends on one of them through `libraries.yml`
    `deps`. It scopes the conformance/oracle tail, the library-specific
    conformance builds and gates, and the retained Sturm regression checks,
    so a `HexPoly` change also runs the oracle tuples of its consumers.

  If an owning library has no oracle tuple or bench executable, that tail has
  no per-library work for the change. The full conformance target set still
  builds before the tails, so this does not weaken compile coverage. Every
  other tier leaves both scopes empty and runs every oracle,
  library-specific gate, and bench verify, subject to § Tiers. The oracle
  log records wall time for each tuple, and the bench log records wall time
  for each executable.
- Conformance used to be a second workflow (`conformance.yml`). It was
  folded into this job because a separate workflow re-elaborated the
  entire hex graph on a second runner — pure duplicated compute. Sharing
  one build between the two tails removes that duplication while keeping
  the runner count at one.
- Future work: extend this one job. If a second runner is genuinely
  needed (e.g. a macOS dyld cross-check — not currently present), state
  the reason in a workflow-level comment.

### Tiers

What the single `build` job runs depends on the event. The classify step at
the top of `ci.yml` decides the tier and its optional work and records them
in the job summary; later steps test those outputs with `if:` conditions or
shell guards. Tiers never add a job, a matrix entry, or a workflow; the
required context stays `build` (§ Branch protection).

- **Pull request.** The aim is about 15 minutes with a warm cache.
  - All structural lints and Python unit tests, except that the report scan
    (`scripts/ci/check_bench_records.py --base`) reads only the report files
    the change adds or modifies, and the slower library-specific script tests
    (HexSignDet's `scripts/bench/test_sign_det_*`, HexIntFactor's Phase-4
    and core-telemetry tests) run only when their library is in the owner
    scope.
  - The library and bench-exe build, the conformance `#guard` modules and
    emit-fixture targets, the Conway generation checks, and the
    `HexRealClosure/verify.py` and `verify_algebraic.py` selected-root oracles
    (a few seconds), and a compile of the rcf usefulness harness's Lean
    templates (`scripts/bench/rcf_usefulness/lean`, about 35 s), which import
    the tactic libraries and are built by no target.
  - HexManual only when `HexManual.lean`, `HexManual/**`, `lakefile.lean`,
    `lake-manifest.json` or `lean-toolchain` changes, or when the diff is
    unreadable, empty, or not against a merge commit. A library change that
    breaks the manual surfaces on `main`, in the nightly run, or in the
    Pages deploy. The exception is the rcf chapters (`HexRealTactic`,
    `RealTacticLanguage`, `HexVirtualSubst`, `HexCoverings`, `HexCAD`), which
    pin the messages of the rcf tactics: a change to a `.lean` file of
    `HexRealTactic`, `HexRealFormula*`, `HexVirtualSubst*`, `HexCoverings*`,
    `HexCAD*`, `HexRCF*`, `HexRealCoefficients*` or `adapters/HexRCF` that does not build the manual
    builds those five chapter modules.
  - Bench verify in the owner scope, without the ECM factor-policy replay
    (`scripts/ci/check_primality_factor_replay.py`, about 3 minutes). The
    replay runs when the change touches `HexPrimality*`, `bench/HexPrimality*`,
    `reports/primality/**`, the replay checker or `scripts/bench/primality_*`,
    or when the diff cannot be read.
  - The oracle tail in the downstream scope, without the two long HexGroebner
    tuples (`hexgroebner_emit_f4`, which also holds the archived F4
    measurement-evidence replays, and `hexgroebner_emit_fixtures`; together
    about 40 minutes), skipped through `HEX_ORACLE_SKIP_EMITS`; their
    executables are still built. The other HexGroebner tuples still run.
  - No PARI or native ECPP cross-checks (`check_intfactor_pari.py --large`,
    `check_ecpp_pari.py`, `check_ecpp_native.py`, `check_ecpp_auto.py`), no
    Conway rebuild measurement, no cache saves.
- **`main` push.** Everything a pull request runs, unscoped, plus: the two
  HexGroebner tuples, the PARI and ECPP cross-checks, HexManual, the Conway
  rebuild measurement, the build-cache and dependency-object saves
  (§ Hex build cache), and the R2 Lake-cache publish after every gate
  passes. Bench verify is unfiltered but skips the ECM replay.
- **Nightly (`schedule:`, daily on `main`).** The build (as on `main`),
  HexManual, and the unfiltered bench verify including the ECM
  factor-policy replay. It runs no oracle tail and no PARI/ECPP
  cross-checks (the `main` push of the same tree already did), measures
  nothing, and saves and publishes no cache. The fail-closed gate requires
  only the bench sentinel.
- **Manual dispatch.** The `main` tier without cache saves or publishing.
  Inputs opt into extra work: `groebner_evidence` replays the archived
  HexGroebner F4 measurement evidence (the sparse, buffer, wide-prime, prime
  and delayed reports under `reports/bench-results/`, deterministic
  functions of the archives listed in `reports/bench-results/raw/MANIFEST.tsv`
  (downloaded on demand), reports and checkers, so they run
  only on request), `conway_rebuild` collects the Conway rebuild
  measurement, and `nightly` runs the nightly tier instead.

The docs-only and manual-only fast paths (§ Docs-only fast path) apply
within the pull-request tier.

### Release consumer check

The manually dispatched `sync-released.yml` is one of the two exceptions to
the single-job rule (the other is § Nightly-testing lane), because what it guards is platform-specific: whether a user
can `require` and `import` the published libraries. Its `stage` job runs the
sync as a dry run with `--stage`, which keeps the selected dependency closure. A
`consumer` job per platform (Ubuntu, macOS, Windows) then runs
`scripts/release/consumer_check.py`, which requires those staged repositories
by path from a fresh Lake project, and elaborates, downstream of them, an
import of every aggregate library in a final phase, those entries' `test_modules`, and
the `Examples/` user stories whose imports are all published. A fresh helper
consumer first checks non-aggregate packages such as hex-test-kit and their
tests, avoiding the aggregate's default `Hex` module ownership. The aggregate
consumer also builds the generated `Hex` umbrella, then links and runs an
executable that calls native code. The `sync` job, which publishes,
runs only after every blocking `consumer` job passes. Downstream elaboration is
where `precompileModules`, FFI targets and their link arguments take effect,
so this is the check that a library built one way here and another way in its
mirror cannot pass unnoticed. Windows does not block publishing yet; see the
workflow comment.

A partial release instead checks the selected library imports, their tests and
eligible examples without requiring the unpublished aggregate or companions.
Previously completed dependencies retain their Git pins; only repositories
being published in this phase use unpublished staged paths. The same platform
jobs validate every phase. Before publishing, the sync job compares the staged
plan with the checked-out source, selected repositories and live baseline.
Release phases and source advancement are specified in
[PLAN/Releases.md §Staged publication](../PLAN/Releases.md#staged-publication).

This runs only on dispatch, a few times per release, so it does not contend
with pull-request runners for the concurrency cap.

### Nightly-testing lane

`nightly-testing.yml` builds the algorithmic release tier (PLAN/Releases.md
§"Release tiers") against the newest Lean nightly, the way Batteries and
Mathlib keep a `nightly-testing` branch, so that the tier's toolchain bump is
close to a no-op by the time the release candidate is tagged. It is a separate
workflow because it builds a different branch on a different toolchain; it is
one ubuntu job a day and saves no caches.

- **The branch.** `nightly-testing` is `main` plus a `lean-toolchain` naming a
  `leanprover/lean4:nightly-*` toolchain, plus whatever fixes that toolchain
  needs. The daily scheduled run (or a manual dispatch) merges `main` into it,
  moves `lean-toolchain` to the newest lean4 nightly, pushes, and builds. A
  merge conflict outside `lean-toolchain` fails the run for a person to
  resolve on the branch.
- **Fixes.** A fix that also works on the current toolchain lands on `main`
  through a normal pull request. A fix that needs the nightly is pushed to
  `nightly-testing` (directly or through a pull request against it), and each
  such push is built. `nightly-testing` is never merged into `main`; at the
  release candidate its fixes move to the toolchain bump branch.
- **What it builds.** `scripts/ci/tier_targets.py` writes `lakefile.lean`
  without its `require`s to `.lake/tier-algorithmic.lean`, and lists the
  `lean_lib`s, and the modules of mixed test libraries, whose imports stay in
  Lean core and the algorithmic tier. The lane copies that file over
  the runner's `lakefile.lean` (after pushing, so it is never committed) and
  builds them with `lake build`, so that `lake collect-axioms`, which
  `#print axioms` runs, sees the same configuration. So Mathlib, TauCeti, Verso and
  the test-only packages are never resolved and no Mathlib cache is fetched
  (the § Mathlib cache is mandatory rule is for `ci.yml`). Building runs the
  tier's `#guard` tests. Executables, the oracle tail and bench verify, which
  need FLINT, PARI or `lean-bench`, stay in `ci.yml`. `tier_targets.py
  --check` fails if an algorithmic library itself stops qualifying.
- **Triggers.** `schedule:` and `workflow_dispatch:` advance the branch;
  `push:` to `nightly-testing` builds a fix; `pull_request:` limited to the
  lane's own files builds a change to the lane on the pull request's
  toolchain, without advancing anything.

### Docs-only fast path

A pull request whose diff touches only documentation, planning text,
reports and repository metadata takes a fast path through the same
`build` job. An early step classifies the change from
`git diff --no-renames --name-only` between the tested merge commit and
its base parent (`HEAD^1`) -- the exact delta under test, and the
spelling that counts a source file renamed under an allowlisted path as
a source change -- and records both the fast-path and manual-build
decisions in the job summary.
Dependency setup and compilation are guarded by `docs_only`. Computational
builds and verification also exclude `manual_only` changes, and the manual
build has its own guard. The fail-closed gate passes without verification
sentinels on either fast path. The structural lints and the Python
unit tests before that point (copyright headers, line counts, DAG,
released manifest, manual split, `test_sync_released.py`, trust surface,
Phase-4 and Phase-7 checks, conformance-matrix invariant) run on both
paths; only the Mathlib-free bench lint, which reads Lean bench sources
alone, is skipped. The report scan still reads every report the change
adds or modifies.
The DAG lint (`scripts/check_dag.py`) also walks the import closure of every
Mathlib-free library and native carrier library. It rejects any module
outside Lean core and the Mathlib-free Hex libraries, Batteries included, as
[design-principles.md](design-principles.md) requires.

The allowlist is deliberately simple and permissive; a missed edge case
costs one slow-to-detect breakage on the next code PR, not a release:

- `**/*.md`, `SPEC/**`, `PLAN/**`, `docs/**`, `reports/**`,
  `libraries.yml`, `AGENTS.md`, `.claude/**`, `LICENSE`, `.gitignore`.

A PR changing only `HexManual.lean`, `HexManual/**`, and documentation sets
`manual_only=true`. It sets up Lean and restores caches, then runs
`lake build HexManual`, which compiles the manual's imports as needed.
It skips computational builds, benchmark verification, performance-figure
checks, and conformance/oracle runs. Manual imports
do not determine benchmark or oracle ownership. Mixed manual and library
changes select verification using the library changes alone.

Anything else (`lakefile.lean`, `lake-manifest.json`, `lean-toolchain`,
`.github/**`, `scripts/**`, library `.lean` files, ...) makes the PR a full
build. Pushes to `main`, nightly runs and workflow dispatches always build in full,
regardless of the changed files, so the Lake artifact cache publish only
ever comes from a fully verified tree. The fast path is
neither a second job nor a workflow-level `paths` filter: the required
check stays the single `build` job and is reported green either way.

Within the full-build path, `HexManual` runs only for changes to
`HexManual.lean`, `HexManual/**`, `lakefile.lean`, `lake-manifest.json` and
`lean-toolchain`; ordinary library `.lean` changes do not build it on a pull
request, except that changes to the rcf libraries build the rcf chapters
(§ Tiers). A non-merge `HEAD`, an unreadable diff, or an empty diff
fails closed and builds the manual. Every non-pull-request run also builds it
unconditionally.

### Polynomial-factorization performance artifacts

Every full-path pull request and every push to `main` runs two
deterministic checks for the published integer polynomial factorization
comparison (documentation-only and manual-only PRs skip them, even when
they edit `reports/`; see § Docs-only fast path):

- `scripts/bench/check_factor_sweep_freshness.py` requires a complete,
  cross-checked current-corpus measurement for Hex, FLINT, NTL, PARI, Isabelle
  BZ, and Isabelle LLL. A relevant implementation, adapter, harness, corpus,
  toolchain, or dependency change since a system's recorded source fingerprint
  makes that system stale, and the PR must refresh its measurement; only Hex's
  own curve can instead record a runtime-neutral exemption for the paths that
  moved. `scripts/bench/
  check_graphiso_sweep_freshness.py` applies the same mechanism to the
  hex-graph-iso cactus figures, where mechanically checked comment-only edits
  and independent literal Lake target additions can clear without a new
  measurement, on evidence the check reads rather than a recorded claim; both are
  built from `scripts/bench/sweep_freshness.py`, whose unit tests run in
  the same step.
  See [benchmarking.md](benchmarking.md) §Figure freshness.
- `scripts/plots/hexbz-cactus.py --check` regenerates all current cactus and
  runtime-by-degree figures with the pinned Matplotlib version and compares the
  SVG bytes with the committed files.

A performance-affecting PR updates the measurements, all generated figures,
and the current reports together. The checks extend the existing Ubuntu job;
they never justify another workflow, job, or matrix entry.

**Do not introduce matrices.** GitHub-hosted Actions on a personal
account is concurrency-capped at ~20 parallel ubuntu runners across
*all* repositories owned by the account. A 10-entry matrix on one
push will saturate the cap by itself; a 40-entry matrix will create
24-hour queue waits. Per-target parallelism does not pay back in
this project — every job re-builds the project's own Lean libraries
on top of Mathlib, so a matrix entry that "only does one target"
still pays the same fixed startup cost as the consolidated job.

**New oracles, new conformance targets, and new bench targets
extend the script of the single existing job.** Add an apt step for
new system deps, a pip step for new Python deps, and a sequential
shell loop for new per-library checks. Do not add a new top-level
job, do not add `strategy.matrix`, and do not split a workflow. For
benches specifically, the structural and timing rules in
[SPEC/benchmarking.md §Mathlib-free benches](benchmarking.md) and
[SPEC/benchmarking.md §CI integration "Time budget"](benchmarking.md)
constrain what a new bench is allowed to look like.

## Source-file lints

Every tracked `.lean` file (except `lakefile.lean`) MUST open with a
Mathlib-style copyright header naming Lean FRO, LLC as the copyright
holder:

```
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
```

The header is a plain block comment (`/- -/`, not a `/-!` doc comment)
and is the first thing in the file, ahead of any `module` keyword,
`import`, or module docstring. `scripts/check_copyright_headers.py`
enforces this as a step in `ci.yml`'s single `build` job: it matches the
copyright and license lines exactly (the year may be any four digits) and
requires a non-empty `Authors:` line, so additional contributors may be
named. Run `python3 scripts/check_copyright_headers.py --fix` to add the
header to any new file.

Tracked `.lean` files are also line-count limited.
`scripts/check_file_line_counts.py`, run as a step in the single `build`
job, enforces two rules:

* **Absolute cap.** No tracked `.lean` file (except `lakefile.lean`) may
  exceed 3000 lines. Oversized files are hard to review and slow to
  elaborate; split them into dependency-ordered submodules under a
  same-named subdirectory (keeping a meaningfully-named public leaf), or,
  for a `Basic.lean`-style aggregate, into content-named siblings.
* **New-file budget.** A change may not *add* a new `.lean` file already
  over 2000 lines. Existing files between 2000 and 3000 lines are
  grandfathered; new files must start well under the absolute cap. This
  rule diffs against the merge base, so it applies in pull-request context
  and is skipped when no base is available.

## Released-aggregate mirror

`leanprover/hex` supplies a module-system umbrella. The manifest defines the
complete released import set; the mirror's generated `Hex.lean` follows it.
A module may not import a non-module module, so a
library that never adopted the module system builds fine here and breaks
the aggregate: nothing inside this monorepo imports a released umbrella
from module code, and the non-module conformance and bench drivers may
import anything.

`HexAggregateCheck.lean` closes that hole. It is a `module` whose only
content is the complete `public import` set declared by the aggregate's
manifest pins, so module compatibility failures surface in `lake build` here
instead of after the publish-out sync has pushed the library. This verifies
module compatibility for the intended import set. The sync generates the
mirror's `Hex.lean` from the aggregated manifest entries, and the staged
consumer builds that generated umbrella as well as ordinary per-library imports.
`scripts/release/check_released_manifest.py` compares its import list
against the `leanprover/hex` entry's `pins:` in
`scripts/release/released.yml` and fails on drift, so publishing a new
library updates this file rather than silently skipping it. The target is
a `@[default_target] lean_lib` tagged `lib` (see § Target lists), so both
a bare local `lake build` and the single `build` job cover it.

## Mathlib cache is mandatory

Hex depends transitively on Mathlib (see `lakefile.lean`). Every
job that runs `lake build` MUST first run `lake exe cache get` and
then **hard-fail** if any Mathlib `.olean` would still be rebuilt
from source.

The hard-fail gate is `scripts/ci/check_no_mathlib_rebuild.sh`,
which is responsible for:

- running `lake exe cache get`;
- inspecting Lake's reported plan (e.g. via `lake build Mathlib
  --no-build` or by parsing `cache get`'s own output) to confirm
  every Mathlib module already has a fetched `.olean`;
- exiting non-zero with a clear message if any Mathlib module would
  be rebuilt from source.

The reason is operational, not aesthetic. Mathlib has thousands of
modules; rebuilding from source on each runner adds 30+ minutes of
compilation per job. Pre-cache, hex CI was spending the bulk of
every runner-minute recompiling Mathlib that someone had already
compiled upstream — that was the dominant cost driver of the
24-hour queue this doctrine exists to prevent.

A stale or missing cache is a fixable upstream problem (the
Mathlib `cache` service publishes oleans for every Mathlib commit
on `master`); the right response is to fix the upstream pin or the
cache step, not to silently rebuild.

## Hex build cache

Every CI workflow that runs `lake build` MUST also cache the
project's own `.lake/build` directory across runs via
`actions/cache`. Lake's incremental build checks every module's
content hash; restoring a stale cache is safe because Lake
re-elaborates any module whose source has changed and reuses
anything that hasn't.

The key is layered: runner OS, runner architecture, the hash of
`lean-toolchain`, the hash of `lake-manifest.json`, the built commit's SHA
(the tip of `main` a `main` push checked out, § Main-push guard), the run
ID and the run attempt. Cache entries are immutable, so a rerun of the same
commit needs its own key to save a more complete snapshot. Restore tries, in
order, the commit's prefix, the manifest's prefix and the toolchain's prefix,
each time taking the newest matching entry.

The toolchain prefix MUST be the coarsest restore key. Every Lake trace
mixes in the Lean toolchain, so a snapshot from another toolchain would
rebuild in full and is not worth its download. The manifest is only a
preference, not a boundary, because restoring a snapshot built against
other dependency pins is sound for the same reason a stale Hex snapshot is.
Lake records in each module's trace the traces of its imports, and those of
a dependency's modules hash that dependency's sources, so a pin change
invalidates exactly the modules that transitively import a changed module
and nothing else. A bump of a test-only package such as NautyFFI therefore
rebuilds no Hex module, since none imports it, a TauCeti bump rebuilds the
TauCeti modules that changed and their importers, and a Mathlib bump keeps
the Mathlib-free computational libraries. Without the toolchain fallback any
pin change, however narrow, would rebuild the whole graph, which comes close
to GitHub's 6-hour job limit.

Every `main` push that is not cancelled and whose restore step completed
saves a snapshot as soon as its library, executable, conformance and manual
builds end, before the verification steps, whether or not a build or later
step failed. The key's commit, run and attempt components make every such
save a fresh entry. Nightly runs and dispatches save nothing. Saving early
matters because `main` runs are long and often
superseded or queued; a snapshot that waited for the oracle suite would
reach pull requests hours, and many commits, late. Every Pages deploy that is
not cancelled also saves a snapshot once it has built the manual, so the next
deploy rebuilds only what changed since the previous one. Pages snapshots use
their own `lake-manual` prefix and only the Pages workflow restores them: a
Pages snapshot need not hold the conformance and bench modules,
and since a deploy finishes long before the CI run of the same commit, a
shared prefix would make it the newest match, so CI would restore it and
rebuild every conformance module. Restored oleans are safe for the same
reason a stale cache is: Lake rebuilds every module whose inputs changed.
Waiting for a fully green run would leave pull requests rebuilding everything merged since the last green `main`, which is
hours of work whenever `main` is red or verification is slow. Pull-request caches
are scoped to that PR's merge ref and cannot seed another PR, while a
cache saved on the default branch is available to pull requests. Saving
an approximately 1 GB snapshot from every PR run therefore churns the
repository's 10 GB cache quota without providing shared reuse. PRs and
the Pages workflow restore the latest compatible `main` snapshot and
let Lake rebuild their source delta. Every restore of this cache MUST list
exactly the paths the save step lists: `actions/cache` includes the path list
in each entry's version, so a restore with a different list matches no saved
snapshot and rebuilds everything.

The cached Lean and IR directories cover every root-package module namespace,
not only `Hex*`; in particular, the `Examples.*` release modules must survive a
restore. The snapshot also includes TauCeti's own `lib/lean` and `ir`
directories. Other dependency packages keep their build directories outside
this cache. The Pages workflow caches the builds of the other non-Mathlib
packages it compiles (Verso and its relatives, and Batteries' compiled objects,
which Verso's precompiled modules need) in a separate entry keyed only on the
runner and the `lean-toolchain` and `lake-manifest.json` hash, saved after a
successful build when that key has no entry yet.

`ci.yml` similarly caches the compiled native objects of the packages whose
oleans and C sources come from `lake exe cache get` (Mathlib, Batteries, Aesop
and the other Mathlib dependencies): the `*.c.o.*` files under their
`.lake/build/ir` directories, with their Lake hash and trace files, excluding
TauCeti, whose objects are in the project snapshot. Executables that import
Mathlib link about 3,000 of these objects, and the upstream cache does not
supply them. The entry is keyed on the runner and the `lean-toolchain` and
`lake-manifest.json` hashes alone, falls back to the toolchain's newest
entry when the manifest changes, and only a `main` push saves it, right after the
conformance build, once all build steps so far have succeeded and when no
entry exists for that key yet, so a partial set is never stored under the
immutable key. It is about 200 MB
uncompressed (about 30 MB compressed), so it does not displace the project
snapshots. Lake still checks
each restored object against its trace and recompiles any that do not match.

Released mirrors may add TauCeti outputs with `dependency_caches` in the
release manifest; the managed workflow checker
requires identical restore and save paths for those packages' `lib/lean` and
`ir` directories. The ECPP companion retains TauCeti's Hasse build this way
because the mirror does not consume TauCeti's own Lake artifact cache. Mathlib continues to use
its mandatory upstream cache.

Every build workflow installs the exact `lean-toolchain` pin through
`scripts/ci/setup_lean_toolchain.sh`, which downloads the canonical GitHub
release asset and verifies the reported version before placing its binaries on
`PATH`. This avoids depending on Elan's separate distribution redirect, which
may lose prerelease artifacts that remain present in the canonical release.
The helper owns no whole-`.lake` cache; the explicit Hex cache below owns this
policy and Mathlib's cache is managed separately. The public R2/Lake artifact
cache is a fallback only when the GitHub cache has no compatible match.
Lake fetches its artifacts in one parallel `curl` run with retries but no
stall timeout, so the fallback step gives curl a `.curlrc` (through
`CURL_HOME`) that aborts any transfer slower than 1 KB/s for 60 s, and
bounds the whole fetch at 10 minutes. A stalled transfer is then retried
or dropped instead of holding the job until the outer timeout.
The GitHub snapshot is saved as above; the R2 artifact cache is published
by successful trusted `main` builds after all verification gates pass.

Coverage:

- `.lake/build/lib/lean` and `.lake/build/ir` — the project's own elaboration
  and IR outputs, including non-`Hex` namespaces such as `Examples`.
- NOT Mathlib's build outputs — those come from `lake exe cache get`
  and are handled separately (see § Mathlib cache is mandatory), apart
  from the dependency native objects in their own entry described above.

Anti-patterns:

- Keying on a content hash of the Hex source tree. The key changes
  on every commit, so the cache misses on every PR — buying
  nothing for what is otherwise the dominant build-time cost.
- Omitting the toolchain from the coarsest restore prefix. That
  downloads a large snapshot across a Lean upgrade even though Lake must
  rebuild all of it.
- Making the manifest hash a hard boundary. One test-only pin bump then
  rebuilds the whole graph.
- Sharing a prefix between snapshots that cover different module sets.
  Restore takes the newest match, which may be the smaller snapshot.
- Saving on pull-request refs. Those snapshots consume quota but are
  not available to other pull requests.
- Skipping the cache because "Lake should be fast." Lake from a
  clean `.lake/build` recompiles every Hex module elaborated by
  the workflow; on the conformance target list that runs ~13 min on
  a stock `ubuntu-latest` runner.

## Branch protection

`main` requires the status check produced by `ci.yml` to pass before
merge. GitHub auto-merge (`gh pr merge --auto`) respects branch
protection, so this is the mechanism that gates merges on CI.

Required contexts (kept in sync with the actual job names in the
workflow files):

- `build` (from `ci.yml`) — the single job, covering the build, the
  bench-verify tail, and the conformance/oracle tail.

`required_status_checks.strict` is `false`. With `strict: true`,
every merge to `main` flips every other open PR to `BEHIND` and
auto-merge will not fire on a behind branch — without a merge queue
to serially rebase the queue (see Triggers above; the queue is
unavailable on this account's plan), this serialises the whole repo
on a manual "Update branch" click per PR per merge, which in
practice means PRs sit forever. Accepting `strict: false` means a
merged commit was tested against the tip of `main` *as of when its
PR's CI last ran*, not the current tip — for this repo's workload
(largely orthogonal proof additions on top of a green tree), that
trade-off is acceptable. Reconsider if a future change makes
cross-PR conflicts more likely.

`enforce_admins: false` is acceptable — humans occasionally need to
override (e.g. a known-good revert during incident response). PR
reviews are not required by branch protection; review policy lives
elsewhere.

When job names change, the protection contexts need to be updated
in the same PR via `gh api -X PUT
/repos/<owner>/<repo>/branches/main/protection`. Update this section
of `SPEC/CI.md` simultaneously so the source of truth doesn't
drift.

## Runners

`ci.yml` runs on GitHub-hosted runners (`ubuntu-latest`, plus the macOS
job) by default. When the hosted concurrency cap leaves pull requests
queued, temporary self-hosted **burst runners** may take this
repository's own pull requests and its pushes to `main`. They change
where the single `build` job runs, not the job-count budget: each run
still holds one runner.

- **Routing.** The `runs-on` expression sends a pull request to the
  `hex-burst` label only while the repository variable
  `HEX_BURST_RUNNER` is `1`, and only when its head branch is in this
  repository and its author, actor and triggering actor are all
  `kim-em`, and a push to this repository's `main` only when its actor
  and triggering actor are `kim-em`. Merges to `main` are made by
  `kim-em` (squash merges, committed by GitHub), so that is the actor
  every `main` push run carries; a merge by any other account or bot
  stays hosted. Routing `main` matters because only `main` saves the
  shared build cache: on hosted runners `main` runs queue for hours
  behind pull requests, and the concurrency group keeps only the newest
  pending `main` run, so most merges never save a snapshot. Pages and
  release workflows, workflow dispatches, pushes to other refs, and every
  fork pull request stay on GitHub-hosted runners. A job already queued
  for `hex-burst` stays queued if the runners go away, so set the
  variable to `0` and let the queue drain before tearing down.
- **Trust boundary.** The routing expression lives in the workflow file,
  which a pull request can edit, so it is not the boundary. Admission is
  enforced outside the repository: fork pull request workflows require
  maintainer approval for all outside collaborators (repository Actions
  setting), and `scripts/ci/burst-runner/supervise.sh`, run by the
  maintainer, creates a host only for a queued `hex-burst` job of a
  same-repository pull request, or a push to `main`, whose actor and
  triggering actor are `kim-em`, cancelling any other queued run that
  requests the label. Each host also runs `guard.sh` as a root-owned
  job-started hook with the same checks (for a push, the ref must be
  `refs/heads/main`). Admitting `main` adds no new code to the burst
  hosts: a push run builds content that `kim-em` has already merged
  into `main`, which every later pull request builds on anyway, and it
  runs on a single-use host like any other job, so it cannot affect a later job or
  persist anything beyond its own cache save, which hosted `main` runs
  make too. The hook is defence in depth only: it runs with the
  job's environment, which the workflow controls. Do not approve fork
  workflow runs while routing is enabled.
- **Hosts.** Every runner is a single-use just-in-time registration for
  exactly one job on its own disposable EC2 instance, which terminates
  when that job ends, so no job can affect a later one. Instances run
  Ubuntu 24.04 in an isolated account with no inbound security-group
  rules, no key pair, no instance profile and IMDSv2 only, and carry only
  the `hex-burst` label. The runner user has passwordless `sudo`,
  matching the hosted image the workflow assumes.
  The supervisor launches hosts on demand up to a cap and terminates any
  host older than a maximum age; `teardown.sh` disables routing, terminates
  every host and removes leftover registrations.
- **Caches.** Burst runners use the same `actions/cache` keys (Linux,
  x64) and the mandatory Mathlib cache as hosted runners.
- **Disk.** The disk-reclaim step runs only on GitHub-hosted runners, and
  there only when the image starts with less than 60 GB free: a warm-cache
  run adds about 36 GB, and the hosted image usually starts with about 77 GB
  free, so removing its unused SDKs (2-3 minutes, mostly `rm`) is normally
  unnecessary. Burst hosts have a 200 GB volume and none of those SDKs.

## Checkout

`ci.yml` checks out the full history without the contents of older files
(`fetch-depth: 0` with `filter: blob:none`). The classifier, the line-count
and Phase-4 merge bases, the `release-sync-baseline` admission check, and the
sweep-freshness and Sturm regression checks read history; the few that read an
older file's content fetch that blob on demand. The commits and trees are tens
of MB, so this costs about as much as a depth-1 checkout of the same tree,
whose own files are most of the transfer.

## Target lists

`ci.yml` keeps no per-library target lists. The library, executable,
conformance and bench-verify lists are derived from `lakefile.lean` by
`scripts/ci/lake_targets.py`, so adding a library touches only
`lakefile.lean` and concurrent library PRs do not conflict in the workflow.
Every `lean_lib` and `lean_exe` declaration carries a marker line directly
above it and its attributes (only other line comments may come between
them). The declaration starts at column 0 as `lean_lib Name` or
`lean_exe name`, with any attributes on their own lines:

```lean
-- ci: lib
@[default_target]
lean_lib HexFoo where

-- ci: exe bench=HexFoo
lean_exe hexfoo_bench where
```

The tags are:

- `lib` (`lean_lib` only): built and cached, `HEX_LIB_TARGETS`. The
  publish step lists this set's outputs.
- `exe` (`lean_exe` only): built in the same `lake build` as the
  libraries but left out of the cache, `HEX_EXE_TARGETS`.
- `conformance`: built by the conformance step,
  `HEX_CONFORMANCE_TARGETS`.
- `bench=<Library>` (`lean_exe` only): run by `Bench verify` on behalf of
  `<Library>`, a `libraries.yml` entry, as the `Library=exe` pairs in
  `HEX_BENCH_VERIFY_PAIRS`.
- `none`, alone: in no derived list. The target may still be built as a
  dependency, by the oracle registry, or by a step that names it.

The step that defines the cache and build target sets writes the lists to
`$GITHUB_ENV` with `lake_targets.py --env`; every step that reads them runs
after it. The `Check lakefile CI target markers` step runs on every event and in
every tier (unless the main-push guard skips the run) and fails when a declaration has no marker or is not in the form above, a
marker is misplaced, a tag is unknown or applies to the other declaration
kind, a target is declared twice, or a `bench=` owner is not a
`libraries.yml` library. A new target therefore has to state its membership,
either by joining a list or with `none`. Lines inside `/- ... -/` block
comments are ignored.

The lists are in lakefile order, which is the order `Bench verify` runs its
pairs in. `ci.yml` still names a few targets outside these lists by hand:
the `NautyFFI/nautyffi_tests` dependency target, `HexManual` in the publish
step, the extra build-step targets and modules, and the modules the
architecture checks name.

## How to add new CI work

A new Lake target only needs its `-- ci:` marker in `lakefile.lean`
(§ Target lists); do not add target names to `ci.yml`.

To add a new conformance check, oracle, benchmark, or build target:

1. **Default**: extend the script of the single `build` job in
   `ci.yml`. Conformance/oracle work goes in the conformance tail,
   build/check/benchmark work in the build phase or the bench tail.
2. Add any new system dependency to the cached apt package list. The list is
   part of the cache key; bump its quoted `version` input only when manual
   invalidation is required.
3. Add any new Python or Lean dependency to the existing install
   step.
4. Add a new sequential block to the helper script (e.g.
   `scripts/ci/run_oracles.sh`) that performs the new check.
5. Confirm the run still fits in one ubuntu job and the Mathlib
   cache fetch still passes the hard-fail gate.
6. Update the relevant SPEC and PLAN cross-references (this file,
   `PLAN/Phase0.md` §6, `SPEC/testing.md`'s "Adding a new oracle"
   section) if the change introduces a new category of check.

**Bench targets are constrained** by the structural and timing rules
in [SPEC/benchmarking.md §Mathlib-free benches](benchmarking.md) and
[SPEC/benchmarking.md §CI integration "Time budget"](benchmarking.md):
no bench may import any `Mathlib.*` module (directly or transitively),
and the per-PR `Bench verify` total has a hard wallclock cap. Both
are enforced by lint scripts named in those sections, invoked from
the `build` job.

A new top-level workflow is justified only by a clearly distinct
class of CI work that genuinely cannot share a runner with existing
work — e.g. a release workflow that runs on tag push only. Even
then, the trigger, concurrency, single-job, and cache rules above
all still apply.
