# Published libraries as Lake packages inside hex-dev

Design only. Nothing here is implemented yet.

## Problem

TauCeti intends to `require` published algorithmic Hex libraries, starting
with `hex-perm-group`. hex-dev requires TauCeti. hex-dev is a single Lake
package that owns every Hex module through its own `lean_lib`s. Once TauCeti
requires `«hex-perm-group»` from git, a hex-dev build sees the module
`HexPermGroup` in two packages: hex-dev's own `lean_lib`, and the
`hex-perm-group` package that TauCeti brings in. Lake rejects this when a
module imports it:

```text
error: Dep.lean: could not disambiguate the module `Shared`; multiple packages provide distinct definitions:
  Root2 (hash: ee9e05a4f0572c6f)
  Shared (hash: 34c6a7356a2118ec)
```

That output comes from the experiment below, which uses the same shape at
small scale. The failure needs no version mismatch: the module simply exists
twice.

## Proposal

Each published library becomes its own Lake package inside hex-dev. The
package has the published repository's package name, for example
`«hex-perm-group»`, and hex-dev's root package requires it by path. Lake
resolves a package name from the root first. TauCeti's
`require «hex-perm-group» from git … @ "vX.Y.Z"` therefore resolves to
hex-dev's local copy, so the module exists once.

Every published library needs this, not only the ones TauCeti names. The
published `hex-perm-group` at `vX.Y.Z` itself requires `«hex-basic»` from git.
If hex-dev did not also provide `hex-basic` by path, `HexBasic` would again
exist twice.

### No source moves

A package's `srcDir` may point outside the package directory. A package
directory holds only a Lake file:

```text
packages/hex-perm-group/lakefile.toml    name = "hex-perm-group", srcDir = "../.."
HexPermGroup.lean, HexPermGroup/…        unchanged, at the repository root
```

The root no longer declares `lean_lib HexPermGroup`. It requires the package
by path instead:

```lean
require «hex-perm-group» from "packages" / "hex-perm-group"
```

Imports, SPEC paths, `check_dag.py`'s path-based ownership, and the
published-path conventions in `released.yml` all stay as they are. Build
outputs move to `packages/<repo>/.lake/build` (see *Cache and layout*).

## Lake experiment

Lake 5.0.0-src+8ace68f, with Lean 4.37.0. This is hex-dev's `lean-toolchain`.
The experiment used only local git repositories, with `LAKE_ARTIFACT_CACHE=false`.

- `Shared` v1 is a git repository tagged `v1`, defining `Shared.version := 1`.
- `Dep` requires `Shared` from git at `v1`. Its committed `lake-manifest.json`
  pins v1's commit. Dep defines `Dep.seen := Shared.version`.

The variants, and what each showed:

1. **Root requires `Shared` by path, at v2, and requires `Dep` from git.**
   - The root's path copy wins. The root manifest records `Shared` as a `path`
     package, and Dep's v1 pin is ignored: v1 is never cloned.
   - Dep is rebuilt against v2. `example : Dep.seen = 2 := rfl` checks.
   - Lake prints no warning about the override. The only warning is
     "ignoring missing manifest", because the path package has no lockfile of
     its own.
2. **Today's shape: the root owns `lean_lib Shared` and requires `Dep`.**
   - The build fails with the disambiguation error quoted under *Problem*.
3. **As variant 1, with the path package using `srcDir = "../.."`.** This is
   the no-source-moves layout above.
   - It builds, and Dep sees the root's sources.
   - The oleans land in `packages/Shared/.lake/build`.

So the plan's claim holds: the root pin wins, without warnings. The cost is also
confirmed. Whenever local sources differ from the tag TauCeti pins, the
TauCeti modules that import Hex rebuild against the local sources.

## Churn

| Item | Count |
|---|---|
| `released.yml` entries | 65: 63 libraries, plus `hex-test-kit`, plus the `pins_only` aggregate |
| New packages | 64: every entry except the aggregate |
| Active libraries | 128 |
| Libraries left as root `lean_lib`s (unpublished) | 65 |

The published libraries, by tier:

| Tier | Published | Unpublished |
|---|---|---|
| algorithmic | 35 of 66 | 31 |
| mathlib | 22 of 42 | 20 |
| tauceti | 6 of 20 | 14 |

No published library depends on an unpublished one, so the split is closed.
Unpublished libraries stay as root `lean_lib`s and depend on the packages as
they do today. An unpublished algorithmic library that TauCeti wants must be
published first.

The root `lakefile.lean` has 3585 lines:

- 258 `lean_lib`s: 128 libraries, 26 native carriers, 100 build-only
  targets and 4 known exceptions;
- 216 `lean_exe`s;
- 40 native-target and helper definitions.

Of these, the following move into package Lake files:

- **63 library `lean_lib` blocks**, about 150 lines.
- **The native code of the 8 `lakefile: lean` entries**: hex-arith,
  hex-mod-arith, hex-gf2, hex-lll, hex-ecpp-theory, both Berlekamp–Zassenhaus
  repositories and hex-perm-group.
  - That is their `lake_declarations`: object targets, `extern_lib`s, and the
    `HexArithNative`/`HexModArithNative` carriers.
  - About 150 lines.
  - The 22 Groebner carriers stay in the root, because HexGroebner is
    unpublished.

The 100 build-only `lean_lib`s and all 216 executables stay in the root. They
are tests, benches, conformance drivers and probes, and most of them import
several libraries. They see the package modules through the root's
requirements, as today.

Tooling that reads `lakefile.lean` and must learn about `packages/*/lakefile.*`:

- `scripts/libgraph.py`, through `load_lakefile_libs` and
  `check_lakefile_alignment`. Alignment becomes: an active library has either a
  root `lean_lib` or a `packages/<repo>` package.
- `scripts/check_dag.py`, through its build-root and umbrella scans of the
  root Lake file. These keep working for the targets that stay. Library
  `roots`/`globs` move with the library.
- `scripts/ci/lake_targets.py`, through its `-- ci:` markers. The 63 moved
  libraries are `ci: lib` targets. Either the markers move to package Lake
  files and the script reads them too, or the root keeps one marker per
  package.
- `ci.yml`, through `lake build ${HEX_LIB_TARGETS}`. Targets in dependency
  packages must be named so that Lake resolves them from the root, for example
  `+HexPermGroup` or `hex-perm-group/HexPermGroup`.
- `scripts/release/sync_released.py`. See below.

## Effect on sync_released

Today `render_lakefile` builds each mirror's Lake file from `released.yml` and
from the `lean_lib` and `lake_declarations` text in the root `lakefile.lean`.

With packages, the committed `packages/<repo>/lakefile.*` *is* that file,
except for two differences:

1. Hex requirements point at sibling paths
   (`require «hex-basic» from ".." / "hex-basic"`) instead of
   `from git "…" @ "vX.Y.Z"`.
2. `srcDir = "../.."` is dropped, because the mirror has its sources at its
   own root.

Proposed:

- **One renderer with two modes.**
  - `render_lakefile(entry, mode="dev")` writes the committed package file.
  - `mode="release"` writes the mirror file.
  - The build settings are the same in both. They are read from the package
    file, not from the root.
- **`check_released_manifest.py` fails** when a committed package file differs
  from its `dev` rendering. That keeps the existing rule that the build
  settings have one source of truth, now the package file.
- **The external requirements are unchanged.** Mathlib, Batteries and TauCeti
  in the mirror file come from hex-dev's lockfile, as today.
  - The package files need no `require mathlib`. A path package's
    requirements are satisfied by the root's.
  - Leaving them out avoids a second, drifting copy of the Mathlib revision.
- **The lockfile rewrite is unchanged.** Mirrors' `lake-manifest.json` is
  still rewritten, not generated. Package directories in hex-dev have no
  lockfile; Lake prints "ignoring missing manifest" for each one, which is
  harmless.
- **Tier publishing gets simpler.** A tier is a set of package directories.

## Cache and layout

- **Build outputs.** Each package builds into `packages/<repo>/.lake/build`.
  Anything that assumes `.lake/build/lib/lean/HexFoo.olean` in the root must
  change. That includes the R2 `lake cache` upload and restore in `ci.yml`, and
  CI's cache paths.
- **The artifact cache.** It is keyed by inputs, so the shared
  `LAKE_ARTIFACT_CACHE` keeps deduplicating.
- **The first build after the split** is a full rebuild of all 64 packages,
  because package identity enters the build hashes.

## Migration

1. Teach `render_lakefile` the `dev` mode, generate the 64 package files, and
   add the drift check. Do not wire them in yet.
2. In one PR, switch the root to require the packages by path and remove the
   moved `lean_lib` and native declarations. Update `libgraph`, `lake_targets`
   and the CI target names in the same PR. Build everything.
3. Switch `render_lakefile`'s `release` mode to read the package files. Check
   with a `--dry-run` that the mirrors' Lake files are unchanged, apart from
   whitespace.
4. Only then may TauCeti add its first `require «hex-…»`.

## Open questions

- **Root target names.** Which spelling of the root-relative target names do
  `ci.yml` and `lake_targets.py` use?
- **Where the build-only targets live.** Should the build-only targets that
  belong to a single published library (`HexPermGroupTests`, its probes) move
  into its package? This is not required, and it would grow the package files.
- **`lake cache` on R2.** Does hex-dev's R2 publication need a separate cache
  per package directory, or does it already handle a multi-package workspace?

## Alternatives considered

- **TauCeti vendors or reimplements the Hex code it needs.** This avoids the
  cycle, but duplicates code. It is the status quo the plan is trying to leave.
- **hex-dev requires the published repositories for the algorithmic tier, and
  stops owning those sources.** This breaks "develop here, publish outward":
  every algorithmic change would need a publish before hex-dev could use it.
- **Only the libraries TauCeti uses become packages.** This fails as soon as one
  of them requires another published library, as shown above. The closure is
  most of the published algorithmic tier anyway.
- **TauCeti requires `hex` (the aggregate).** This has the same duplication
  problem, and pulls in the mathlib-tier libraries, which would create a cycle.
