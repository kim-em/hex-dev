# hex-dev

Verified computational algebra in Lean 4.

**If you want to *use* Hex, you want https://github.com/leanprover/hex, not
this repository.** That is the released aggregate: it depends on one shared
semantic version of the split Hex libraries and is what downstream projects
should add as a dependency.

**Documentation: https://kim-em.github.io/hex-dev/** is the Hex manual,
rendered from `HexManual/` and published on every push to `main`.

## What this repository is

`hex-dev` is the development monorepo. Every Hex library is developed here,
in one tree, so that a single `lake build` (plus the `bench/` and
`conformance/` sub-projects) builds the whole dependency graph together and
a change that breaks a downstream library shows up immediately.

The released repositories are **published mirrors**, not places to work: a
dispatchable CI workflow regenerates each one from the matching content
here, rewrites its cross-repo Lake requirements, and publishes the same version
tag in every repository. Never
hand-edit a released repo; change it here and let the sync publish it.

The authoritative list of published libraries, in topological order and with
each one's cross-repo pins, is
[`scripts/release/released.yml`](scripts/release/released.yml).

## Lean toolchain

hex-dev moves to every Lean release, release candidates included (currently `v4.37.0`), one
`chore: bump toolchain to vX` PR per release. Tau Ceti is pinned at its toolchain tag for that
release, Mathlib at the revision Tau Ceti pins, and verso and Cli at the matching tags. The bump
PRs are opened by an AI agent ([kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps))
and reviewed and merged by this repository's own session.

## Orientation

- Specification: [SPEC/SPEC.md](SPEC/SPEC.md)
- Execution plan: [PLAN.md](PLAN.md)
- Library DAG and phase state: [libraries.yml](libraries.yml)
- Sturm and real-algebraic prerequisite coverage: [readiness matrix](reports/real-closure-prerequisites.md)
- Development setup and workflow: [DEV.md](DEV.md)
- Publish-out manifest: [scripts/release/released.yml](scripts/release/released.yml)
