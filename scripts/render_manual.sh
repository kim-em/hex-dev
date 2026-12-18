#!/usr/bin/env bash
# Render the HexManual site to static HTML: run `Main.lean` in the
# interpreter, passing the remaining arguments (e.g. `--output _out`).
#
# Verso parses Markdown docstrings through MD4Lean, whose `MD4Lean.parse` is
# implemented in C inside MD4Lean's shared library. `lean --run` does not load
# the shared libraries of precompiled imports, so without `--load-dynlib` the
# render fails with "Could not find native implementation of external
# declaration 'MD4Lean.parse'".
#
# `lake lean` rather than `lake env lean`: with Lake's artifact cache enabled
# (`LAKE_ARTIFACT_CACHE=true`) the imported `.olean` files live in the cache,
# not under `.lake/build`, so `LEAN_PATH` alone cannot find them. `lake lean`
# passes Lean a setup file naming each import's artifacts wherever they are
# stored, and works the same way without the cache.
#
# Run after `lake build HexManual HexManual.Theme`.

set -euo pipefail

# Builds MD4Lean's shared library if needed and prints its path.
lib="$(lake query @MD4Lean/MD4Lean:shared)"
test -f "$lib" || { echo "render_manual.sh: no shared library at '$lib'" >&2; exit 1; }

# `lake lean` writes its setup file to `$TMPDIR` and does not remove it.
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp" || :' EXIT

TMPDIR="$tmp" lake lean Main.lean -- --load-dynlib="$lib" --run Main.lean "$@"
