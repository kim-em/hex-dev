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
# Run after `lake build HexManual HexManual.Theme`.

set -euo pipefail

# Builds MD4Lean's shared library if needed and prints its path.
lib="$(lake query @MD4Lean/MD4Lean:shared)"
test -f "$lib" || { echo "render_manual.sh: no shared library at '$lib'" >&2; exit 1; }

exec lake env lean --load-dynlib="$lib" --run Main.lean "$@"
