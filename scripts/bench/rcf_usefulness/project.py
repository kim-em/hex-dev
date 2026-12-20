"""The generated Lake project that the `rcf` usefulness harness runs in.

The harness needs a few Mathlib-dependent Lean helpers (`lean/RcfUse/*.lean.in`):
goal rendering, call-site capture, statement classification, and the timing
command. They are templates, not library
source, so no Hex target or bench target imports Mathlib through them.

`ensure()` writes them into `.lake/rcf-usefulness/` (ignored by git), as a
Lake project that requires the monorepo by path and shares its package
directory, then runs `lake build` there and elaborates the attempts' imports
once (`Warm.lean`), so that no timed attempt builds a dependency. Hex and
Mathlib build once, in the monorepo's `.lake`. Files are rewritten only when
they change, so a rerun rebuilds nothing.
"""
from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = ROOT / ".lake" / "rcf-usefulness"

LAKEFILE = """name = "rcfUsefulness"
version = "0.1.0"
defaultTargets = ["RcfUse"]
packagesDir = "../packages"

[[require]]
name = "Hex"
path = "../.."

[[lean_lib]]
name = "RcfUse"
"""

# Every import of an attempt (`run_corpus.HEADER` and the `rcf+pi` arm).
WARM = """import Mathlib
import HexRealTactic
import HexRealCoefficients
import HexRealCoefficients.Pi
import RcfUse.Run
import RcfUse.Steps
"""


def _write(path: Path, text: str) -> None:
    if not path.exists() or path.read_text() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def run(cmd: list[str], **kw: object) -> None:
    """Run `cmd`, passing a stop signal on to it; raise if it fails."""
    p = subprocess.Popen(cmd, **kw)  # type: ignore[call-overload]

    def forward(signum: int, _frame: object) -> None:
        p.send_signal(signum)

    sigs = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)
    old = {s: signal.signal(s, forward) for s in sigs}
    try:
        rc = p.wait()
    finally:
        for s, h in old.items():
            signal.signal(s, h)
    if rc:
        raise subprocess.CalledProcessError(rc, cmd)


def _revs(manifest: Path) -> dict[str, str | None]:
    return {p["name"]: p.get("rev") for p in json.loads(manifest.read_text())["packages"]}


def _sync_manifest() -> None:
    """Drop the project's manifest unless it pins exactly the monorepo's
    packages, at the same revisions, plus the monorepo itself. The two share a
    package directory, so a stale pin would check the shared package out at
    the old revision."""
    own = PROJECT / "lake-manifest.json"
    if not own.exists():
        return
    root = _revs(ROOT / "lake-manifest.json")
    mine = _revs(own)
    hex_ok = any(p["name"] == "Hex" and p.get("type") == "path" and p.get("dir") == "../.."
                 for p in json.loads(own.read_text())["packages"])
    mine.pop("Hex", None)
    if not hex_ok or mine != root:
        own.unlink()


def ensure(build: bool = True) -> Path:
    """Write the project and build it; return its directory."""
    _sync_manifest()
    _write(PROJECT / "lakefile.toml", LAKEFILE)
    _write(PROJECT / "lean-toolchain", (ROOT / "lean-toolchain").read_text())
    for t in sorted((HERE / "lean").rglob("*.lean.in")):
        rel = t.relative_to(HERE / "lean").with_suffix("")
        _write(PROJECT / rel, t.read_text())
    if build:
        run(["lake", "build"], cwd=PROJECT)
        _write(PROJECT / "Warm.lean", WARM)
        # `lake lean` leaves a temporary file per call (leanprover/lean4#17238).
        tmp = tempfile.mkdtemp(prefix="rcfuse-warm-", dir="/var/tmp")
        try:
            run(["lake", "lean", "Warm.lean"], cwd=PROJECT, env=dict(os.environ, TMPDIR=tmp))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return PROJECT
