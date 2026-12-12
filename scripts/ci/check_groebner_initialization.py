#!/usr/bin/env python3
"""Verify the standalone driver's selected initializer, without timing thresholds."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def pinned() -> str:
    """The reviewed compiler revision, read from `hexgroebnerInitialize`."""
    lakefile = (ROOT / "lakefile.lean").read_text()
    target = re.search(r"^target hexgroebnerInitialize\b.*?(?=^\S)", lakefile, re.M | re.S)
    found = re.findall(r'^\s*if\s+Lean\.githash\s*==\s*"([0-9a-f]{40})"',
                       target.group(0) if target else "", re.M)
    if len(found) != 1:
        raise SystemExit("expected one pinned revision in lakefile.lean's hexgroebnerInitialize")
    return found[0]


def symbols(binary: Path) -> set[str]:
    output = subprocess.check_output(["nm", "-g", str(binary)], text=True)
    return {
        fields[-1].removeprefix("_")
        if fields[-1].startswith("_initialize_")
        else fields[-1]
        for line in output.splitlines()
        if len(fields := line.split()) >= 3 and fields[-2] != "U"
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--default", type=Path, default=ROOT / ".lake/build/bin/hexgroebner_compute"
    )
    parser.add_argument(
        "--reference",
        type=Path,
        default=ROOT / ".lake/build/bin/hexgroebner_compute_full",
    )
    parser.add_argument(
        "--require-pinned",
        action="store_true",
        help="fail unless the reviewed revision's minimal initializer is linked (CI)",
    )
    args = parser.parse_args()
    reviewed = pinned()
    revision = subprocess.check_output(
        ["lake", "env", "lean", "--githash"], cwd=ROOT, text=True
    ).strip()
    # A toolchain bump otherwise silently selects ordinary initialization,
    # which links all of libLean into the drivers.
    if args.require_pinned and revision != reviewed:
        raise SystemExit(
            f"compiler revision {revision} is not the reviewed {reviewed}: check the "
            "initialize_minimal contract and move the pin in lakefile.lean"
        )
    prefix = Path(
        subprocess.check_output(
            ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, text=True
        ).strip()
    )
    archive = prefix / "lib/lean/libinitialize_minimal.a"
    minimal = revision == reviewed and archive.is_file()
    if args.require_pinned and not minimal:
        raise SystemExit(f"the reviewed SDK has no {archive.name}")
    marker = "initialize_Lean_Elab_Frontend"
    reference, default = symbols(args.reference), symbols(args.default)
    assert marker in reference, "full-init reference lost the frontend initializer"
    assert (marker not in default) == minimal, (
        "default executable has the wrong initializer"
    )
    print(
        json.dumps(
            {
                "minimal_initialization": minimal,
                "compiler_revision": revision,
                "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest()
                if minimal
                else None,
            }
        )
    )


if __name__ == "__main__":
    main()
