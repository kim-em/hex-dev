#!/usr/bin/env python3
"""Keep raw benchmark archives out of git and their manifest append-only.

Raw archives are assets of the `bench-data` release, listed in
`reports/bench-results/raw/MANIFEST.tsv` (SPEC/benchmarking.md
§Reproducibility contract; `scripts/bench/fetch_raw.py`). This fails if

* any file other than the manifest is tracked under `reports/bench-results/raw/`
  (upload it with `scripts/bench/upload_raw.py` instead of committing it);
* the manifest is malformed (`fetch_raw.parse`: header, sorted unique paths,
  SHA-256, size, asset URL);
* with `--base REV`, a manifest line present at REV was removed or changed:
  committed reports and records cite those contents, so publish changed data
  under a new name.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts.bench import fetch_raw  # noqa: E402

DIRECTORY = fetch_raw.RAW.relative_to(ROOT).as_posix()
MANIFEST = fetch_raw.MANIFEST.relative_to(ROOT).as_posix()


def problems(tracked: list[str], text: str | None, base_text: str | None) -> list[str]:
    out = [f"{name}: raw archives are not committed; upload with scripts/bench/upload_raw.py"
           for name in tracked if name != MANIFEST]
    if text is None:
        return out + [f"{MANIFEST} is missing"]
    try:
        entries = fetch_raw.parse(text, MANIFEST)
    except ValueError as error:
        return out + [str(error)]
    if base_text is not None:
        for path, entry in fetch_raw.parse(base_text, f"{MANIFEST} at base").items():
            if entries.get(path) != entry:
                out.append(f"{MANIFEST}: the entry for {path} was removed or changed; "
                           "manifest entries are append-only")
    return out


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True, stderr=subprocess.DEVNULL)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="also require every manifest entry at this revision to be unchanged")
    args = parser.parse_args(argv)
    tracked = git("ls-files", "-z", "--", DIRECTORY).split("\0")
    tracked = [name for name in tracked if name]
    path = ROOT / MANIFEST
    text = path.read_text() if path.is_file() else None
    base_text = None
    if args.base:
        try:
            base_text = git("show", f"{args.base}:{MANIFEST}")
        except subprocess.CalledProcessError:
            base_text = None  # the base predates the manifest
    found = problems(tracked, text, base_text)
    for problem in found:
        print(problem, file=sys.stderr)
    if found:
        return 1
    print(f"{MANIFEST}: {len(fetch_raw.parse(text))} entries; nothing else tracked under {DIRECTORY}/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
