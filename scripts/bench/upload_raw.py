#!/usr/bin/env python3
"""Upload raw benchmark files to the `bench-data` release and list them in the manifest.

    python3 scripts/bench/upload_raw.py reports/bench-results/raw/NAME.tar.xz ...

Each FILE must lie under `reports/bench-results/raw/` (its manifest path is
its path relative to that directory), or be given `--as PATH` when a single
file is uploaded from elsewhere. For each file this

1. scans it for identifying strings with `scripts/ci/check_bench_records.py`
   (the same scan CI applied to committed raw files);
2. uploads it as the release asset `fetch_raw.asset_name(PATH)` with `gh`;
3. adds its line to `reports/bench-results/raw/MANIFEST.tsv` (sorted);
4. hardlinks or copies it into the local cache, so readers here need no download.

Commit the manifest change; the raw file itself stays untracked (it is
ignored by `.gitignore`) and may be deleted once uploaded. Assets are
append-only: a path already in the manifest is skipped when its contents are
identical and refused otherwise, so publish changed data under a new name.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts.bench import fetch_raw  # noqa: E402
from scripts.ci.check_bench_records import findings, redact, scan  # noqa: E402


def remote_assets() -> dict[str, int]:
    out = subprocess.check_output(
        ["gh", "api", f"repos/{fetch_raw.REPO}/releases/tags/{fetch_raw.RELEASE}",
         "--jq", "[.assets[] | {name, size}]"], text=True)
    return {a["name"]: a["size"] for a in json.loads(out)}


def write_manifest(entries: dict[str, fetch_raw.Entry], manifest: Path):
    text = "\t".join(fetch_raw.COLUMNS) + "\n" + "".join(entries[p].line() for p in sorted(entries))
    fetch_raw.parse(text, str(manifest))
    temporary = manifest.with_name(manifest.name + ".tmp")
    temporary.write_text(text)
    os.replace(temporary, manifest)


def seed_cache(source: Path, entry: fetch_raw.Entry):
    target = fetch_raw.cache_dir() / entry.sha256
    if target.is_file():
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(".partial-" + entry.sha256)
    temporary.unlink(missing_ok=True)
    try:
        os.link(source, temporary)
    except OSError:
        shutil.copyfile(source, temporary)
    os.replace(temporary, target)


def upload(source: Path, entry: fetch_raw.Entry, assets: dict[str, int], dry_run: bool):
    name = fetch_raw.asset_name(entry.path)
    if name in assets:
        if assets[name] != entry.size:
            raise SystemExit(f"{name}: a release asset of another size exists; use a new name")
        print(f"{name}: already uploaded")
        return
    if dry_run:
        print(f"would upload {source} as {name}")
        return
    with tempfile.TemporaryDirectory() as directory:
        staged = Path(directory) / name
        try:
            os.link(source, staged)
        except OSError:
            shutil.copyfile(source, staged)
        subprocess.run(["gh", "release", "upload", fetch_raw.RELEASE, "-R", fetch_raw.REPO,
                        str(staged)], check=True)
    print(f"uploaded {name}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--as", dest="path", help="manifest path of a single FILE outside the raw directory")
    parser.add_argument("--dry-run", action="store_true", help="scan and report without uploading")
    parser.add_argument("--manifest", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    args.manifest = args.manifest or fetch_raw.MANIFEST
    if args.path and len(args.files) != 1:
        parser.error("--as names a single FILE")
    entries = dict(fetch_raw.load(args.manifest))
    pending = []
    for source in args.files:
        if not source.is_file() or source.is_symlink():
            raise SystemExit(f"{source}: not a regular file")
        path = args.path or fetch_raw.manifest_path(source, args.manifest.parent)
        if path is None:
            raise SystemExit(f"{source} is not under {args.manifest.parent}; give --as PATH")
        if path == fetch_raw.MANIFEST.name:
            raise SystemExit("the manifest itself is not a raw file")
        # The manifest path names the published asset, so it is checked too.
        hits = findings(path, path.encode()) + scan(os.path.relpath(source.resolve(), ROOT))
        if hits:
            for hit in hits:
                print(f"identifying string: {hit}", file=sys.stderr)
            raise SystemExit(f"{redact(str(source))}: repack without identifying strings "
                             "(scripts/bench/neutral.py)")
        with source.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        entry = fetch_raw.Entry(path, digest, source.stat().st_size, fetch_raw.asset_url(path))
        # Validate the path, size and URL before anything is uploaded.
        fetch_raw.parse("\t".join(fetch_raw.COLUMNS) + "\n" + entry.line(), path)
        known = entries.get(path)
        if known is not None and known != entry:
            raise SystemExit(f"{path} is already listed with other contents; publish under a new name")
        pending.append((source, entry, known is not None))
    assets = remote_assets()
    for source, entry, known in pending:
        if known:
            print(f"{entry.path}: already listed")
            continue
        upload(source, entry, assets, args.dry_run)
        if args.dry_run:
            continue
        entries[entry.path] = entry
        write_manifest(entries, args.manifest)
        seed_cache(source, entry)
    return 0


if __name__ == "__main__":
    sys.exit(main())
