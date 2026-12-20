#!/usr/bin/env python3
"""Resolve raw benchmark files through `reports/bench-results/raw/MANIFEST.tsv`.

Raw benchmark tarballs, logs and capsule parts are not committed. Each one is
an asset of the `bench-data` release of kim-em/hex-dev, and the committed
manifest records, per file, its path relative to `reports/bench-results/raw/`,
its SHA-256, its size and its asset URL. Scripts keep naming raw files by their
repository path (`reports/bench-results/raw/NAME`); `resolve` maps such a path
to a local file:

* a file present at that path is used as is (a capture not yet uploaded);
* otherwise the manifest entry is looked up and the file is served from the
  cache `${HEX_BENCH_RAW_CACHE:-~/.cache/hex-bench-raw}/<sha256>`, downloaded
  on a miss and verified against the manifest's size and SHA-256.

The cache is keyed by content, so every checkout on a machine shares one copy.
Split capsules (`NAME.parts.json` beside `NAME.tar.xz.partNN`) are resolved part
by part: their readers join and verify the parts themselves.

Command line:

    python3 scripts/bench/fetch_raw.py PATH...   # print the local file of each
    python3 scripts/bench/fetch_raw.py --all     # fetch every manifest entry

A PATH is either relative to `reports/bench-results/raw/` (as in the manifest)
or a path to the file under that directory. Add new raw files with
`scripts/bench/upload_raw.py`.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "reports" / "bench-results" / "raw"
MANIFEST = RAW / "MANIFEST.tsv"
REPO = "kim-em/hex-dev"
RELEASE = "bench-data"
DOWNLOADS = f"https://github.com/{REPO}/releases/download/"
ASSET_BASE = f"{DOWNLOADS}{RELEASE}/"
COLUMNS = ("path", "sha256", "size", "asset_url")
_DIGEST = re.compile(r"[0-9a-f]{64}")
_PATH = re.compile(r"[A-Za-z0-9._+-]+(/[A-Za-z0-9._+-]+)*")


@dataclass(frozen=True)
class Entry:
    path: str
    sha256: str
    size: int
    asset_url: str

    def line(self) -> str:
        return f"{self.path}\t{self.sha256}\t{self.size}\t{self.asset_url}\n"


def asset_name(path: str) -> str:
    """The flat release asset name of a manifest path."""
    return path.replace("/", "__")


def asset_url(path: str) -> str:
    return ASSET_BASE + asset_name(path)


def cache_dir() -> Path:
    return Path(os.environ.get("HEX_BENCH_RAW_CACHE") or "~/.cache/hex-bench-raw").expanduser()


def parse(text: str, where: str = "MANIFEST.tsv") -> dict[str, Entry]:
    """Parse and validate a manifest: header, one entry per path, sorted paths."""
    lines = text.splitlines()
    if not lines or tuple(lines[0].split("\t")) != COLUMNS:
        raise ValueError(f"{where}: header must be {chr(9).join(COLUMNS)!r}")
    entries: dict[str, Entry] = {}
    previous = None
    for number, line in enumerate(lines[1:], start=2):
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise ValueError(f"{where}:{number}: expected {len(COLUMNS)} tab-separated fields")
        path, digest, size, url = fields
        if not _PATH.fullmatch(path) or any(p in (".", "..") for p in path.split("/")) \
                or path == MANIFEST.name or "__" in path:
            raise ValueError(f"{where}:{number}: invalid path {path!r}")
        if not _DIGEST.fullmatch(digest):
            raise ValueError(f"{where}:{number}: invalid sha256")
        if not size.isdigit() or int(size) <= 0:
            raise ValueError(f"{where}:{number}: invalid size")
        # Any release of the repository may hold an asset (a release holds at
        # most 1000), but its name is always the encoded path.
        tag, _, name = url.removeprefix(DOWNLOADS).partition("/")
        if not url.startswith(DOWNLOADS) or not re.fullmatch(r"[A-Za-z0-9._-]+", tag) \
                or name != asset_name(path):
            raise ValueError(f"{where}:{number}: asset_url must be {DOWNLOADS}<tag>/{asset_name(path)}")
        if path in entries:
            raise ValueError(f"{where}:{number}: duplicate path {path}")
        if previous is not None and path < previous:
            raise ValueError(f"{where}:{number}: paths must be sorted")
        previous = path
        entries[path] = Entry(path, digest, int(size), url)
    return entries


_loaded: dict[tuple[Path, int], dict[str, Entry]] = {}


def load(manifest: Path | None = None) -> dict[str, Entry]:
    manifest = manifest or MANIFEST
    try:
        key = (manifest, manifest.stat().st_mtime_ns)
    except FileNotFoundError:
        return {}
    if key not in _loaded:
        _loaded[key] = parse(manifest.read_text(), str(manifest))
    return _loaded[key]


def manifest_path(path: str | os.PathLike, raw: Path | None = None) -> str | None:
    """`path` relative to the raw directory, or None if it lies outside it."""
    raw = raw or RAW
    candidate = Path(os.path.abspath(path))
    for base in (raw, raw.resolve()):
        try:
            return candidate.relative_to(base).as_posix()
        except ValueError:
            pass
    return None


def lookup(path: str | os.PathLike, manifest: Path | None = None) -> Entry | None:
    """The manifest entry of the file at `path` under the raw directory."""
    manifest = manifest or MANIFEST
    relative = manifest_path(path, manifest.parent)
    return load(manifest).get(relative) if relative is not None else None


def listed(path: str | os.PathLike, manifest: Path | None = None) -> bool:
    return lookup(path, manifest) is not None


def _sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


_verified: set[Path] = set()


def _download(entry: Entry, target: Path):
    """Stream the asset into a temporary file beside `target`, verify it, then
    rename it into place so concurrent readers never see a partial file."""
    target.parent.mkdir(parents=True, exist_ok=True)
    errors = []
    for attempt in range(3):
        handle = tempfile.NamedTemporaryFile(dir=target.parent, prefix=".partial-", delete=False)
        temporary = Path(handle.name)
        try:
            with handle:
                try:
                    with urllib.request.urlopen(entry.asset_url, timeout=120) as response:
                        shutil.copyfileobj(response, handle, 1024 ** 2)
                except OSError as error:
                    errors.append(f"urllib: {error}")
                    if not shutil.which("gh"):
                        raise
                    handle.close()
                    tag = entry.asset_url.removeprefix(DOWNLOADS).split("/")[0]
                    subprocess.run(["gh", "release", "download", tag, "-R", REPO, "--clobber",
                                    "-p", asset_name(entry.path), "-O", str(temporary)],
                                   check=True, stdout=subprocess.DEVNULL)
            size = temporary.stat().st_size
            if size != entry.size or _sha256(temporary) != entry.sha256:
                raise ValueError(f"{entry.path}: downloaded asset differs from the manifest "
                                 f"({size} bytes, expected {entry.size})")
            temporary.chmod(0o444)
            os.replace(temporary, target)
            return
        except (OSError, subprocess.CalledProcessError, ValueError) as error:
            errors.append(str(error))
            temporary.unlink(missing_ok=True)
            if attempt < 2:
                time.sleep(2 ** attempt)
    raise RuntimeError(f"cannot fetch {entry.path} from {entry.asset_url}: " + "; ".join(errors))


def fetch(entry: Entry) -> Path:
    """The cached copy of `entry`, downloading and verifying it on a miss."""
    target = cache_dir() / entry.sha256
    if target in _verified:
        return target
    if target.is_file():
        if target.stat().st_size == entry.size and _sha256(target) == entry.sha256:
            _verified.add(target)
            return target
        target.unlink()
    _download(entry, target)
    _verified.add(target)
    return target


def resolve(path: str | os.PathLike, manifest: Path | None = None) -> Path:
    """A local file with the contents of raw file `path`.

    `path` itself when it exists (including any path outside the raw
    directory), otherwise the verified cached copy of its manifest entry."""
    path = Path(path)
    if path.is_file():
        return path
    manifest = manifest or MANIFEST
    entry = lookup(path, manifest)
    if entry is None:
        raise FileNotFoundError(f"{path}: not present and not listed in {manifest}")
    return fetch(entry)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="manifest paths or paths under the raw directory")
    parser.add_argument("--all", action="store_true", help="fetch every manifest entry")
    parser.add_argument("--manifest", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.all == bool(args.paths):
        parser.error("give PATH... or --all")
    if args.all:
        entries = list(load(args.manifest).values())
        for entry in entries:
            fetch(entry)
        print(f"{len(entries)} files in {cache_dir()}")
        return 0
    status = 0
    for name in args.paths:
        entry = load(args.manifest).get(name) or lookup(name, args.manifest)
        try:
            print(fetch(entry) if entry is not None else resolve(name, args.manifest))
        except FileNotFoundError as error:
            print(f"fetch_raw: {error}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
