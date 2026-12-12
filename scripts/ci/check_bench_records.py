#!/usr/bin/env python3
"""Fail if committed benchmark records name the measuring machine or account.

Records under `reports/bench-results` are public. They must carry the
neutral host label of `scripts/bench/neutral.py` rather than a hostname,
and repository-relative or `~/...` paths rather than absolute paths under a
home directory. This scans every tracked file under the directory,
including the members (contents and names) of committed tar, gzip, xz and
zip archives, for:

* an internal desktop hostname (`dev-dsk-...`);
* a path under `/local/home/`;
* a path under `/home/<user>/`, except the users in `PUBLIC_HOMES`.

`PUBLIC_HOMES` lists home directories that are not private: `runner` is the
GitHub-hosted runner, `kim` the retired personal measurement host (whose
records predate this check), `conda` the conda-forge build prefix baked into
comparator binaries, and `demin` a path inside the committed upstream
Groebner.jl source. Profiles truncate strings, so a prefix of one of these
names (`/home/ki`) is accepted too. `PENDING` lists files with known leaks
that are being scrubbed separately; remove an entry once its file is clean.
"""
from __future__ import annotations

import argparse
import bz2
import gzip
import io
import lzma
import re
import subprocess
import sys
import tarfile
import zipfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = "reports/bench-results"
PUBLIC_HOMES = ("runner", "kim", "conda", "demin")
_PUBLIC = sorted({h[:n] for h in PUBLIC_HOMES for n in range(1, len(h) + 1)}, key=len, reverse=True)
PATTERN = re.compile(
    rb"dev-dsk-[A-Za-z0-9]|/local/home/|/home/(?!(?:%s)(?![A-Za-z0-9_.-]))[A-Za-z_][A-Za-z0-9_.-]*"
    % b"|".join(re.escape(h.encode()) for h in _PUBLIC))
PENDING = {
    "reports/bench-results/hex-mv-factor-sqf-a7f72a9e1/run.sh",
    "reports/bench-results/real-closure-local-signs/capture.tar.gz",
}
ARCHIVE = re.compile(r"\.(tar|tgz|tar\.(gz|xz|bz2)|gz|xz|bz2|zip)$")


def findings(name: str, data: bytes) -> list[str]:
    match = PATTERN.search(data)
    # Print only a prefix, so a failing public CI log does not repeat the leak.
    return [f"{name}: {match.group()[:16].decode(errors='replace')}..."] if match else []


def scan_archive(path: Path, data: bytes) -> list[str]:
    name = str(path)
    if re.search(r"\.(tar|tgz|tar\.(gz|xz|bz2))$", name):
        out = []
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            for member in archive:
                label = f"{name}!{member.name}"
                out += findings(label, member.name.encode())
                if member.isfile():
                    out += findings(label, archive.extractfile(member).read())
        return out
    if name.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            return [hit for member in archive.namelist()
                    for hit in findings(f"{name}!{member}", member.encode() + b"\n" + archive.read(member))]
    opener = {".gz": gzip.decompress, ".xz": lzma.decompress, ".bz2": bz2.decompress}[path.suffix]
    return findings(name, data) + findings(name, opener(data))


def scan(name: str) -> list[str]:
    path = ROOT / name
    try:
        data = path.read_bytes()
    except (FileNotFoundError, IsADirectoryError):
        return []
    if ARCHIVE.search(name):
        try:
            return scan_archive(Path(name), data)
        except (tarfile.TarError, zipfile.BadZipFile, OSError, EOFError, lzma.LZMAError) as error:
            return [f"{name}: unreadable archive ({error})"]
    return findings(name, data)


def tracked(directory: str) -> list[str]:
    listing = subprocess.check_output(["git", "ls-files", "-z", "--", directory], cwd=ROOT)
    return [n.decode() for n in listing.split(b"\0") if n]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="files to check (default: all tracked records)")
    args = parser.parse_args(argv)
    names = args.paths or [n for n in tracked(DIRECTORY) if n not in PENDING]
    with ProcessPoolExecutor() as pool:
        hits = [hit for found in pool.map(scan, names, chunksize=16) for hit in found]
    for hit in hits:
        print(f"identifying string in benchmark record: {hit}", file=sys.stderr)
    if hits:
        print("Record the neutral host label and relative paths (scripts/bench/neutral.py).",
              file=sys.stderr)
        return 1
    print(f"checked {len(names)} benchmark records")
    return 0


if __name__ == "__main__":
    sys.exit(main())
