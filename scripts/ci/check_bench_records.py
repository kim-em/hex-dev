#!/usr/bin/env python3
"""Fail if committed reports name the measuring machine or account.

Everything under `reports/` (benchmark records, logs and notes) is public.
It must carry the neutral host label of `scripts/bench/neutral.py` rather
than a hostname, and repository-relative or `~/...` paths rather than
absolute paths under a home directory. This scans every tracked file under the directory,
including the members (contents and names) of committed tar, gzip, xz and
zip archives, and every file and member name, for:

* an internal desktop hostname (`dev-dsk-...`);
* an EC2-style internal hostname (`ip-N-N-N-N`, optionally with a domain such as
  `.<region>.compute.internal`), wherever it starts at an ASCII word boundary, so
  also inside a hyphenated name such as `node-ip-...`, and whatever follows
  the last number; the pattern is `neutral.EC2_HOST`;
* a path under `/local/home/`;
* a path under `/home/<user>/`, except the users in `PUBLIC_HOMES`;
* a tar member whose owner or group is not root: its user and group names
  must be empty, `root` or `0`, and its numeric uid and gid zero, in the
  member header and in any PAX extended header. Pack with
  `tar --owner=0 --group=0 --numeric-owner`.

`PUBLIC_HOMES` lists home directories that are not private: `runner` is the
GitHub-hosted runner, `conda` the conda-forge build prefix baked into
comparator binaries, and `demin` a path inside the committed upstream
Groebner.jl source. Profiles truncate strings, so a prefix of one of these
names (`/home/ru`) is accepted too.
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
from functools import partial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts.bench.neutral import EC2_HOST  # noqa: E402

DIRECTORY = "reports"
PUBLIC_HOMES = ("runner", "conda", "demin")
_PUBLIC = sorted({h[:n] for h in PUBLIC_HOMES for n in range(1, len(h) + 1)}, key=len, reverse=True)
PATTERN = re.compile(
    rb"dev-dsk-[A-Za-z0-9]|/local/home/|/home/(?!(?:%s)(?![A-Za-z0-9_.-]))[A-Za-z_][A-Za-z0-9_.-]*|%s"
    % (b"|".join(re.escape(h.encode()) for h in _PUBLIC), EC2_HOST.encode()))
NEUTRAL_OWNERS = ("", "root", "0")
ARCHIVE = re.compile(r"\.(tar|tgz|tar\.(gz|xz|bz2)|gz|xz|bz2|zip)$")


EC2 = re.compile(EC2_HOST.encode())
# ASCII, so the label redactor sees the same word boundaries as the bytes scan.
EC2_LABEL = re.compile(EC2_HOST, re.ASCII)


def redact(label: str) -> str:
    """`label` with any EC2-style hostname (as in an archive member name) hidden."""
    return EC2_LABEL.sub("ip-...", label)


def findings(name: str, data: bytes) -> list[str]:
    match = PATTERN.search(data)
    if not match:
        return []
    # Print only a category or a prefix, so a failing public CI log does not
    # repeat the leak: a 16-byte prefix already spells out a short EC2 name,
    # also when it follows `/home/`.
    if EC2.search(match.group()):
        return [f"{redact(name)}: EC2-style hostname ip-..."]
    return [f"{redact(name)}: {match.group()[:16].decode(errors='replace')}..."]


def owner_findings(label: str, member: tarfile.TarInfo) -> list[str]:
    # PAX `uname`/`gname`/`uid`/`gid` records override the ustar fields; check both.
    pax = member.pax_headers
    names = [member.uname, member.gname, pax.get("uname", ""), pax.get("gname", "")]
    ids = [member.uid, member.gid, pax.get("uid", "0"), pax.get("gid", "0")]
    neutral = all(n in NEUTRAL_OWNERS for n in names) and all(str(i) == "0" for i in ids)
    # Do not print the owner: a failing public CI log would repeat the leak.
    return [] if neutral else [f"{redact(label)}: owner is not root (repack with --owner=0 --group=0 --numeric-owner)"]


def scan_archive(path: Path, data: bytes) -> list[str]:
    name = str(path)
    if re.search(r"\.(tar|tgz|tar\.(gz|xz|bz2))$", name):
        out = []
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            for member in archive:
                label = f"{name}!{member.name}"
                out += findings(label, member.name.encode())
                out += owner_findings(label, member)
                if member.isfile():
                    out += findings(label, archive.extractfile(member).read())
        return out
    if name.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            return [hit for member in archive.namelist()
                    for hit in findings(f"{name}!{member}", member.encode() + b"\n" + archive.read(member))]
    opener = {".gz": gzip.decompress, ".xz": lzma.decompress, ".bz2": bz2.decompress}[path.suffix]
    return findings(name, data) + findings(name, opener(data))


def scan(name: str, root: Path = ROOT) -> list[str]:
    """Findings for the tracked file `name`: its path, then its contents."""
    return findings(name, name.encode()) + scan_contents(name, root)


def scan_contents(name: str, root: Path = ROOT) -> list[str]:
    path = root / name
    try:
        data = path.read_bytes()
    except (FileNotFoundError, IsADirectoryError):
        return []
    except OSError as error:
        # The message repeats the path; print only the redacted name and the type.
        return [f"{redact(name)}: unreadable ({type(error).__name__})"]
    if ARCHIVE.search(name):
        try:
            return scan_archive(Path(name), data)
        except (tarfile.TarError, zipfile.BadZipFile, OSError, EOFError, lzma.LZMAError,
                RuntimeError) as error:
            # Print only the error type: messages can quote member names (an
            # encrypted ZIP member raises RuntimeError), escaped past redaction.
            return [f"{redact(name)}: unreadable archive ({type(error).__name__})"]
    return findings(name, data)


def tracked(directory: str) -> list[str]:
    listing = subprocess.check_output(["git", "ls-files", "-z", "--", directory], cwd=ROOT)
    return [n.decode() for n in listing.split(b"\0") if n]


def changed(directory: str, base: str) -> list[str]:
    """Files under `directory` added or modified between `base` and `HEAD`."""
    listing = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "--diff-filter=d", base, "HEAD",
         "--", directory], cwd=ROOT)
    return [n.decode() for n in listing.split(b"\0") if n]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="files to check (default: all tracked reports)")
    parser.add_argument("--base", help="check only the reports changed since this revision; "
                        "the tree at the revision is assumed already checked")
    args = parser.parse_args(argv)
    if args.base and args.paths:
        parser.error("--base and explicit paths are exclusive")
    if args.base:
        names = changed(DIRECTORY, args.base)
        if not names:
            print(f"no report files changed since {args.base}")
            return 0
    else:
        names = args.paths or tracked(DIRECTORY)
    with ProcessPoolExecutor() as pool:
        hits = [hit for found in pool.map(partial(scan, root=ROOT), names, chunksize=16) for hit in found]
    for hit in hits:
        print(f"identifying string in report: {hit}", file=sys.stderr)
    if hits:
        print("Record the neutral host label and relative paths (scripts/bench/neutral.py).",
              file=sys.stderr)
        return 1
    print(f"checked {len(names)} report files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
