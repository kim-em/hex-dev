#!/usr/bin/env python3
"""Pack a HexGroebner comparator sweep directory into a committable capsule.

    scripts/bench/groebner_comparator_capsule.py SWEEP OUT.tar.xz [--replace OLD=NEW ...]

The capsule keeps every sample, metadata, analysis, input, RSS and log file.
Process outputs (`.stdout`, `.stderr`, `.basis`, `.gb`) over `--max-output` bytes
are replaced by their SHA-256 in `omitted-outputs.sha256`, computed before
any rewriting. Every retained text file has the measurement host's
identifying strings rewritten: the Hex checkout root becomes `<repo>`, the
home directory (and its resolved form) `~`, the short and fully qualified
host names the neutral label of `scripts/bench/neutral.py` (`dev-desktop`)
and the login name `<user>`, plus any `--replace` pairs, applied first. The tar is
written with sorted entries, zero mtimes and numeric owner 0, so it carries
no local account names. Run it on a copy if the sweep must stay untouched;
it rewrites SWEEP in place.
"""
from __future__ import annotations

import argparse
import getpass
import hashlib
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.neutral import host, host_names  # noqa: E402

OUTPUTS = (".stdout", ".stderr", ".basis", ".gb")  # .gb: mathicgb's minimal basis
MAX_OUTPUT = 64 * 1024  # default --max-output: larger outputs are hashed, then unlinked
# A directory's digests of outputs already dropped (`omit`), relative to it.
OMITTED = ".omitted-outputs.sha256"


def record_omitted(directory, entries):
    """Add `(path, sha256)` digests of outputs under `directory` that a capsule
    omits to `directory`'s sidecar, replacing an earlier digest of the same path.
    The packer folds sidecars into `omitted-outputs.sha256`."""
    directory = Path(directory)
    if not entries:
        return
    side = directory / OMITTED
    lines = {}
    for line in (side.read_text().splitlines() if side.exists() else []):
        lines[line.split("  ", 1)[1]] = line
    for path, digest in entries:
        name = str(Path(path).relative_to(directory))
        lines[name] = f"{digest}  {name}"
    temporary = side.with_name(side.name + ".tmp")
    temporary.write_text("\n".join(sorted(lines.values())) + "\n")
    temporary.replace(side)


def omitted(path, size):
    """Whether a capsule omits an output at `path` of `size` bytes."""
    return Path(path).suffix in OUTPUTS and size > MAX_OUTPUT


def omit(directory, paths):
    """Hash, then delete, the outputs among `paths` (files under `directory`)
    that a capsule omits: the packer's suffixes, over its default size limit.
    The digests go to `directory`'s sidecar before any output is removed; the
    packer folds sidecars into `omitted-outputs.sha256`, so the capsule is the
    same as when it hashes the outputs itself."""
    found = []
    for path in sorted(Path(p) for p in paths):
        if path.is_file() and omitted(path, path.stat().st_size):
            digest = hashlib.sha256()
            with path.open("rb") as stream:
                for chunk in iter(lambda: stream.read(1 << 20), b""):
                    digest.update(chunk)
            found.append((path, digest.hexdigest()))
    record_omitted(directory, found)
    for path, _ in found:
        path.unlink()


def replacements(extra):
    pairs = [tuple(item.split("=", 1)) for item in extra]
    home = Path.home()
    pairs += [(str(ROOT), "<repo>"), (str(home.resolve()), "~"), (str(home), "~"),
              *((name, host()) for name in host_names() if name != host()), (getpass.getuser(), "<user>")]
    seen, ordered = set(), []
    for old, new in pairs:
        if old and old not in seen:
            seen.add(old)
            ordered.append((old, new))
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-output", type=int, default=MAX_OUTPUT)
    parser.add_argument("--replace", action="append", default=[], metavar="OLD=NEW")
    args = parser.parse_args()
    sweep = args.sweep.resolve()
    pairs = replacements(args.replace)
    leaks = [old for old, new in pairs if new == host() or new == "<user>"]
    omitted = sweep / "omitted-outputs.sha256"
    lines = omitted.read_text().splitlines() if omitted.exists() else []
    for side in sorted(sweep.rglob(OMITTED)):
        for line in side.read_text().splitlines():
            if line:
                digest, name = line.split("  ", 1)
                lines.append(f"{digest}  {sweep.name}/{(side.parent / name).relative_to(sweep)}")
        side.unlink()
    for path in sorted(p for p in sweep.rglob("*") if p.is_file()):
        if path.suffix in OUTPUTS and path.stat().st_size > args.max_output:
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            lines.append(f"{digest}  {sweep.name}/{path.relative_to(sweep)}")
            path.unlink()
    if lines:
        omitted.write_text("\n".join(sorted(set(lines))) + "\n")
    for path in sorted(p for p in sweep.rglob("*") if p.is_file()):
        data = path.read_bytes()
        if b"\0" in data:
            continue
        text = data.decode("utf-8", errors="surrogateescape")
        for old, new in pairs:
            text = text.replace(old, new)
        rewritten = text.encode("utf-8", errors="surrogateescape")
        if rewritten != data:
            path.write_bytes(rewritten)
    for path in sweep.rglob("*"):
        if path.is_file() and any(s.encode() in path.read_bytes() for s in leaks):
            raise SystemExit(f"identifying string remains in {path}")
    subprocess.run(["tar", "--sort=name", "--mtime=@0", "--owner=0", "--group=0", "--numeric-owner",
                    "-cJf", str(args.output.resolve()), "-C", str(sweep.parent), sweep.name], check=True)
    print(hashlib.sha256(args.output.read_bytes()).hexdigest(), args.output)


if __name__ == "__main__":
    main()
