"""Neutral host and path labels for committed benchmark records.

Records under `reports/` are public. They name the measuring
machine by a neutral label (`dev-desktop`, or `$HEX_BENCH_HOST` when set),
never by its hostname, and name files relative to the repository root or
as `~/...`, never by an absolute path under the account's home directory.
`scripts/ci/check_bench_records.py` enforces this on the committed records.

Importing this module sets `LEAN_BENCH_HOST` to `host()` in the process
environment, so every lean-bench binary a collector launches records the
neutral label in its `hostname` field and `host=` report header.

`neutral` rewrites every string in a JSON-shaped value; recorders apply it
where they serialize, so commands, binary paths and environment snapshots
are all covered without each field being handled separately.
"""
from __future__ import annotations

import os
import socket
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HOST_ENV = "HEX_BENCH_HOST"
DEFAULT_HOST = "dev-desktop"


LEAN_BENCH_HOST_ENV = "LEAN_BENCH_HOST"

# An EC2-style internal hostname, `ip-10-0-0-1` optionally followed by a
# domain such as `.us-west-2.compute.internal`. `phase6_compare.scrub_text`
# replaces it with `host()`; `scripts/ci/check_bench_records.py` rejects it.
EC2_HOST = r"\bip-\d+-\d+-\d+-\d+(?:\.[\w-]+)*"


def host() -> str:
    """The label recorded for the measuring machine."""
    return os.environ.get(HOST_ENV) or DEFAULT_HOST


os.environ[LEAN_BENCH_HOST_ENV] = host()


def uname() -> list[str]:
    """`os.uname()` with the node name replaced by `host()`."""
    fields = list(os.uname())
    fields[1] = host()
    return fields


def host_names() -> list[str]:
    """This machine's short and fully qualified names, longest first.

    Names under four characters are skipped: replacing them as substrings
    would corrupt unrelated text, and they identify nothing.
    """
    names = {os.uname().nodename, socket.gethostname(), socket.getfqdn()}
    names |= {name.split(".")[0] for name in names}
    return sorted((n for n in names if len(n) >= 4 and n != "localhost"), key=len, reverse=True)


def _replacements() -> list[tuple[str, str]]:
    home = Path.home()
    pairs = []
    for root in (ROOT, ROOT.absolute()):
        pairs += [(f"{root}/", ""), (str(root), ".")]
    pairs += [(str(home.resolve()), "~"), (str(home), "~")]
    label = host()
    # Longest first, so a fully qualified name is not left with a domain tail.
    pairs += [(name, label) for name in host_names() if name != label]
    seen, ordered = set(), []
    for old, new in pairs:
        if old not in seen and old not in ("/", "."):
            seen.add(old)
            ordered.append((old, new))
    return ordered


_PAIRS: list[tuple[str, str]] | None = None


def neutral_text(text: str) -> str:
    global _PAIRS
    if _PAIRS is None:
        _PAIRS = _replacements()
    for old, new in _PAIRS:
        text = text.replace(old, new)
    return text


def neutral(value):
    """A copy of a JSON-shaped value with host names and home paths replaced."""
    if isinstance(value, str):
        return neutral_text(value)
    if isinstance(value, Path):
        return neutral_text(str(value))
    if isinstance(value, dict):
        return {neutral(k) if isinstance(k, str) else k: neutral(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [neutral(v) for v in value]
    return value


def neutral_file(path: Path) -> None:
    """Rewrite a text file in place; binary files are left untouched."""
    data = path.read_bytes()
    try:
        text = data.decode()
    except UnicodeDecodeError:
        return
    cleaned = neutral_text(text)
    if cleaned != text:
        path.write_text(cleaned)
