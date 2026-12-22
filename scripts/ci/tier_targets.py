#!/usr/bin/env python3
"""Lake targets that build in the algorithmic release tier alone.

The nightly-testing lane (SPEC/CI.md §"Nightly-testing lane") builds hex
against a Lean nightly with `<config>` copied over the runner's `lakefile.lean`, where `<config>` is
`lakefile.lean` with every top-level `require` removed (`--config`), so
Mathlib, TauCeti and the development dependencies are never resolved. The
algorithmic libraries need none of them: their published repositories have no
requirements, and `doc.verso` is a core option. Only targets whose import closure stays
inside Lean core, the algorithmic libraries (PLAN/Releases.md §"Release
tiers") and repository modules owned by no other tier can build there. This
script lists them, derived from `lakefile.lean` and `libraries.yml`:

- every `lean_lib` all of whose modules qualify, by name;
- every qualifying module of a `lean_lib` that does not qualify as a whole,
  as `+Module`, so mixed test libraries still contribute their algorithmic
  tests.

Executables are left out; their drivers' `lean_lib`s are not.

A module qualifies when it belongs to Lean core, or is a file in this
repository whose top-level name is not a mathlib- or tauceti-tier library and
whose imports all qualify. A module found in neither place belongs to another
package (Mathlib, TauCeti, LeanBench, ...) and does not.

Usage: `tier_targets.py` prints the targets space separated; `--check` fails
when an algorithmic library's own `lean_lib` does not qualify; `--config PATH`
writes the requirement-free Lake configuration.

Stdlib only.
"""
from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from check_dag import CORE_IMPORT_ROOTS, header_imports  # noqa: E402
from lake_targets import parse  # noqa: E402
from libgraph import TIER_ALGORITHMIC, library_tiers, load_libraries  # noqa: E402

SRC_DIR = re.compile(r'^\s*srcDir\s*:=\s*"([^"]*)"')
ROOT = re.compile(r"^\s*root\s*:=\s*`([A-Za-z0-9_.]+)")
LIST_START = re.compile(r"^\s*(roots|globs)\s*:=\s*#\[")
GLOB_ENTRY = re.compile(r"(?:\.(one|submodules|andSubmodules)\s+)?`([A-Za-z0-9_.]+)")


@dataclass
class Declaration:
    kind: str
    name: str
    src_dir: str = "."
    modules: list[str] = field(default_factory=list)
    submodules: list[str] = field(default_factory=list)
    roots: list[str] = field(default_factory=list)

    def is_local(self, module: str) -> bool:
        """Lake's `LeanLib.isLocalModule`: the library `+module` resolves to."""
        def under(prefix: str, strict: bool) -> bool:
            return module.startswith(prefix + ".") or (not strict and module == prefix)
        return (any(under(root, False) for root in self.roots)
                or module in self.modules
                or any(under(prefix, True) for prefix in self.submodules))


def declarations(text: str) -> list[Declaration]:
    """Each target's source directory and its root and glob modules."""
    lines = text.splitlines()
    starts = {target.line - 1: target for target in parse(text)[0]}
    result: list[Declaration] = []
    for index, target in sorted(starts.items()):
        declaration = Declaration(target.kind, target.name)
        body: list[str] = []
        for line in lines[index + 1:]:
            if line and not line[0].isspace():
                break
            body.append(line.split("--", 1)[0])
        lists: dict[str, list[str]] = {}
        buffer: list[str] | None = None
        key = ""
        for line in body:
            if (match := SRC_DIR.match(line)):
                declaration.src_dir = match.group(1)
            if (match := ROOT.match(line)):
                lists["root"] = [f"`{match.group(1)}"]
            if buffer is None and (match := LIST_START.match(line)):
                key, buffer = match.group(1), []
            if buffer is not None:
                buffer.append(line)
                if "]" in line:
                    lists[key] = [" ".join(buffer)]
                    buffer = None
        if target.kind == "lean_lib":
            # Lake builds a library's globs, which default to its roots, which
            # default to its name.
            roots = lists.get("roots") or [f"`{target.name}"]
            declaration.roots = [name for _, name in GLOB_ENTRY.findall(" ".join(roots))]
            entries = lists.get("globs") or roots
        else:
            entries = lists.get("root") or [f"`{target.name}"]
        for kind, name in GLOB_ENTRY.findall(" ".join(entries)):
            if kind in ("", "one", "andSubmodules"):
                declaration.modules.append(name)
            if kind in ("submodules", "andSubmodules"):
                declaration.submodules.append(name)
        result.append(declaration)
    return result


class Closure:
    """Which modules build with Lean core and the algorithmic tier alone."""

    def __init__(self, root: Path, src_dirs: list[str], excluded: set[str]) -> None:
        self.root = root
        self.src_dirs = list(dict.fromkeys(src_dirs))
        self.excluded = excluded
        self.memo: dict[str, bool] = {}

    def path(self, module: str, src_dir: str | None = None) -> Path | None:
        relative = Path(*module.split(".")).with_suffix(".lean")
        for directory in ([src_dir] if src_dir is not None else []) + self.src_dirs:
            candidate = self.root / directory / relative
            if candidate.is_file():
                return candidate
        return None

    def qualifies(self, module: str, src_dir: str | None = None) -> bool:
        if module in self.memo:
            return self.memo[module]
        top = module.split(".", 1)[0]
        if top in CORE_IMPORT_ROOTS:
            return True
        if top in self.excluded:
            self.memo[module] = False
            return False
        path = self.path(module, src_dir)
        if path is None:
            self.memo[module] = False
            return False
        # Assume success while walking, so an import cycle cannot recurse forever.
        self.memo[module] = True
        result = all(self.qualifies(imported)
                     for imported in header_imports(path.read_text(encoding="utf-8")))
        self.memo[module] = result
        return result

    def modules(self, declaration: Declaration) -> list[str]:
        found = list(declaration.modules)
        for prefix in declaration.submodules:
            directory = self.root / declaration.src_dir / Path(*prefix.split("."))
            found.extend(
                ".".join(path.relative_to(self.root / declaration.src_dir)
                         .with_suffix("").parts)
                for path in sorted(directory.rglob("*.lean")))
        return found


def tier_targets(root: Path = REPO_ROOT) -> tuple[list[str], list[str]]:
    """The algorithmic build targets, and the algorithmic libraries left out."""
    libraries = load_libraries(root / "libraries.yml")
    tiers = library_tiers(libraries)
    excluded = {name for name in libraries if tiers.get(name) != TIER_ALGORITHMIC}
    decls = declarations((root / "lakefile.lean").read_text(encoding="utf-8"))
    closure = Closure(root, [d.src_dir for d in decls] + ["."], excluded)
    libraries_in_order = [d for d in decls if d.kind == "lean_lib"]

    def resolvable(module: str) -> bool:
        # `lake build +M` builds M with the first library that claims it; skip a
        # module that library would look for in another source directory.
        owner = next((d for d in libraries_in_order if d.is_local(module)), None)
        return owner is not None and (
            closure.root / owner.src_dir / Path(*module.split("."))
        ).with_suffix(".lean").is_file()

    targets: list[str] = []
    whole: set[str] = set()
    for declaration in decls:
        # Executables are left out: linking them adds a long tail of work but
        # no elaboration the libraries' and drivers' modules do not already do.
        if declaration.kind != "lean_lib":
            continue
        modules = closure.modules(declaration)
        good = [m for m in modules if closure.qualifies(m, declaration.src_dir)]
        if modules and len(good) == len(modules):
            targets.append(declaration.name)
            whole.add(declaration.name)
        else:
            targets.extend(f"+{module}" for module in good
                           if resolvable(module))
    missing = [name for name, tier in tiers.items()
               if tier == TIER_ALGORITHMIC and name not in whole]
    return list(dict.fromkeys(targets)), missing


REQUIRE = re.compile(r"^require\s")


def without_requires(text: str) -> str:
    """`lakefile.lean` without its top-level `require` commands.

    A requirement is a column-0 `require` line and the indented lines that
    continue it.
    """
    kept: list[str] = []
    inside = False
    for line in text.split("\n"):
        if REQUIRE.match(line):
            inside = True
            continue
        if inside and line.strip() and line[0].isspace():
            continue
        inside = False
        kept.append(line)
    return "\n".join(kept)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--check", action="store_true",
                        help="fail if an algorithmic library itself does not qualify")
    parser.add_argument("--config", type=Path,
                        help="write lakefile.lean without its requirements to this path")
    args = parser.parse_args()
    if args.config is not None:
        args.config.parent.mkdir(parents=True, exist_ok=True)
        args.config.write_text(without_requires(
            (REPO_ROOT / "lakefile.lean").read_text(encoding="utf-8")), encoding="utf-8")
        return 0
    targets, missing = tier_targets()
    if args.check:
        for name in missing:
            print(f"algorithmic library {name} does not build without the "
                  "other tiers' requirements", file=sys.stderr)
        return 1 if missing else 0
    print(" ".join(targets))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
