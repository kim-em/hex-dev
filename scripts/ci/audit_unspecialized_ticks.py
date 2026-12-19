#!/usr/bin/env python3
"""Audit the emitted C of the tactic entry points for unspecialized ticked loops.

A ticked twin (a definition taking `(tick : m ...)` for a monad variable `m`) is
stack-safe only when the compiler specializes it at a concrete monad: unspecialized
monadic recursion grows the native stack with every iteration, so a long ticked loop
called through a `Monad` dictionary can abort the process with a stack overflow.

This script walks the import closure of the tactic entry modules (by default the
`nra`, `rcf` and `cad` tactics), reads each module's emitted C under
`.lake/build/ir/`, builds the call graph from the functions of the entry modules, and
reports every reachable call to the generic (dictionary-passing) version of a ticked
twin from a function that is not itself a generic ticked twin. A specialization
`f___at___00g_spec__N` is attributed to `g`, the definition it was compiled in. It fails if it
finds any such call, or if a module in the closure has no emitted C. A module whose
object was restored from Lake's artifact cache has no C in `.lake/build/ir`; its C is
then read from the artifact cache through the hash recorded in its object trace.

Usage: scripts/ci/audit_unspecialized_ticks.py [--root DIR] [ENTRY_MODULE ...]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path

DEFAULT_ENTRIES = [
    "HexCoveringsTheory.Tactic",  # nra
    "HexRCF.Tactic",  # rcf
    "HexRealTactic.Tactic",  # rcf (real-closed-field front end)
    "HexCADTheory.Tactic",  # cad
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([\w.]+)")
SECTION_RE = re.compile(r"^\s*(?:public\s+|noncomputable\s+)*section\b\s*([\w.]*)")
END_RE = re.compile(r"^\s*end\b\s*([\w.]*)\s*$")
DEF_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:def|abbrev)\s+([^\s(:\[{]+)")
TICK_RE = re.compile(r"\(\s*tick\s*:\s*[a-zA-Z_]\w*\s")
C_FUN_RE = re.compile(r"^(?:LEAN_EXPORT\s+|static\s+)*[\w*\s]+?\b((?:l|lp)_\w+)\(.*\)\s*\{\s*$")
C_SYM_RE = re.compile(r"\b(?:l|lp)_\w+")
SUFFIX_RE = re.compile(r"(?:___(?:redArg|boxed|lam__\d+|closed__\d+|elam__\d+))+$")
SPEC_RE = re.compile(r"(?:_spec__\d+)+$")


def module_path(root: Path, module: str) -> Path:
    return root / (module.replace(".", "/") + ".lean")


def import_closure(root: Path, entries: list[str]) -> list[str]:
    seen: set[str] = set()
    order: list[str] = []
    stack = list(entries)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        path = module_path(root, mod)
        if not path.exists():
            continue  # outside the repository (Lean core, Batteries, ...)
        seen.add(mod)
        order.append(mod)
        for line in path.read_text(encoding="utf-8").splitlines():
            m = IMPORT_RE.match(line)
            if m:
                stack.append(m.group(1))
    return sorted(order)


def mangle_component(s: str) -> str:
    out = []
    for ch in s:
        if ch.isascii() and ch.isalnum():
            out.append(ch)
        elif ch == "_":
            out.append("__")
        elif ord(ch) < 0x100:
            out.append(f"_x{ord(ch):02x}")
        elif ord(ch) < 0x10000:
            out.append(f"_u{ord(ch):04x}")
        else:
            out.append(f"_U{ord(ch):08x}")
    return "".join(out)


def mangle(name: str) -> str:
    parts = []
    for comp in name.split("."):
        if comp.isdigit():
            parts.append(f"{comp}_")
        else:
            parts.append(mangle_component(comp))
    return "_".join(parts)


def ticked_definitions(root: Path, module: str) -> set[str]:
    """Full names of the definitions in `module` whose signature takes `(tick : m ...)`."""
    names: set[str] = set()
    scopes: list[tuple[str, str]] = []  # (kind, name)
    lines = module_path(root, module).read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines):
        if m := NAMESPACE_RE.match(line):
            scopes.append(("namespace", m.group(1)))
            continue
        if m := SECTION_RE.match(line):
            scopes.append(("section", m.group(1)))
            continue
        if (m := END_RE.match(line)) and scopes:
            scopes.pop()
            continue
        m = DEF_RE.match(line)
        if not m:
            continue
        signature = " ".join(lines[i:i + 6]).split(":=")[0]
        if not TICK_RE.search(signature):
            continue
        ns = ".".join(n for kind, n in scopes if kind == "namespace" and n)
        full = f"{ns}.{m.group(2)}" if ns else m.group(2)
        if m.group(1) == "private":
            full = f"_private.{module}.0.{full}"
        names.add(full)
    return names


def symbol_root(sym: str, prefix: str) -> str:
    """The mangled name of the definition a C symbol belongs to. A specialization
    `f___at___00g_spec__0` is compiled inside `g`, and is dictionary-passing exactly when
    `g` is, so a symbol is attributed to the innermost definition of its chain."""
    if sym.startswith(prefix):
        sym = sym[len(prefix):]
    elif sym.startswith("l_"):
        sym = sym[2:]
    sym = SUFFIX_RE.sub("", sym)
    if "___at___00" in sym:
        sym = sym.rsplit("___at___00", 1)[1]
        sym = SUFFIX_RE.sub("", SPEC_RE.sub("", SUFFIX_RE.sub("", sym)))
    return sym


def package_prefix(root: Path) -> str:
    for line in (root / "lakefile.lean").read_text(encoding="utf-8").splitlines():
        if m := re.match(r"^package\s+«?([^\s»]+)»?", line):
            return "lp_" + mangle_component(m.group(1)) + "_"
    return "lp_"


def c_path(root: Path, module: str) -> Path | None:
    """The module's emitted C: in `.lake/build/ir`, or, for a module whose object was
    restored from Lake's artifact cache, the cached C recorded in its object trace."""
    base = root / ".lake/build/ir" / module.replace(".", "/")
    local = base.with_name(base.name + ".c")
    if local.exists():
        return local
    cache = Path(os.environ.get("LAKE_CACHE_DIR", Path.home() / ".cache/lake")) / "artifacts"
    for kind in ("export", "noexport"):
        trace = base.with_name(f"{base.name}.c.o.{kind}.trace")
        if not trace.exists():
            continue
        try:
            inputs = json.loads(trace.read_text(encoding="utf-8")).get("inputs", [])
        except json.JSONDecodeError:
            continue
        for entry in inputs:
            if isinstance(entry, list) and entry and entry[0] == f"{module}:c":
                for item in entry[1]:
                    if isinstance(item, list) and str(item[0]).endswith(".c"):
                        cached = cache / f"{item[1]}.c"
                        if cached.exists():
                            return cached
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--root", default=".", help="repository root (default: .)")
    parser.add_argument("entries", nargs="*", default=DEFAULT_ENTRIES)
    args = parser.parse_args()
    root = Path(args.root).resolve()

    modules = import_closure(root, args.entries)
    if not modules:
        print("audit: no entry module found under", root, file=sys.stderr)
        return 2

    generic: dict[str, str] = {}
    for mod in modules:
        for name in ticked_definitions(root, mod):
            generic[mangle(name)] = name

    prefix = package_prefix(root)
    paths = {mod: c_path(root, mod) for mod in modules}
    missing = [mod for mod in modules if paths[mod] is None]
    # The call graph of the emitted C: each function and the symbols its body names
    # (direct calls and closures alike).
    defined: dict[str, tuple[str, set[str]]] = {}
    for mod in modules:
        path = paths[mod]
        if path is None:
            continue
        refs: set[str] | None = None
        with path.open(encoding="utf-8", errors="replace") as fh:
            for line in fh:
                if m := C_FUN_RE.match(line):
                    refs = set()
                    defined[m.group(1)] = (mod, refs)
                    continue
                if refs is not None and ("l_" in line or "lp_" in line):
                    refs.update(C_SYM_RE.findall(line))

    # Every function reachable from a function of an entry module, and each call from
    # code that is not itself a generic ticked twin to the generic version of one.
    entry_set = set(args.entries)
    todo = [sym for sym, (mod, _) in defined.items() if mod in entry_set]
    reachable = set(todo)
    violations: list[tuple[str, str, str]] = []
    while todo:
        sym = todo.pop()
        mod, refs = defined[sym]
        caller = symbol_root(sym, prefix)
        for ref in refs:
            callee = symbol_root(ref, prefix)
            if callee in generic and caller not in generic:
                violations.append((mod, caller, generic[callee]))
            if ref in defined and ref not in reachable:
                reachable.add(ref)
                todo.append(ref)

    print(f"audit: {len(modules)} modules in the closure of {', '.join(args.entries)}; "
          f"{len(generic)} ticked twins; {len(reachable)} of {len(defined)} C functions "
          f"reachable from the entries")
    for mod in missing:
        print(f"MISSING-C {mod} (no emitted C here or in the artifact cache; build it)")
    for mod, caller, callee in sorted(set(violations)):
        print(f"UNSPECIALIZED {mod}: {caller} calls generic {callee}")
    if missing or violations:
        print(f"audit: FAIL ({len(set(violations))} unspecialized calls, "
              f"{len(missing)} modules without C)")
        return 1
    print("audit: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
