#!/usr/bin/env python3
"""Derive `ci.yml`'s Lake target lists from markers in `lakefile.lean`.

Every `lean_lib` and `lean_exe` declaration is preceded by a marker line
that states its CI membership, so adding a library only touches
`lakefile.lean`. The marker sits directly above the declaration and its
attributes; only other comment lines may come between them:

    -- ci: lib
    @[default_target]
    lean_lib HexFoo where

    -- ci: exe bench=HexFoo
    lean_exe hexfoo_bench where

    -- ci: conformance
    lean_exe hexfoo_emit_fixtures where

    -- ci: none
    lean_lib HexFooExperiment where

Tags:

- `lib`: built and cached with the libraries (`HEX_LIB_TARGETS`).
- `exe`: built with the libraries, never cached (`HEX_EXE_TARGETS`).
- `conformance`: built with the conformance `#guard` drivers and
  emit-fixture executables (`HEX_CONFORMANCE_TARGETS`).
- `bench=<Library>`: runs in `Bench verify` on behalf of `<Library>`, a
  `libraries.yml` entry (`HEX_BENCH_VERIFY_PAIRS`, `Library=exe` pairs).
- `none`: in no derived list. The target may still be built as a
  dependency, by the oracle registry (`run_oracles.sh --build-only`), or by
  an explicit step.

Modes:

- `--env`: print `NAME=value` lines for `$GITHUB_ENV`.
- `--list KIND`: print one derived list, space separated.
- `--check`: fail if a declaration has no marker, an unknown or misplaced
  tag, or a `bench=` owner that is not a `libraries.yml` library.
- `--compare WORKFLOW`: fail unless the derived lists equal the hand lists
  of an older `ci.yml` that still spelled them out.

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

DECLARATION = re.compile(r"^(lean_lib|lean_exe)\s+([A-Za-z0-9_.]+)(?:\s+where)?\s*$")
# The declaration keywords anywhere in a line's code (comments and string
# contents removed). A line whose code holds one but that does not match
# `DECLARATION` is rejected rather than skipped.
KEYWORD = re.compile(r"(?<![\w'.])(?:lean_lib|lean_exe)(?![\w'])")
MARKER = re.compile(r"^--\s*ci:(.*)$")
ATTRIBUTES = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)+$")

# Environment variable for each derived list, in `--env` order.
LISTS = {
    "lib": "HEX_LIB_TARGETS",
    "exe": "HEX_EXE_TARGETS",
    "conformance": "HEX_CONFORMANCE_TARGETS",
    "bench": "HEX_BENCH_VERIFY_PAIRS",
}
# Which declaration kinds may carry each tag.
ALLOWED = {
    "lib": {"lean_lib"},
    "exe": {"lean_exe"},
    "conformance": {"lean_lib", "lean_exe"},
    "bench": {"lean_exe"},
}


@dataclass
class Target:
    kind: str
    name: str
    line: int
    tags: list[str] = field(default_factory=list)
    bench: str | None = None
    marked: bool = False


def scan(lines: list[str]) -> tuple[list[bool], list[str]]:
    """Whether each line starts outside comments and strings, and its code.

    A line's code is its text with `--` comments, nested `/- ... -/` block
    comments and the contents of string literals removed.
    """
    starts: list[bool] = []
    codes: list[str] = []
    depth = 0
    string = False
    for line in lines:
        starts.append(depth == 0 and not string)
        code = []
        i = 0
        while i < len(line):
            pair = line[i:i + 2]
            if string:
                if line[i] == "\\":
                    i += 2
                    continue
                if line[i] == '"':
                    string = False
                    code.append('"')
                i += 1
            elif depth > 0:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif pair == "--":
                break
            elif pair == "/-":
                depth += 1
                i += 2
                code.append(" ")
            elif line[i] == '"':
                string = True
                code.append('"')
                i += 1
            else:
                code.append(line[i])
                i += 1
        codes.append("".join(code))
    return starts, codes


def is_preamble(line: str) -> bool:
    """A line comment or a line holding only attributes."""
    return line.lstrip().startswith("--") or ATTRIBUTES.match(line) is not None


def preamble(lines: list[str], code: list[bool], index: int) -> list[str]:
    """The comment and attribute lines directly above line `index`."""
    result = []
    while index > 0 and code[index - 1] and is_preamble(lines[index - 1]):
        index -= 1
        result.append(lines[index])
    return result


def following_declaration(lines: list[str], code: list[bool], index: int) -> list[str]:
    """The line after the comment and attribute run that holds line `index`."""
    index += 1
    while index < len(lines) and code[index] and is_preamble(lines[index]):
        index += 1
    return lines[index:index + 1] if index < len(lines) and code[index] else []


def parse(text: str) -> tuple[list[Target], list[str]]:
    """Declarations in lakefile order, and marker errors."""
    targets: list[Target] = []
    errors: list[str] = []
    lines = text.splitlines()
    code, codes = scan(lines)
    for index, raw in enumerate(lines):
        number = index + 1
        if not code[index]:
            if KEYWORD.search(codes[index]):
                errors.append(f"lakefile.lean:{number}: unparsed declaration: {raw}")
            continue
        if MARKER.match(raw) and not any(
            DECLARATION.match(line) for line in following_declaration(lines, code, index)
        ):
            errors.append(f"lakefile.lean:{number}: `-- ci:` marker is not directly above a declaration")
        match = DECLARATION.match(raw)
        if match is None:
            if KEYWORD.search(codes[index]):
                errors.append(
                    f"lakefile.lean:{number}: unparsed declaration (write `lean_lib Name where` "
                    f"at column 0, attributes on their own lines): {raw}"
                )
            continue
        kind, name = match.groups()
        target = Target(kind, name, number)
        targets.append(target)
        markers = [MARKER.match(line) for line in preamble(lines, code, index)]
        markers = [marker for marker in markers if marker is not None]
        if not markers:
            errors.append(f"lakefile.lean:{number}: {kind} {name} has no `-- ci:` marker")
            continue
        if len(markers) > 1:
            errors.append(f"lakefile.lean:{number}: {name} has more than one `-- ci:` marker")
            continue
        marker = markers[0]
        target.marked = True
        tokens = marker.group(1).split()
        if not tokens:
            errors.append(f"lakefile.lean:{number}: {name}: empty `-- ci:` marker")
        if "none" in tokens and len(tokens) > 1:
            errors.append(f"lakefile.lean:{number}: {name}: `none` cannot combine with other tags")
        for token in tokens:
            if token == "none":
                continue
            tag, separator, value = token.partition("=")
            if tag not in ALLOWED or (tag == "bench") != bool(separator) or (separator and not value):
                errors.append(f"lakefile.lean:{number}: {name}: unknown tag `{token}`")
                continue
            if kind not in ALLOWED[tag]:
                errors.append(f"lakefile.lean:{number}: {name}: `{tag}` does not apply to {kind}")
                continue
            if tag in target.tags:
                errors.append(f"lakefile.lean:{number}: {name}: duplicate tag `{tag}`")
                continue
            target.tags.append(tag)
            if tag == "bench":
                target.bench = value
    return targets, errors


def derive(targets: list[Target]) -> dict[str, list[str]]:
    lists: dict[str, list[str]] = {tag: [] for tag in LISTS}
    for target in targets:
        for tag in target.tags:
            lists[tag].append(f"{target.bench}={target.name}" if tag == "bench" else target.name)
    return lists


def check(targets: list[Target], errors: list[str]) -> list[str]:
    errors = list(errors)
    seen: dict[str, int] = {}
    for target in targets:
        if target.name in seen:
            errors.append(f"lakefile.lean:{target.line}: {target.name} is declared twice")
        seen[target.name] = target.line
    from libgraph import load_libraries

    libraries = set(load_libraries())
    for target in targets:
        if target.bench is not None and target.bench not in libraries:
            errors.append(
                f"lakefile.lean:{target.line}: {target.name}: bench owner "
                f"{target.bench} is not a libraries.yml library"
            )
    return errors


def hand_lists(workflow: str) -> dict[str, list[str]]:
    """The lists an older `ci.yml` spelled out, before they were derived."""
    lib = re.search(r'HEX_LIB_TARGETS=([^"\n]*)', workflow)
    exe = re.search(r'HEX_EXE_TARGETS=([^"\n]*)', workflow)
    conformance = re.search(r"lake build \\\n\s*(HexConformance .*?)\n\s*if \[", workflow, re.S)
    bench = re.search(
        r"check_bench_verify_budget\.sh \\\n(.*?)\n\s*if \[", workflow, re.S
    )
    if not (lib and exe and conformance and bench):
        raise ValueError("workflow does not spell out the hand target lists")
    words = lambda block: block.replace("\\", " ").split()
    return {
        "lib": lib.group(1).split(),
        "exe": exe.group(1).split(),
        # A dependency package's target, kept literal in `ci.yml`.
        "conformance": [t for t in words(conformance.group(1)) if t != "NautyFFI/nautyffi_tests"],
        "bench": words(bench.group(1)),
    }


def compare(derived: dict[str, list[str]], hand: dict[str, list[str]]) -> list[str]:
    problems = []
    for tag, names in hand.items():
        for label, values in (("hand", names), ("derived", derived[tag])):
            duplicates = sorted({value for value in values if values.count(value) > 1})
            if duplicates:
                problems.append(f"{LISTS[tag]}: {label} list repeats {duplicates}")
        missing = sorted(set(names) - set(derived[tag]))
        extra = sorted(set(derived[tag]) - set(names))
        if missing:
            problems.append(f"{LISTS[tag]}: derived list lacks {missing}")
        if extra:
            problems.append(f"{LISTS[tag]}: derived list adds {extra}")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--env", action="store_true")
    mode.add_argument("--list", choices=sorted(LISTS))
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--compare", type=Path, metavar="WORKFLOW")
    parser.add_argument("--lakefile", type=Path, default=REPO_ROOT / "lakefile.lean")
    args = parser.parse_args()

    targets, errors = parse(args.lakefile.read_text(encoding="utf-8"))
    if args.check:
        errors = check(targets, errors)
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        if not errors:
            counts = ", ".join(f"{tag} {len(v)}" for tag, v in derive(targets).items())
            print(f"lake_targets: {len(targets)} declarations marked ({counts})")
        return 1 if errors else 0
    if errors:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        return 1
    lists = derive(targets)
    if args.env:
        for tag, variable in LISTS.items():
            print(f"{variable}={' '.join(lists[tag])}")
    elif args.list:
        print(" ".join(lists[args.list]))
    else:
        problems = compare(lists, hand_lists(args.compare.read_text(encoding="utf-8")))
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        if not problems:
            print("lake_targets: derived lists equal the workflow's hand lists")
        return 1 if problems else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
