#!/usr/bin/env python3
"""Fail when the hex-graph-iso cactus figures no longer cover their source.

The committed cactus sweep data under ``reports/bench-results/`` records
in its filename a content fingerprint of the source it measured
(``hexgraphiso-cactus-<fp12>-<host>.jsonl`` plus the matching
``hexgraphiso-pairs-...``), and commits the listing that fingerprint
hashes as ``hexgraphiso-cactus-<fp12>.manifest``. The published figures
in ``reports/figures/`` are rendered from that data. Whenever the current
relevant source has no matching sweep, and the paths it differs in are
not covered by runtime-neutral exemptions, the figures are stale:
regenerate everything with ``scripts/bench/graphiso_cactus_sweep.sh`` and
commit the new data and figures together with the code change.

The relevant-source set covers the hex-graph-iso implementation and its
umbrella, graph substrate, sweep driver, plot script, nauty comparator,
build configuration and Lean toolchain. Vendor prose is excluded; C
sources and headers are tracked. The set and the shared mechanism are
declared in ``scripts/bench/sweep_freshness.py``.

The family has no blob-transition exemption channel, so any difference has to be
re-measured, with checked exceptions: a ``.lean`` path whose two blobs are equal once
comments are removed, reviewed exact transitions of the native-object build
declarations (see ``BUILD_EXEMPTIONS``), and additions of plain literal Lake targets in existing
Hex library namespaces outside the measured import closure. Target additions
cannot change existing declarations, build options, defaults, or module
ownership within that closure. The check also compares the Lake declarations
that build the cactus executable, allowing edits confined to unrelated build
helpers, plus a literal HexBasic precompile flag when HexGraphIso already
forces that dependency to load natively through Lake shared-library dependencies.
All other graph build declarations must still match.
The reviewed exact Tau Ceti Thom and NautyFFI revision advances are independent
when the measured import closure excludes the package; other revision changes
remain stale.
Prose under the library tree is edited often enough, and cannot move
a curve, that making every docstring cost a sweep would either stop the prose
being written or make regeneration routine enough to stop meaning anything.
"""

from __future__ import annotations

import difflib
import hashlib
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.bench import sweep_freshness as freshness  # noqa: E402

FAMILY = freshness.GRAPHISO
RESULTS = freshness.RESULTS

SWEEP_RE = re.compile(r"^hexgraphiso-cactus-([0-9a-f]{12})-[^.]+\.jsonl$")
LAKEFILE = "lakefile.lean"

GRAPHISO_LIBRARIES = {"Hex", "HexBasic", "HexGraph", "HexGraphIso"}
GRAPHISO_EXECUTABLE = "hexgraphiso_cactus"
GRAPHISO_EXTERN_LIBRARY = "hexnautyffi"
GRAPHISO_BUILD_DEFS = {"nautyVendorOTarget", "nautyCanonOTarget"}

# Reviewed exact transitions of the nauty native-object declarations, one JSON
# file each: the declaration, the SHA-256 of its normalised block (as
# `graphiso_blocks` returns it) before and after, and the reason it cannot change
# the measured executable. They exist for trace-only edits, which add inputs to a
# Lake trace but leave every compiler command line, and so every object, unchanged.
# A key covers only those exact two texts, so any further edit to the declaration,
# such as a flag change, is stale again. This is not a workaround for the Lake
# artifact-cache issues leanprover/lean4#17410 and #17411: fixing those removes no
# entry. An entry can be deleted once a re-measured cactus sweep records the
# declaration's current text.
BUILD_EXEMPTIONS = freshness.ROOT / "scripts" / "bench" / "graphiso_build_exemptions"
EXEMPTIBLE_DECLARATIONS = {
    "def nautyCanonOTarget", "def nautyVendorOTarget", "extern_lib hexnautyffi"}
TOOLCHAIN_NAMESPACES = {"Init", "Lean", "Std", "Lake"}

# Reviewed exact pin advances of packages outside the measured build. The
# first Tau Ceti advance adds only the two Thom proof modules; the second
# moves to main-2026-12-14 (Lazard lifting over squarefree bases), and the third
# to 72c256cf (removing a lemma that duplicates Mathlib's). All retain the
# compiler, and Tau Ceti declares no extern_lib. The first NautyFFI advance adds
# the automorphism binding to a package no hex-dev module imports; it is built
# only as its own test executable. The second (5acf80ba) changes only that
# package's own toolchain file, README and doc-build project.
INDEPENDENT_PIN_ADVANCES = (
    ("TauCeti", "https://github.com/TauCetiProject/TauCeti.git",
     "ff72a2e86930d5268476ee33d55ab054ed1c3ea5",
     "0dbbe255a4f418084b30a3ffe6763d824a6b4250"),
    ("TauCeti", "https://github.com/TauCetiProject/TauCeti.git",
     "c7c4564a2d2b8569c6b0b754ab2de02515355909",
     "22551463964c5558f34eb05c0bf847b3daa36760"),
    ("TauCeti", "https://github.com/TauCetiProject/TauCeti.git",
     "c7c4564a2d2b8569c6b0b754ab2de02515355909",
     "72c256cf62d0869c61eec2b325b9c445354a8cd0"),
    ("NautyFFI", "https://github.com/leanprover/nauty-ffi.git",
     "ec8597014d0ae82490a616b855d59a35e6bfa21f",
     "c3aa3d03b4f35bc220b6e5fc262b9138a807bc06"),
    ("NautyFFI", "https://github.com/leanprover/nauty-ffi.git",
     "c3aa3d03b4f35bc220b6e5fc262b9138a807bc06",
     "5acf80ba8ba4b5b4d85f08fe40c097bfbe47a92f"),
)


def graphiso_blocks(text: str) -> dict[str, str]:
    """The lakefile declarations that can affect the cactus executable."""
    relevant = {}
    for name, body in freshness.lakefile_blocks(text).items():
        kind, _, declaration = name.partition(" ")
        target_attribute = freshness.lake_target_attribute(body)
        if target_attribute or kind in ("package", "require", "command", "abbrev", "opaque"):
            relevant[name] = body
        elif kind == "lean_lib" and declaration in GRAPHISO_LIBRARIES:
            relevant[name] = body
        elif kind == "lean_exe" and declaration == GRAPHISO_EXECUTABLE:
            relevant[name] = body
        elif kind == "extern_lib" and declaration == GRAPHISO_EXTERN_LIBRARY:
            relevant[name] = body
        elif kind == "def" and declaration in GRAPHISO_BUILD_DEFS:
            relevant[name] = body
    # Lake's LeanLib.recBuildShared loads the shared libraries of *all*
    # transitive imports, regardless of their precompileModules setting.
    # The measured tactic module imports HexGraphIso, so precompiling that
    # library already loads native HexBasic. The cactus executable independently
    # links native facets, which do not depend on precompileModules. This rule
    # must be revisited if a future figure measures elaboration below HexGraphIso.
    # Explicit HexBasic precompilation thus adds artifacts, not a new measured
    # execution/loading path. Admit only the literal flag; retain every other
    # field, and retain changes to HexGraphIso's own precompilation setting.
    graph = freshness.strip_lean_comments(relevant.get("lean_lib HexGraphIso", "")).strip()
    if graph == "lean_lib HexGraphIso where\n  precompileModules := true":
        key = "lean_lib HexBasic"
        if key in relevant:
            basic = freshness.strip_lean_comments(relevant[key]).strip()
            bare = "lean_lib HexBasic where"
            if basic in (bare, bare + "\n  precompileModules := true"):
                relevant[key] = bare
    return {name: freshness.normalise_block(name, body) for name, body in relevant.items()}


def block_digest(body: str) -> str:
    """The key a build exemption records for one normalised declaration block."""
    return hashlib.sha256(body.encode()).hexdigest()


def load_build_exemptions(directory: Path = BUILD_EXEMPTIONS) -> set[tuple[str, str, str]]:
    """Exact (declaration, before, after) transitions, failing closed on a bad entry."""
    exemptions: set[tuple[str, str, str]] = set()
    if not directory.is_dir():
        return exemptions
    for path in sorted(directory.glob("*.json")):
        entry = json.loads(path.read_text())
        if not isinstance(entry, dict) or set(entry) != {
                "declaration", "before_sha256", "after_sha256", "reason"}:
            raise SystemExit(f"{path}: needs exactly declaration, before_sha256, "
                             "after_sha256 and reason")
        declaration = entry["declaration"]
        if declaration not in EXEMPTIBLE_DECLARATIONS:
            raise SystemExit(f"{path}: {declaration!r} is not an exemptible "
                             "native-object declaration")
        digests = (entry["before_sha256"], entry["after_sha256"])
        if not all(isinstance(d, str) and re.fullmatch(r"[0-9a-f]{64}", d) for d in digests):
            raise SystemExit(f"{path}: digests must be 64 lowercase hex digits")
        if digests[0] == digests[1] or not str(entry["reason"]).strip():
            raise SystemExit(f"{path}: needs a real transition and a reason")
        exemptions.add((declaration, *digests))
    return exemptions


def lakefile_texts_differ(before: str, after: str,
                          exemptions: set[tuple[str, str, str]] | None = None) -> bool:
    """Whether a lakefile edit changes the cactus executable's build."""
    old_blocks = graphiso_blocks(before)
    new_blocks = graphiso_blocks(after)
    if exemptions is None:
        exemptions = load_build_exemptions()
    for name, body in old_blocks.items():
        new_body = new_blocks.get(name)
        if (new_body is not None and new_body != body and
                (name, block_digest(body), block_digest(new_body)) in exemptions):
            new_blocks[name] = body
    # Each reviewed pin transition is permitted only when the measured import
    # closure does not reach the package; unknown revisions or requirement
    # changes remain stale.
    prefixes = None
    for package, url, old_rev, new_rev in INDEPENDENT_PIN_ADVANCES:
        key = f"require {package}"
        pattern = (rf'require {package} from git\s*"{re.escape(url)}"\s*@\s*'
                   r'"{}"')
        old_req = freshness.strip_lean_comments(old_blocks.get(key, "")).strip()
        new_req = freshness.strip_lean_comments(new_blocks.get(key, "")).strip()
        if not (re.fullmatch(pattern.format(old_rev), old_req)
                and re.fullmatch(pattern.format(new_rev), new_req)):
            continue
        if prefixes is None:
            prefixes = graph_import_prefixes()
            if prefixes is None:
                break
        if package not in prefixes:
            new_blocks[key] = old_blocks[key]
    if set(old_blocks) != set(new_blocks):
        return True
    return any(new_blocks[name] != body for name, body in old_blocks.items())


def build_only_lakefile_edit(difference: freshness.Difference) -> bool:
    """A lakefile transition outside the cactus executable's build graph."""
    if difference.path != LAKEFILE:
        return False
    if difference.baseline is None or difference.current is None:
        return False
    return not lakefile_texts_differ(
        freshness.blob_text(difference.baseline),
        freshness.blob_text(difference.current))


NAME = r"[A-Za-z_][A-Za-z0-9_]*"
MODULE = NAME + r"(?:\." + NAME + r")*"
TARGET = re.compile(
    rf"lean_(exe|lib) ({NAME}) where\n"
    r'  srcDir := "(bench|conformance)"\n'
    rf"  (root|roots|globs) := (`{MODULE}|#\[\s*`{MODULE}(?:\s*,\s*`{MODULE})*\s*,?\s*\])\n")
def index_lean_sources() -> tuple[dict[Path, list[str]], set[str]]:
    return freshness.index_lean_sources()


def graph_import_prefixes() -> set[str] | None:
    return freshness.lean_import_prefixes(
        ["HexGraphIso", "HexGraphIso.Cactus"], index_lean_sources)


def independent_target_additions(before: str, after: str, prefixes: set[str],
                                 imported: set[str]) -> bool:
    """Recognize only insertions of literal, non-default independent targets.

    Insertions must follow an existing executable's final `root` field and
    precede another target or EOF. This prevents moving an attribute/scoped
    option onto a new target or stealing fields from an existing declaration.
    The rest of the file must remain byte-for-byte equal after comment removal.
    """
    before = freshness.strip_lean_comments(before)
    after = freshness.strip_lean_comments(after)
    old, new = before.splitlines(keepends=True), after.splitlines(keepends=True)
    names = set()
    for kind, start, end, left, right in difflib.SequenceMatcher(
            None, old, new, autojunk=False).get_opcodes():
        if kind == "equal":
            continue
        if kind != "insert":
            return False
        previous = next((line.rstrip("\n") for line in reversed(old[:start]) if line.strip()), "")
        following = next((line.rstrip("\n") for line in old[end:] if line.strip()), "")
        if not re.fullmatch(rf"  root := `{MODULE}", previous):
            return False
        if following and not re.fullmatch(rf"lean_(?:lib|exe) {NAME} where", following):
            return False
        addition = "".join(new[left:right])
        cursor, count = 0, 0
        while cursor < len(addition):
            blank = re.match(r"[ \t]*\n", addition[cursor:])
            if blank:
                cursor += blank.end()
                continue
            match = TARGET.match(addition, cursor)
            if match is None:
                return False
            target_kind, name, _directory, field, value = match.groups()
            if (name in names or re.search(rf"\b{re.escape(name)}\b", before)
                    or (target_kind == "exe") != (field == "root")
                    or (field == "root") != value.startswith("`")):
                return False
            modules = re.findall(rf"`({MODULE})", value)
            # With explicit globs, Lake still defaults roots to #[name].
            if field == "globs" and name in imported:
                return False
            if any(module.split(".")[0] not in prefixes for module in modules):
                return False
            names.add(name)
            count += 1
            cursor = match.end()
        if not count:
            return False
    return bool(names)


def independent_lake_targets(difference: freshness.Difference) -> bool:
    """A checked allowance for new targets outside graph import namespaces."""
    if (difference.path != "lakefile.lean" or difference.baseline is None
            or difference.current is None or difference.baseline_mode != difference.current_mode):
        return False
    imported = graph_import_prefixes()
    if imported is None:
        return False
    # Existing tracked umbrella modules cannot be supplied by Lean's external
    # packages. Read the index rather than the worktree so the allowance is
    # adjudicated from the same state as the source fingerprint.
    independent = set()
    for line in freshness.git("ls-files", "-s", "--", "Hex*.lean").splitlines():
        metadata, _, path_text = line.partition("\t")
        _mode, _blob, stage = metadata.split()
        path = Path(path_text)
        if stage == "0" and path.parent == Path(".") and path.stem not in imported:
            independent.add(path.stem)
    return independent_target_additions(freshness.blob_text(difference.baseline),
                                        freshness.blob_text(difference.current), independent,
                                        imported)


def observations() -> tuple[list[freshness.Observation], list[str]]:
    """The committed sweeps, newest first, and any that are incomplete.

    A sweep counts only when its pairs leg is committed too: the figures
    need both, so a half-committed regeneration is not a measurement.
    """
    found: list[freshness.Observation] = []
    errors: list[str] = []
    for path in sorted(RESULTS.glob("hexgraphiso-cactus-*.jsonl")):
        match = SWEEP_RE.match(path.name)
        if not match:
            continue
        pairs = path.with_name(path.name.replace("-cactus-", "-pairs-"))
        if not pairs.exists():
            errors.append(f"{pairs.name}: pairs data missing for {path.name}")
            continue
        meta = path.with_name(path.name[:-len(".jsonl")] + ".meta.json")
        recorded = ""
        if meta.exists():
            recorded = json.loads(meta.read_text()).get("date") or ""
        found.append(freshness.Observation(
            fingerprint=match.group(1), label=path.name, timestamp=recorded))
    return found, errors


def runtime_neutral(difference: freshness.Difference) -> bool:
    """The checked allowances shared by freshness and sweep selection."""
    return (freshness.lean_comment_only(difference)
            or independent_lake_targets(difference)
            or build_only_lakefile_edit(difference))


def main() -> int:
    found, errors = observations()
    verdict = freshness.assess(FAMILY, found,
                               allow=runtime_neutral)
    errors.extend(verdict.errors)
    errors.extend(freshness.missing_figures(FAMILY))

    if errors:
        print("hex-graph-iso cactus freshness check failed:")
        for error in errors:
            print(f"  - {error}")
        print(f"regenerate with {FAMILY.regenerate} and commit the data, "
              "manifest and figures with the code change")
        return 1
    print(f"hex-graph-iso cactus figures cover the current source "
          f"({verdict.summary()})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
