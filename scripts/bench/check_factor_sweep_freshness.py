#!/usr/bin/env python3
"""Fail when factorization measurements no longer cover their source code.

The newest committed observation for every published curve must use the
current corpus, come from a clean tree, and contain one result for every
corpus instance. Whether it still describes today's source is decided by
content, not by the commit it was taken at: each observation records a
fingerprint of the listing of its system's relevant source, and commits
that listing as a manifest. A measurement therefore survives the squash
merge and any rebase that rewrites the commit but not the content.

The relevant set here is honestly broad -- the Hex factor service call
graph spans HexBasic through HexPolyZ -- and re-measuring needs a
manual shared-host session, so reviewed runtime-neutral edits are absorbed
instead of re-measured: when the fingerprint has moved, every path whose blob
differs from the manifest must carry an exact blob-transition exemption under
``scripts/bench/proof_only_runtime_exemptions/`` or pass a checked rule. For
Lake configuration, a reviewed exact transition may be followed by a checked
transition that leaves the measured build declarations unchanged. The relevant sets, the
fingerprinting and the exemption machinery are shared with the other
figure families in ``scripts/bench/sweep_freshness.py``.
"""

from __future__ import annotations

from functools import cache
from collections import Counter
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.bench import sweep_freshness as freshness  # noqa: E402

ROOT = freshness.ROOT
CORPUS = ROOT / "bench" / "corpus" / "hexbz-factor-corpus.jsonl"
RESULTS = freshness.RESULTS
SYSTEMS = freshness.FACTOR_SYSTEMS

LAKEFILE = "lakefile.lean"


FACTOR_SERVICE_EXE = "hexbz_factor_service"
FACTOR_BUILD_DEFS = {"hexArithOTarget", "zmod64MulOTarget"}


@cache
def factor_import_modules() -> set[str] | None:
    """Read the immutable index once per checker invocation."""
    return freshness.lean_import_modules(["HexBench.FactorService"])


def _claims_factor_module(declaration: str, body: str) -> bool:
    """Whether a `lean_lib` owns modules of a factorization library.

    Native carrier libraries (HexArithNative, HexModArithNative) take modules
    of HexArith and HexModArith by their globs, together with those libraries'
    C objects, so they are part of the factorization build too.
    """
    source = freshness.strip_lean_comments(body)
    fields = re.findall(r"\b(?:roots|globs)\s*:=\s*(.*?)(?=\n[ \t]+[A-Za-z_][\w']*\s*:=|$)",
                        source, re.DOTALL)
    names = [declaration]
    module = r"`[A-Za-z_][A-Za-z0-9_.']*"
    item = rf"(?:(?:Glob)?\.(?:one|submodules|andSubmodules)\s+)?{module}"
    # `#[...].map Glob.one` and `#[...] |>.map Glob.one` only convert each
    # listed name to its one-module glob.
    vector = rf"#\[\s*(?:{item}(?:\s*,\s*{item})*\s*,?\s*)?\](?:\s*(?:\|>\s*)?\.map\s+Glob\.one)?"
    for expression in fields:
        # Filtering a literal module list can remove modules but cannot create
        # new names. Other computed roots/globs remain conservatively relevant.
        expression = re.sub(r"^Array\.filter\s+\(.*?\)\s*<\|\s*", "", expression.strip(), flags=re.DOTALL)
        if not re.fullmatch(rf"{vector}(?:\s*\+\+\s*{vector})*", expression):
            return True
        names.extend(re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)", expression))
    modules = factor_import_modules()
    # An incomplete import walk cannot establish that a claimant is unrelated.
    return modules is None or any(module == name or module.startswith(name + ".")
                                  for name in names for module in modules)


def _executable_lib_settings(body: str) -> str:
    """A `lean_lib` block reduced to what can reach a compiled executable.

    `precompileModules` only decides whether Lake builds shared libraries for
    elaboration-time evaluation; comments and a bare versus `where` header
    change nothing at all. Dropping them lets such edits pass without an
    exemption tied to one lakefile blob.
    """
    if not freshness.layout_safe(body):
        # A `--` line may be string data here; compare the block exactly.
        return body
    lines = []
    for line in body.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("--") or (re.fullmatch(r"precompileModules\s*:=\s*(?:true|false)", freshness.strip_lean_comments(stripped).strip()) is not None):
            continue
        # Indentation stays: it decides which `do` branch a line is in.
        lines.append(re.sub(r"^(lean_lib\s+\S+)\s+where$", r"\1", line.rstrip()))
    return "\n".join(lines)


def factorization_blocks(text: str) -> dict[str, str]:
    """The lakefile declarations that can affect the factorization binary.

    That is the package options, the dependencies, the factorization service
    executable, its imported libraries, and every package-wide native archive.
    Follow their local build helpers and custom targets, including the
    library-scoped objects in moreLinkObjs. Unrelated targets remain outside
    this set.
    """
    libs = set(freshness.FACTOR_LIBRARIES)
    relevant = {}
    blocks = freshness.lakefile_blocks(text)
    if any(re.search(r"(?:^|\.)(?:Glob\.one|Glob)$", name.partition(" ")[2])
           for name in blocks) or re.search(r"(?m)^\s*namespace\s+(?:\S+\.)?Glob\b", text):
        # The literal-glob reading below assumes Lake's own `Glob.one`.
        blocks["command uncertain"] = text
    for name, body in blocks.items():
        kind, _, decl = name.partition(" ")
        target_attribute = freshness.lake_target_attribute(body)
        if target_attribute or kind in ("package", "require"):
            relevant[name] = body
        elif kind == "lean_exe" and decl == FACTOR_SERVICE_EXE:
            relevant[name] = body
        elif kind == "lean_lib" and (decl in libs or _claims_factor_module(decl, body)):
            relevant[name] = _executable_lib_settings(body)
        elif kind in ("extern_lib", "command") or (kind == "def" and decl in FACTOR_BUILD_DEFS):
            relevant[name] = body
    helpers = {name: body for name, body in blocks.items()
               if name.partition(" ")[0] in {"def", "abbrev", "opaque", "target", "input_file",
                   "module_facet", "library_facet", "package_facet"}}
    claimant_order = [name for name, body in blocks.items() if name in relevant and
                      (name.startswith("lean_lib ") or freshness.lake_target_attribute(body, "lean_lib"))]
    relevant["library order"] = "\n".join(claimant_order)
    pending = list(relevant.values())
    while pending:
        body = pending.pop()
        for name, helper in helpers.items():
            if name in relevant:
                continue
            declaration = name.partition(" ")[2].rsplit(".", 1)[-1]
            if re.search(r"(?<![\w'])" + re.escape(declaration) + r"(?![\w'])", body):
                relevant[name] = helper
                pending.append(helper)
    return {name: freshness.normalise_block(name, body) for name, body in relevant.items()}


def lakefile_texts_differ(before: str, after: str) -> bool:
    """Did this lakefile edit change how the factorization binary is built?

    Nearly every change here registers a *new* library or executable, which
    cannot alter that binary: Lake builds each target from its own declaration.
    Comparing whole-file blobs therefore flagged every such pull request, and
    each one needed its own proof-only exemption keyed to a blob that the next
    merge invalidated.

    So compare only the declarations the factorization binary is built from.
    A newly added ``require`` is not one of them: Lake builds a package only
    when something imports it, and any change it causes to the resolution of
    an existing package appears in ``lake-manifest.json``, which is itself a
    relevant path. Dependency-wide native archives must also be audited before
    admitting a dependency pin transition.
    """
    old_blocks = factorization_blocks(before)
    new_blocks = {
        name: body
        for name, body in factorization_blocks(after).items()
        if name in old_blocks or not name.startswith("require ")
    }
    if set(old_blocks) != set(new_blocks):
        return True
    return any(new_blocks[name] != body for name, body in old_blocks.items())


def build_only_lakefile_edit(difference: freshness.Difference,
                            family: freshness.Family | None = None) -> bool:
    """An unchanged factor build, possibly following an exact reviewed edit.

    A reviewed baseline-to-endpoint exemption may be followed by unrelated
    target additions. Compare that endpoint with today's build declarations;
    never extend the exemption to a different measured build configuration.
    """
    if difference.path != LAKEFILE:
        return False
    if difference.baseline is None or difference.current is None:
        return False
    if difference.baseline_mode != difference.current_mode:
        return False
    before = freshness.git("cat-file", "blob", difference.baseline)
    after = freshness.git("cat-file", "blob", difference.current)
    if not lakefile_texts_differ(before, after):
        return True
    family = freshness.factor_family("hex-factor") if family is None else family
    if not family.permits_exemption(LAKEFILE):
        return False
    exemptions = freshness.load_exemptions(family.exemptions)
    for path, baseline, endpoint in sorted(exemptions, key=repr):
        if path != LAKEFILE or baseline != difference.baseline or endpoint is None:
            continue
        if not isinstance(endpoint, str) or not re.fullmatch(r"[0-9a-f]{40}", endpoint):
            continue
        try:
            approved = freshness.git("cat-file", "blob", endpoint)
        except SystemExit:
            # Missing historical objects cannot establish the checked leg.
            continue
        if factorization_blocks(approved) == factorization_blocks(after):
            return True
    return False


def load_current_reports(corpus_sha: str):
    newest = {}
    for path in sorted(RESULTS.glob("hexbz-factor-sweep-*.json")):
        report = json.loads(path.read_text())
        if report.get("config", {}).get("corpus_sha256") != corpus_sha:
            continue
        timestamp = report.get("env", {}).get("timestamp_unix_ms") or 0
        for system in report.get("config", {}).get("systems", []):
            if system in SYSTEMS and (
                    system not in newest or timestamp > newest[system][0]):
                newest[system] = (timestamp, path, report)
    return newest


def observation(system: str, timestamp, path: Path, report) -> (
        freshness.Observation | None):
    """The fingerprint this report recorded for one system, if it has one."""
    digest = report.get("env", {}).get("source_fingerprints", {}).get(system)
    if not digest:
        return None
    return freshness.Observation(
        fingerprint=digest, label=path.name, timestamp=timestamp)


def record(report_path: Path, ref: str | None) -> int:
    """Stamp a freshly measured sweep with the source it measured.

    The sweep driver deliberately does not do this itself: it is a shared
    relevant path for all six systems, so editing it would mark every
    comparator record stale. Run this straight after a sweep instead.

    The listing is read from the commit the sweep recorded, which is the
    source it actually measured, and falls back to the index when the
    report has no resolvable commit.
    """
    report = json.loads(report_path.read_text())
    systems = [system for system in report.get("config", {}).get("systems", [])
               if system in SYSTEMS]
    if not systems:
        print(f"{report_path.name}: no measured system to fingerprint",
              file=sys.stderr)
        return 1
    if ref is None:
        commit = report.get("env", {}).get("git_commit")
        if commit and subprocess.run(
                ["git", "cat-file", "-e", f"{commit}^{{commit}}"],
                cwd=ROOT, capture_output=True).returncode == 0:
            ref = commit
    fingerprints = {}
    for system in systems:
        family = freshness.factor_family(system)
        listing = (freshness.tree_listing(family, ref) if ref
                   else freshness.index_listing(family))
        fingerprints[system] = freshness.record(family, listing)
    env = report.setdefault("env", {})
    env["source_fingerprints"] = dict(sorted(
        ((env.get("source_fingerprints") or {}) | fingerprints).items()))
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    source = f"commit {ref[:12]}" if ref else "the index"
    print(f"{report_path.name}: recorded {len(fingerprints)} fingerprint(s) "
          f"from {source}")
    for system, digest in sorted(fingerprints.items()):
        print(f"  {system} {digest} "
              f"({freshness.factor_family(system).name}-{digest}.manifest)")
    return 0


def main() -> int:
    corpus_sha = hashlib.sha256(CORPUS.read_bytes()).hexdigest()
    corpus_names = {
        json.loads(line)["name"] for line in CORPUS.read_text().splitlines()
        if line.strip()
    }
    newest = load_current_reports(corpus_sha)
    errors = []
    current_rows = {}

    for system in SYSTEMS:
        if system not in newest:
            errors.append(f"{system}: no measurement for the current corpus")
            continue
        timestamp, path, report = newest[system]
        env = report.get("env", {})
        if env.get("git_dirty") is not False:
            errors.append(f"{system}: {path.name} was measured from a dirty tree")
        rows = [row for row in report.get("results", []) if row.get("system") == system]
        current_rows[system] = rows
        names = {row.get("name") for row in rows}
        if names != corpus_names:
            missing = sorted(corpus_names - names)
            extra = sorted(names - corpus_names)
            details = []
            if missing:
                details.append(f"missing {len(missing)}: " + ", ".join(missing))
            if extra:
                details.append(f"extra {len(extra)}: " + ", ".join(str(n) for n in extra))
            errors.append(f"{system}: {path.name} corpus mismatch; " + "; ".join(details))
        duplicates = sorted(str(name) for name, count in Counter(
            row.get("name") for row in rows).items() if count != 1)
        if duplicates:
            errors.append(
                f"{system}: {path.name} has duplicate rows: " + ", ".join(duplicates))
        if not report.get("cross_check", {}).get("ok"):
            errors.append(f"{system}: {path.name} failed its differential cross-check")

        family = freshness.factor_family(system)
        recorded = observation(system, timestamp, path, report)
        if recorded is None:
            errors.append(
                f"{system}: {path.name} records no source fingerprint; "
                f"re-measure, or record one from the measuring commit with "
                f"scripts/bench/sweep_freshness.py --record {family.name} "
                f"--ref <commit>")
            continue
        verdict = freshness.assess(
            family, [recorded], allow=lambda difference: (freshness.module_header_only(difference)
                                            or build_only_lakefile_edit(difference, family)))
        errors.extend(f"{system}: {error}" for error in verdict.errors)

    # Newest-per-system plots may combine records made at different times.
    # Recheck those selected answers together rather than relying only on each
    # source record's internal cross-check.
    for name in sorted(corpus_names):
        answers = {}
        for system, rows in current_rows.items():
            row = next((row for row in rows if row.get("name") == name), None)
            if row is not None and row.get("status") == "ok":
                degrees = row.get("factor_degrees")
                if degrees is None:
                    errors.append(f"{system}: {name} answered without factor_degrees")
                else:
                    answers[system] = tuple(degrees)
        if len(set(answers.values())) > 1:
            rendered = ", ".join(
                f"{system}={list(degrees)}" for system, degrees in sorted(answers.items()))
            errors.append(f"{name}: current-system factor degrees disagree: {rendered}")

    if errors:
        print("factorization performance data is stale:", file=sys.stderr)
        for error in errors:
            print(f"  - {error}", file=sys.stderr)
        print("re-measure the affected systems on the shared host, or, "
              "for an edit that cannot change what was measured, add one JSON "
              "file naming the exact blob transition under "
              "scripts/bench/proof_only_runtime_exemptions/", file=sys.stderr)
        return 1
    print("factorization performance data covers the current corpus and source")
    return 0


def cli(argv: list[str]) -> int:
    if argv and argv[0] == "--record":
        if len(argv) not in (2, 4) or (len(argv) == 4 and argv[2] != "--ref"):
            print("usage: check_factor_sweep_freshness.py "
                  "--record <sweep.json> [--ref REF]", file=sys.stderr)
            return 2
        return record(Path(argv[1]), argv[3] if len(argv) == 4 else None)
    if argv:
        print("usage: check_factor_sweep_freshness.py "
              "[--record <sweep.json> [--ref REF]]", file=sys.stderr)
        return 2
    return main()


if __name__ == "__main__":
    raise SystemExit(cli(sys.argv[1:]))
