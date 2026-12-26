from __future__ import annotations

from collections import OrderedDict, deque
from dataclasses import dataclass
from pathlib import Path
import ast
import re
import tomllib


# Repo-root modules that carry a `lean_lib` but are not project libraries:
# `Hex` is the shared test/bench helper, `HexManual` the Verso manual,
# `HexAggregateCheck` the mirror of the released aggregate's umbrella, and
# `HexGraph` the one-file graph representation folded into hex-graph-iso
# (it ships inside `leanprover/hex-graph-iso` via `extra_paths`; a second
# consumer is the trigger to promote it to a library of its own).
KNOWN_EXCEPTIONS = {"Hex", "HexManual", "HexAggregateCheck", "HexGraph"}
# Native carrier lean_libs: each takes the modules binding a library's C code,
# plus the objects, so Windows can link them (PLAN/Conventions.md). They are part
# of the library named by their prefix and are published inside its repository.
# `HexRCFNative` instead takes the Mathlib-free builder modules of the Mathlib
# library `HexRCF`, so that its tactic runs them natively.
NATIVE_CARRIER_LIBS = {"HexArithNative", "HexModArithNative", "HexGroebnerNative", "HexGroebnerMonomialNative", "HexGroebnerEliminationNative", "HexGroebnerStateNative", "HexGroebnerMatrixNative", "HexGroebnerTrieNative", "HexGroebnerCombinationNative", "HexGroebnerInstallNative", "HexGroebnerFieldNative", "HexGroebnerContainmentNative", "HexGroebnerExtensionNative", "HexGroebnerPairsNative", "HexGroebnerSignatureNative", "HexGroebnerRewriteNative", "HexGroebnerTrieBuildNative", "HexGroebnerVectorsNative", "HexGroebnerDecodeNative", "HexGroebnerLeadsNative", "HexGroebnerCloseNative", "HexGroebnerRowBatchNative", "HexGroebnerRawNative", "HexGroebnerDivideNative", "HexGroebnerExitNative", "HexRCFNative"}
# Build-only lean_libs for drivers, proof probes and examples under
# `bench/`, `conformance/` and `examples/`. They are not project libraries (no libraries.yml
# entry, no repo-root file); exempt them from the Lake-config alignment check only.
BUILD_ONLY_LIBS = {
    "HexPosDefTheoryTests",
    "HexPosDefTheoryProofProbe",
    "RealClosureConsumer",
    "HexOrderedFnTests",
    "HexRealClosureConformanceSupport",
    "HexRealClosureTheoryTests",
    "HexRealClosureReplayTests",
    "HexGraphIsoProofProbe",
    "HexGraphIsoSparseProofProbe",
    "HexGraphIsoTheoryProofProbe",
    "HexPermGroupTheoryProofProbe",
    "HexLLLBenchSupport",
    "HexGF2BenchSupport",
    "HexGroebnerBenchSupport",
    "HexGroebnerDriverSupport",
    "HexRankBenchSupport",
    "HexSignDetBenchSupport",
    "HexSturmBenchSupport",
    "HexSignDetTheoryProofProbe",
    "HexRealClosureTheoryProofProbe",
    "HexSignDetTheoryDiagnostics",
    "HexSignDetTheoryDepthThree",
    "HexCADTheoryKahan",
    "HexCADTheoryReplay",
    "HexCADTheoryProofProbe",
    "HexRealTacticProofProbe",
    "HexRealCoefficientsProofProbe",
    "HexBerlekampKernelProbe",
    "HexPrimalityKernelProbe",
    "HexPrimalityElabProbe",
    "HexPrimalityElabProbeScientific",
    "HexPrimalityConstructionProbe",
    "HexPrimalityTheoryProofProbe",
    "HexECPPTheoryProofProbe",
    "HexECPPTheoryPariIO",
    "HexIntFactorPariIO",
    "HexECPPTheoryTests",
    "HexIntFactorKernelProbe",
    "HexIntFactorTests",
    "HexIntFactorMixedFrozen",
    "HexIntFactorTheoryTests",
    "HexIntFactorTheoryProofProbe",
    "HexIntFactorFieldConformance",
    "HexMvGcdKernelProbe",
    "HexMvGcdBenchSupport",
    "HexMvFactorBenchSupport",
    "HexMvFactorKernelProbe",
    "HexRationalFnBenchSupport",
    "HexRationalFnKernelProbe",
    "HexReflectProofProbe",
    "HexMvPolyBenchSupport",
    "HexModularBenchSupport",
    "HexMvPolyTheoryProofProbe",
    "HexMvFactorTheoryProofProbe",
    "HexBerlekampZassenhausTheoryProofProbe",
    "HexBerlekampTheoryProofProbe",
    "HexGenericRankTests",
    "HexGenericRankTheoryProofProbe",
    "HexReflectTheoryProofProbe",
    "HexDeterminantalIdealTheoryProofProbe",
    "HexRankTests",
    "HexRealAlgebraicTheoryTests",
    "HexSturmTheoryTests",
    "HexRankTheoryProofProbe",
    "HexCharPolyTheoryProofProbe",
    "HexCharPolyTheoryMeasurements",
    "HexBareissTheoryProofProbe",
    "HexPolyDetTheoryProofProbe",
    "HexPolyDetTheoryDiagnostics",
    "HexKroneckerTests",
    "HexVirtualSubstTests",
    "HexRealTacticTests",
    "HexVirtualSubstTheoryProofProbe",
    "HexCoveringsTheoryProofProbe",
    "HexVirtualSubstRouteProbes",
    "HexVirtualSubstCoverage",
    "HexRealRootsTheoryReplayProbe",
    "HexRCFBenchSupport",
    "HexRCFProofProbe",
    "HexRCFProofProbeMeasurements",
    "HexRCFCellRequestedStress",
    "HexRCFAlgebraicCellsStress",
    "HexRealFormulaProofProbe",
    "HexQuerySemantics",
    "HexRealCoefficientsSamples",
    "HexConformance",
    "HexFactorizationModules",
    "HexMvFactorizationTests",
    "HexMvLintTests",
    "HexRealFormulaLintTests",
    "HexCADTheoryLintTests",
    "HexCoveringsTheoryLintTests",
    "HexRealTacticLintTests",
    "HexRealCoefficientsLintTests",
    "HexVirtualSubstTheoryLintTests",
    "HexRealClosureTheoryLintTests",
    "HexReflectLintTests",
    "HexRationalFnTests",
    "HexReleaseTests",
    "HexSparsePolyTests",
    "HexTruncatedSeriesTests",
    "HexSmithTests",
    "HexStructuralTacticTests",
    "HexStructuralTacticProofProbe",
    "HexLatticeEnumTests",
    "HexDeterminantalIdealTests",
    "HexPermGroupTests",
    "HexGraphIsoTests",
    "HexGraphIsoCfiDiagnostics",
    "HexCharPolyTests",
    "HexReleaseExamples",
}
EXTERNAL_IMPORT_ROOTS = {"Mathlib", "Verso"}
PROOF_IMPORT_ROOTS = {"Mathlib", "TauCeti"}
RELEASE_LIBRARIES = {
    1: [
        "HexModArith",
        "HexPoly",
        "HexPolyFp",
        "HexGFqRing",
        "HexGFqField",
        "HexGF2",
    ],
    2: [
        "HexModArith",
        "HexPoly",
        "HexPolyFp",
        "HexGFqRing",
        "HexGFqField",
        "HexGF2",
        "HexBerlekamp",
        "HexBerlekampTheory",
        "HexConway",
        "HexGFq",
    ],
    3: [
        "HexModArith",
        "HexPoly",
        "HexPolyFp",
        "HexGFqRing",
        "HexGFqField",
        "HexGF2",
        "HexBerlekamp",
        "HexBerlekampTheory",
        "HexConway",
        "HexGFq",
        "HexPolyZ",
        "HexHensel",
        "HexBerlekampZassenhaus",
        "HexBerlekampZassenhausTheory",
    ],
    4: [
        "HexModArith",
        "HexPoly",
        "HexPolyFp",
        "HexGFqRing",
        "HexGFqField",
        "HexGF2",
        "HexBerlekamp",
        "HexBerlekampTheory",
        "HexConway",
        "HexGFq",
        "HexPolyZ",
        "HexHensel",
        "HexBerlekampZassenhaus",
        "HexBerlekampZassenhausTheory",
        "HexLLL",
    ],
    5: [
        "HexRoots",
        "HexRootsTheory",
        "HexRealRoots",
        "HexRealRootsTheory",
    ],
}


VALID_STATUSES = {"active", "planned", "draft"}
LIBRARY_FIELDS = {
    "deps",
    "adapter_deps",
    "mathlib",
    "done_through",
    "status",
    "proof_probes",
    "external",
    "tauceti",
}
# Fields that existed in earlier schemas. A stale snippet that still carries
# one fails loudly with the reason instead of an opaque parse error.
REMOVED_LIBRARY_FIELDS = {
    "phase4": (
        "the phase4 block was removed; state comparator performance targets "
        "in the library SPEC (see SPEC/benchmarking.md)"
    ),
}


@dataclass(frozen=True)
class LibraryInfo:
    name: str
    deps: tuple[str, ...]
    mathlib: bool
    done_through: int
    status: str
    proof_probes: tuple[str, ...] = ()
    external: str | None = None
    adapter_deps: tuple[str, ...] = ()
    tauceti: bool = False

    @property
    def is_active(self) -> bool:
        return self.status == "active"

    @property
    def is_external(self) -> bool:
        """True iff the library lives in its own released git repo.

        External libraries are consumed via a git ``require`` in the
        Lake config rather than a local ``lean_lib`` plus root file, so
        the Lake-alignment and root-file checks are waived for them
        (they still participate in the dependency-closure graph)."""
        return self.external is not None


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def load_libraries(path: Path | None = None) -> "OrderedDict[str, LibraryInfo]":
    path = path or repo_root() / "libraries.yml"
    lines = path.read_text(encoding="utf-8").splitlines()
    libs: "OrderedDict[str, LibraryInfo]" = OrderedDict()
    in_libraries = False
    current_name: str | None = None
    current_fields: dict[str, object] = {}

    def flush_current() -> None:
        nonlocal current_name, current_fields
        if current_name is None:
            return
        unknown = current_fields.keys() - LIBRARY_FIELDS
        if unknown:
            raise ValueError(f"{current_name} has unknown fields: {sorted(unknown)}")
        missing = {"deps", "mathlib", "done_through", "status"} - current_fields.keys()
        if missing:
            raise ValueError(f"{current_name} missing fields: {sorted(missing)}")
        deps = current_fields["deps"]
        if not isinstance(deps, list) or not all(isinstance(dep, str) for dep in deps):
            raise ValueError(f"{current_name} has malformed deps")
        adapter_deps = current_fields.get("adapter_deps", [])
        if not isinstance(adapter_deps, list) or not all(isinstance(dep, str) for dep in adapter_deps):
            raise ValueError(f"{current_name} has malformed adapter_deps")
        mathlib = current_fields["mathlib"]
        if not isinstance(mathlib, bool):
            raise ValueError(f"{current_name} has malformed mathlib flag")
        done_through = current_fields["done_through"]
        if not isinstance(done_through, int):
            raise ValueError(f"{current_name} has malformed done_through")
        status = current_fields["status"]
        if not isinstance(status, str) or status not in VALID_STATUSES:
            raise ValueError(
                f"{current_name} has malformed status {status!r}; "
                f"must be one of {sorted(VALID_STATUSES)}"
            )
        if status != "active" and done_through != 0:
            raise ValueError(
                f"{current_name} has status: {status} but done_through: {done_through}; "
                f"non-active libraries must have done_through == 0 "
                f"(see PLAN/Conventions.md §'Library status')"
            )
        proof_probes = current_fields.get("proof_probes", [])
        if not isinstance(proof_probes, list) or not all(
            isinstance(probe, str) for probe in proof_probes
        ):
            raise ValueError(f"{current_name} has malformed proof_probes")
        if len(proof_probes) != len(set(proof_probes)):
            raise ValueError(f"{current_name} has duplicate proof_probes entries")
        for probe in proof_probes:
            parts = Path(probe).parts
            if (
                Path(probe).is_absolute()
                or ".." in parts
                or "\\" in probe
                or any(char in probe for char in "*?[]{}")
                or Path(probe).as_posix() != probe
                or Path(probe).suffix == ".lean"
                or len(parts) < 2
                or parts[0] != "bench"
                or parts[1] != current_name
            ):
                raise ValueError(
                    f"{current_name} has invalid proof probe path {probe!r}; "
                    f"expected bench/{current_name} or a subtree below it"
                )
        tauceti = current_fields.get("tauceti", False)
        if not isinstance(tauceti, bool):
            raise ValueError(f"{current_name} has malformed tauceti flag")
        if tauceti and not mathlib:
            raise ValueError(
                f"{current_name} has tauceti: true but mathlib: false; "
                f"TauCeti depends on Mathlib"
            )
        external = current_fields.get("external")
        if external is not None and not isinstance(external, str):
            raise ValueError(f"{current_name} has malformed external field")
        libs[current_name] = LibraryInfo(
            name=current_name,
            deps=tuple(deps),
            adapter_deps=tuple(adapter_deps),
            mathlib=mathlib,
            done_through=done_through,
            status=status,
            proof_probes=tuple(proof_probes),
            external=external,
            tauceti=tauceti,
        )
        current_name = None
        current_fields = {}

    line_index = 0
    while line_index < len(lines):
        raw_line = lines[line_index]
        content = _strip_comment(raw_line).rstrip()
        line_index += 1
        if not content:
            continue
        if not in_libraries:
            if content == "libraries:":
                in_libraries = True
            continue
        indent = len(content) - len(content.lstrip(" "))
        stripped = content.strip()
        if indent == 2 and stripped.endswith(":"):
            flush_current()
            current_name = stripped[:-1]
            if not current_name:
                raise ValueError("empty library name")
            continue
        if indent == 4 and ":" in stripped and current_name is not None:
            key, value = [part.strip() for part in stripped.split(":", 1)]
            if key in REMOVED_LIBRARY_FIELDS:
                raise ValueError(
                    f"{current_name} has removed field {key!r}: "
                    f"{REMOVED_LIBRARY_FIELDS[key]}"
                )
            if key == "external":
                current_fields[key] = _parse_string(value)
                continue
            current_fields[key] = _parse_scalar(value)
            continue
        raise ValueError(f"cannot parse line: {raw_line}")
    flush_current()

    if not libs:
        raise ValueError("no libraries found in libraries.yml")

    for name, info in libs.items():
        for dep in (*info.deps, *info.adapter_deps):
            if dep not in libs:
                raise ValueError(f"{name} depends on unknown library {dep}")

    probe_paths = [
        (name, Path(probe))
        for name, info in libs.items()
        for probe in info.proof_probes
    ]
    for index, (name, probe) in enumerate(probe_paths):
        for other_name, other in probe_paths[index + 1:]:
            if probe == other or probe in other.parents or other in probe.parents:
                raise ValueError(
                    f"overlapping proof probe paths: {name}:{probe} and "
                    f"{other_name}:{other}"
                )

    # Invariant: active libraries depend only on active libraries.
    # Non-active libraries may depend on anything (the dep graph is
    # informational and may reference libraries in any state).
    # See PLAN/Conventions.md §"Library status".
    for name, info in libs.items():
        if not info.is_active:
            continue
        for dep in (*info.deps, *info.adapter_deps):
            if not libs[dep].is_active:
                raise ValueError(
                    f"{name} (status: active) depends on {dep} "
                    f"(status: {libs[dep].status}); active libraries "
                    f"depend only on active libraries"
                )
    return libs


_BARE_STRING_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")


def _strip_comment(raw: str) -> str:
    in_single = False
    in_double = False
    escaped = False
    for index, char in enumerate(raw):
        if escaped:
            escaped = False
            continue
        if char == "\\" and in_double:
            escaped = True
            continue
        if char == "'" and not in_double:
            in_single = not in_single
            continue
        if char == '"' and not in_single:
            in_double = not in_double
            continue
        if char == "#" and not in_single and not in_double:
            return raw[:index]
    return raw


def _parse_scalar(raw: str) -> object:
    if raw == "[]":
        return []
    if raw.startswith("[") and raw.endswith("]"):
        inner = raw[1:-1].strip()
        if not inner:
            return []
        return [part.strip() for part in inner.split(",")]
    if raw == "true":
        return True
    if raw == "false":
        return False
    if raw.isdigit():
        return int(raw)
    if _BARE_STRING_RE.match(raw):
        return raw
    raise ValueError(f"unsupported scalar: {raw}")


def _parse_string(raw: str) -> str:
    raw = raw.strip()
    if (raw.startswith('"') and raw.endswith('"')) or (
        raw.startswith("'") and raw.endswith("'")
    ):
        value = ast.literal_eval(raw)
        if not isinstance(value, str):
            raise ValueError(f"expected string, got {raw}")
        return value
    if raw == "":
        raise ValueError("expected non-empty string")
    return raw


# `where` is optional: Lake accepts a bare `lean_lib Foo` with default settings.
LEAN_LIB_RE = re.compile(r"^\s*lean_lib\s+([A-Za-z0-9_«»]+)(?:\s+where)?\s*$")
TOML_NAME_RE = re.compile(r'^\s*name\s*=\s*"([^"]+)"\s*$')


def load_lakefile_libs(path: Path | None = None) -> list[str]:
    root = repo_root()
    if path is None:
        lean_path = root / "lakefile.lean"
        toml_path = root / "lakefile.toml"
    elif path.is_dir():
        lean_path = path / "lakefile.lean"
        toml_path = path / "lakefile.toml"
    elif path.name == "lakefile.lean":
        lean_path = path
        toml_path = path.with_name("lakefile.toml")
    else:
        toml_path = path
        lean_path = path.with_name("lakefile.lean")

    if lean_path.exists():
        libs: list[str] = []
        for line in lean_path.read_text(encoding="utf-8").splitlines():
            match = LEAN_LIB_RE.match(line)
            if match:
                libs.append(match.group(1))
        if not libs:
            raise ValueError("no lean_lib entries found in lakefile.lean")
        return libs

    if not toml_path.exists():
        raise FileNotFoundError(f"missing Lake config: neither {lean_path} nor {toml_path} exists")

    data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    entries = data.get("lean_lib", [])
    libs: list[str] = []
    for entry in entries:
        if not isinstance(entry, dict) or "name" not in entry:
            raise ValueError("malformed [[lean_lib]] entry in lakefile.toml")
        libs.append(entry["name"])
    return libs


def check_lakefile_alignment(libraries: OrderedDict[str, LibraryInfo], lakefile_libs: list[str]) -> list[str]:
    errors: list[str] = []
    # Lake alignment per PLAN/Conventions.md §"Library status":
    #   active local entry  ⟺  lean_lib in lakefile
    #   planned/draft entry  ⟹  no lean_lib in lakefile
    # External libraries (released into their own git repo and consumed via
    # a git `require`) have no local `lean_lib`; they are exempt from this
    # check while still participating in the dependency graph.
    active_library_names = {
        name for name, info in libraries.items()
        if info.is_active and not info.is_external
    }
    nonactive_library_names = {
        name for name, info in libraries.items()
        if not info.is_active and not info.is_external
    }
    external_library_names = {name for name, info in libraries.items() if info.is_external}
    lake_names = set(lakefile_libs)
    for name in sorted(active_library_names - lake_names):
        errors.append(f"libraries.yml entry {name} (status: active) missing from Lake config")
    for name in sorted(nonactive_library_names & lake_names):
        info = libraries[name]
        errors.append(
            f"libraries.yml entry {name} (status: {info.status}) "
            f"appears in Lake config; non-active libraries must not have a lean_lib entry"
        )
    for name in sorted(
        lake_names
        - active_library_names
        - nonactive_library_names
        - external_library_names
        - KNOWN_EXCEPTIONS
        - BUILD_ONLY_LIBS
        - NATIVE_CARRIER_LIBS
    ):
        errors.append(f"Lake config library {name} missing from libraries.yml")
    for name in sorted(KNOWN_EXCEPTIONS):
        if name not in lake_names:
            errors.append(f"known exception {name} missing from Lake config")
    return errors


def topological_order(libraries: OrderedDict[str, LibraryInfo]) -> list[str]:
    indegree = {name: 0 for name in libraries}
    reverse: dict[str, list[str]] = {name: [] for name in libraries}
    for name, info in libraries.items():
        indegree[name] = len(info.deps)
        for dep in info.deps:
            reverse[dep].append(name)
    queue = deque(name for name, degree in indegree.items() if degree == 0)
    order: list[str] = []
    while queue:
        name = queue.popleft()
        order.append(name)
        for child in reverse[name]:
            indegree[child] -= 1
            if indegree[child] == 0:
                queue.append(child)
    if len(order) != len(libraries):
        raise ValueError("libraries.yml dependency graph is cyclic")
    return order


def reachable_dependencies(libraries: OrderedDict[str, LibraryInfo]) -> dict[str, set[str]]:
    order = topological_order(libraries)
    closure: dict[str, set[str]] = {}
    for name in order:
        reachable = set()
        for dep in libraries[name].deps:
            reachable.add(dep)
            reachable.update(closure[dep])
        closure[name] = reachable
    return closure


def may_import(
    l_a: str,
    l_b: str,
    libraries: OrderedDict[str, LibraryInfo],
    closure: dict[str, set[str]] | None = None,
    *,
    adapter: bool = False,
) -> bool:
    """True iff a file in library ``l_a`` may import a module from ``l_b``.

    This holds when ``l_b == l_a`` or ``l_b`` is in ``l_a``'s transitive
    ``libraries.yml`` dependency closure. It mirrors Lake's actual
    symbol-visibility semantics and is the predicate the import-boundary
    check in ``check_dag.py`` and the issue-graph guard both consult
    (see PLAN/Conventions.md §"Inverted dependencies are rejected").

    Pass a precomputed ``closure`` (from ``reachable_dependencies``) when
    making many calls to avoid recomputing the topological closure each
    time; otherwise it is built on demand. Development adapter sources may
    additionally use their owner's ``adapter_deps`` and those libraries' normal
    dependencies. These edges do not enter the published library closure.
    """
    if l_a not in libraries:
        raise ValueError(f"unknown library {l_a!r}")
    if l_b not in libraries:
        raise ValueError(f"unknown library {l_b!r}")
    if l_b == l_a:
        return True
    if closure is None:
        closure = reachable_dependencies(libraries)
    if l_b in closure[l_a]:
        return True
    return adapter and any(
        l_b == dep or l_b in closure[dep]
        for dep in libraries[l_a].adapter_deps
    )


# Release tiers (PLAN/Releases.md § "Release tiers"). A tier is published at
# its own upstream's tag: algorithmic libraries at the Lean release, mathlib
# libraries at Mathlib's tag, tauceti libraries at TauCeti's tag.
TIER_ALGORITHMIC = "algorithmic"
TIER_MATHLIB = "mathlib"
TIER_TAUCETI = "tauceti"
TIERS = (TIER_ALGORITHMIC, TIER_MATHLIB, TIER_TAUCETI)


def library_tier(info: LibraryInfo) -> str:
    """The release tier a library declares through its `mathlib`/`tauceti` flags.

    `scripts/check_dag.py` checks the declaration against the imports and the
    dependency graph (`derive_tiers`), so consumers may rely on it.
    """
    if not info.mathlib:
        return TIER_ALGORITHMIC
    return TIER_TAUCETI if info.tauceti else TIER_MATHLIB


def library_tiers(libraries: OrderedDict[str, LibraryInfo]) -> dict[str, str]:
    """Declared tier of every active library."""
    return {
        name: library_tier(info)
        for name, info in libraries.items()
        if info.is_active
    }


def derive_tiers(
    libraries: OrderedDict[str, LibraryInfo],
    tauceti_importers: set[str],
    closure: dict[str, set[str]] | None = None,
) -> dict[str, str]:
    """Tier of every active library, computed rather than declared.

    The tauceti tier is every library whose own sources import TauCeti, plus
    every library that depends, transitively, on one of those. Of the rest,
    `mathlib: false` libraries are algorithmic and the others are mathlib.
    """
    if closure is None:
        closure = reachable_dependencies(libraries)
    tiers: dict[str, str] = {}
    for name, info in libraries.items():
        if not info.is_active:
            continue
        if name in tauceti_importers or closure[name] & tauceti_importers:
            tiers[name] = TIER_TAUCETI
        elif info.mathlib:
            tiers[name] = TIER_MATHLIB
        else:
            tiers[name] = TIER_ALGORITHMIC
    return tiers


def pascal_to_spec_path(name: str) -> str:
    if name == "HexManual":
        raise ValueError("HexManual does not have a SPEC/Libraries entry")
    if not name.startswith("Hex"):
        raise ValueError(f"unexpected library name {name}")
    tail = name[3:]
    tokens = []
    i = 0
    while i < len(tail):
        matched = None
        for token in ("GF2", "GFq", "LLL", "Fp", "CRT", "RCF", "ECPP", "CAD"):
            if tail.startswith(token, i):
                matched = token
                break
        if matched is not None:
            tokens.append(matched)
            i += len(matched)
            continue
        j = i + 1
        while j < len(tail) and not tail[j].isupper():
            j += 1
        tokens.append(tail[i:j])
        i = j
    mapping = {
        "GF2": "gf2",
        "GFq": "gfq",
        "LLL": "lll",
        "Fp": "fp",
        "CRT": "crt",
        "RCF": "rcf",
        "ECPP": "ecpp",
        "CAD": "cad",
        "Z": "z",
    }
    parts = ["hex"]
    for token in tokens:
        parts.append(mapping.get(token, token.lower()))
    slug = "-".join(parts)
    # Per-library SPEC is co-located at `<Lib>/SPEC/<slug>.md`; source-less
    # planned libraries keep their SPEC under `SPEC/Libraries/<slug>.md`.
    if Path(name).is_dir():
        return f"{name}/SPEC/{slug}.md"
    return f"SPEC/Libraries/{slug}.md"


def library_owner_for_path(path: Path, libraries: OrderedDict[str, LibraryInfo]) -> str | None:
    parts = path.parts
    if not parts:
        return None
    if parts[0] == "adapters" and len(parts) > 1:
        return library_owner_for_path(Path(*parts[1:]), libraries)
    first = parts[0]
    if first in libraries or first in KNOWN_EXCEPTIONS:
        return first
    if len(parts) == 1 and path.stem in libraries:
        return path.stem
    if len(parts) == 1 and path.stem in KNOWN_EXCEPTIONS:
        return path.stem
    return None
