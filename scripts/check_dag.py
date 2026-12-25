#!/usr/bin/env python3
from __future__ import annotations

from pathlib import Path
import re
import sys

from libgraph import (
    EXTERNAL_IMPORT_ROOTS,
    PROOF_IMPORT_ROOTS,
    KNOWN_EXCEPTIONS,
    NATIVE_CARRIER_LIBS,
    TIER_ALGORITHMIC,
    TIER_TAUCETI,
    derive_tiers,
    library_tiers,
    check_lakefile_alignment,
    library_owner_for_path,
    load_lakefile_libs,
    load_libraries,
    may_import,
    reachable_dependencies,
    topological_order,
)


IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(.+?)\s*$"
)
LEAN_EXE_ROOT_RE = re.compile(r"^\s*root\s*:=\s*`([A-Za-z0-9_.]+)\s*$")
LEAN_GLOB_MODULE_RE = re.compile(r"`([A-Z][A-Za-z0-9_.]+)")
LEAN_LIB_RE = re.compile(r"^lean_lib\s+([A-Za-z0-9_]+)\b")
QUALIFIED_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$"
)
IMPORT_ALL_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+all\s+([A-Za-z0-9_.]+)\s*$"
)

# Private constructors and definition bodies form an ordinary/public-import API
# boundary. `import all` is a deliberate trusted-internals escape hatch, so
# every owning exception must be an exact reviewed path rather than a suffix or
# directory convention. The ECM diagnostic observes private preparation costs.
SEALED_IMPORT_ALL_ALLOWLIST: dict[str, frozenset[Path]] = {
    # Owning proofs inspect phase bodies and workspace updates. Replay creates
    # states only through public start; consumers retain the constructor seal.
    # These proof modules must not expose public unchecked State builders.
    "HexGroebner.MatrixState": frozenset({
        Path("HexGroebner/MatrixStateProof.lean"),
        Path("HexGroebner/MatrixStateFuel.lean"),
        Path("HexGroebner/MatrixStateSchedule.lean"),
        Path("HexGroebner/EliminationOutcome.lean"),
        Path("HexGroebner/EliminationWorkProof.lean"),
        Path("HexGroebner/EliminationValidationProof.lean"),
        Path("HexGroebner/EliminationPhaseProof.lean"),
        Path("HexGroebner/EliminationGatherStep.lean"),
        Path("HexGroebner/EliminationScanStep.lean"),
        Path("HexGroebner/EliminationScanLoop.lean"),
        Path("HexGroebner/EliminationOrderProof.lean"),
        Path("HexGroebner/EliminationInputProof.lean"),
        Path("HexGroebner/EliminationInvariant.lean"),
        Path("HexGroebner/EliminationProof.lean"),
        Path("HexGroebner/EliminationGatherProof.lean"),
        Path("conformance/HexGroebner/MatrixStateReplay.lean"),
        # The reference-kernel contract proofs of `computeWith_refines` inspect
        # the same phase bodies; they state predicates on `State` and build no
        # public `State` values.
        Path("HexGroebnerTheory/Refines/Matrix.lean"),
        Path("HexGroebnerTheory/Refines/MatrixInv.lean"),
        Path("HexGroebnerTheory/Refines/MatrixPhaseGather.lean"),
        Path("HexGroebnerTheory/Refines/MatrixPhaseInput.lean"),
        Path("HexGroebnerTheory/Refines/MatrixPhaseScan.lean"),
        Path("HexGroebnerTheory/Refines/MatrixPhases.lean"),
        Path("HexGroebnerTheory/Refines/MatrixStep.lean"),
        Path("HexGroebnerTheory/Refines/MatrixErrors/Step.lean"),
        Path("HexGroebnerTheory/Refines/Thresholds/Step.lean")}),
    # `interreduce_spec` and `decode_spec` are about private `F4` phases, so they
    # are private too; only the driver composition of `computeWith_refines`
    # and its every-route form (`Driver/Route.lean`, through `decodeBasis_spec`)
    # reaches them.
    "HexGroebnerTheory.Refines.Final": frozenset({
        Path("HexGroebnerTheory/Refines/Driver.lean"),
        Path("HexGroebnerTheory/Refines/Driver/Candidate.lean"),
        Path("HexGroebnerTheory/Refines/Driver/Route.lean")}),
    "HexIntFactor.EcmStage2": frozenset({
        Path("bench/HexPrimality/EcmDiagnostics/EcmPreparation.lean")}),
    # The companion's kernel-checked conformance instances reduce `prepare`'s body;
    # they construct no `PreparedDomain` values directly.
    "HexSturm.Basic": frozenset({
        Path("conformance/HexRealClosureTheory/KernelTowerConformance.lean"),
        Path("conformance/HexRealClosureTheory/KernelInfinitesimalConformance.lean")}),
    # The model equation supports consumers without exposing the implementation.
    "HexRealClosureTheory.NumberFieldTower": frozenset(),
    "HexInterval.Executable": frozenset(),
    "HexInterval.Runtime": frozenset(),
    "HexInterval.RuntimeController": frozenset(),
    "HexInterval.Search": frozenset(),
    "HexIntervalTheory.Driver": frozenset(),
    "HexIntervalTheory.Controller": frozenset(),
    "HexIntervalTheory.Proof": frozenset(),
    "HexIntervalTheory.RuntimeProof": frozenset(),
    "HexIntervalTheory.RuntimeTerminal": frozenset(),
}

UMBRELLA_BUILD_TARGETS = {
    "HexPosDefTheoryTests",
    "HexPosDefTheoryProofProbe",
    "HexOrderedFnTests",
    "HexRealClosureConformanceSupport",
    "HexRealClosureTheoryTests",
    "HexLLLBenchSupport",
    "HexGF2BenchSupport",
    "HexRankBenchSupport",
    "HexSignDetBenchSupport",
    "HexSturmBenchSupport",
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
    "HexMvPolyBenchSupport",
    "HexModularBenchSupport",
    "HexMvPolyTheoryProofProbe",
    "HexBerlekampZassenhausTheoryProofProbe",
    "HexBerlekampTheoryProofProbe",
    "HexGenericRankTests",
    "HexGenericRankTheoryProofProbe",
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


# SPEC-assigned optional public modules build with their owning library while
# staying outside its ordinary umbrella. Only these exact modules are allowed.
OPTIONAL_BUILD_MODULES = {
    "HexIntFactor": {"HexIntFactor.Pari", "HexIntFactor.Export",
        "HexIntFactor.Mixed.Replay", "HexIntFactor.Mixed.Import",
        "HexIntFactor.Mixed.Pari", "HexIntFactor.Mixed.Export"},
}


def parse_imports(path: Path) -> list[str]:
    imports: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = QUALIFIED_IMPORT_RE.match(line.split("--", 1)[0].rstrip())
        if match:
            imports.append(match.group(1))
    return imports


def lean_build_roots(lakefile: Path) -> set[str]:
    """Explicit executable roots and library entry modules, including opt-ins."""
    roots: set[str] = set()
    in_roots = False
    for line in lakefile.read_text(encoding="utf-8").splitlines():
        match = LEAN_EXE_ROOT_RE.match(line)
        if match:
            roots.add(match.group(1))
        if line.strip().startswith("roots := #["):
            in_roots = True
        if in_roots:
            roots.update(LEAN_GLOB_MODULE_RE.findall(line))
            if "]" in line:
                in_roots = False
    return roots


def lean_glob_modules(lakefile: Path, targets: set[str]) -> set[str]:
    r"""Explicit module names in selected build-only Lake targets.

    A production library glob is not an alternative to reachability from its
    public umbrella. Only the named verification/bench support targets may own
    modules that are intentionally absent from a shipped umbrella.
    """
    modules: set[str] = set()
    current_target: str | None = None
    in_globs = False
    for line in lakefile.read_text(encoding="utf-8").splitlines():
        target_match = LEAN_LIB_RE.match(line)
        if target_match:
            current_target = target_match.group(1)
            in_globs = False
        elif line and not line[0].isspace():
            current_target = None
            in_globs = False
        if current_target not in targets:
            continue
        if "globs := #[" in line:
            in_globs = True
        if in_globs:
            modules.update(LEAN_GLOB_MODULE_RE.findall(line))
            if "]" in line:
                in_globs = False
    return modules


def module_name_for(rel_path: Path) -> str:
    """`HexFoo/Bar/Baz.lean` → `HexFoo.Bar.Baz`."""
    return ".".join(rel_path.with_suffix("").parts)


def import_closure_in_library(
    root: Path, entry_module: str, owner: str
) -> set[str]:
    """Modules belonging to `owner` reachable from `entry_module`.

    Walks `import` lines, but only crawls into modules whose name starts
    with `owner.`; that's enough for the umbrella-completeness check,
    which only compares against files under `owner/`.
    """
    seen: set[str] = set()
    stack: list[str] = [entry_module]
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        rel = Path(*module.split(".")).with_suffix(".lean")
        path = root / rel
        if not path.exists():
            continue
        seen.add(module)
        for imported in parse_imports(path):
            if imported == owner or imported.startswith(owner + "."):
                stack.append(imported)
    return seen


def check_groebner_imports(root: Path) -> list[str]:
    """Keep optional phase/dispatch proofs out of executable library roots."""
    modules: set[str] = set()
    for entry in ["HexGroebner", "HexGroebner.Elimination"]:
        modules |= import_closure_in_library(root, entry, "HexGroebner")
    optional = {
        module_name_for(path)
        for path in SEALED_IMPORT_ALL_ALLOWLIST["HexGroebner.MatrixState"]
        if path.parts[0] == "HexGroebner"
    } | {"HexGroebner.EliminationDispatchProof"}
    return [
        f"HexGroebner executable imports optional proof module {module}"
        for module in sorted(modules & optional)
    ]


def check_umbrella_completeness(
    root: Path, libraries, build_roots: set[str]
) -> list[str]:
    """Every regular module under `Foo/` must be reachable from either
    `Foo.lean` (umbrella) or an explicit Lake executable/glob root.

    A module reachable only from a separate build root is still absent from
    the library's shared object `libHex_Foo.dylib`, but that's fine —
    its symbols ship with the executable and downstream libraries don't
    expect to call into bench / emit-fixture code.
    """
    errors: list[str] = []
    for owner in libraries:
        directory = root / owner
        if not directory.is_dir():
            continue
        umbrella_path = root / f"{owner}.lean"
        if not umbrella_path.exists():
            continue
        reachable = import_closure_in_library(root, owner, owner)
        for build_root in build_roots:
            reachable |= import_closure_in_library(root, build_root, owner)
        for lean_file in sorted(directory.rglob("*.lean")):
            module = module_name_for(lean_file.relative_to(root))
            if module in build_roots:
                continue
            if module in reachable:
                continue
            errors.append(
                f"{owner}.lean does not (transitively) import {module}; "
                "add it to the umbrella, or declare it as an explicit Lake build root"
            )
    return errors


def project_lean_files(root: Path) -> list[Path]:
    files = []
    for path in root.rglob("*.lean"):
        if ".lake" in path.parts:
            continue
        files.append(path.relative_to(root))
    return sorted(files)


def check_adapter_imports(root: Path, files: list[Path], libraries) -> list[str]:
    """Keep development-only modules out of library source and published umbrellas.

    Check full module paths even for imports within the same library prefix.
    Manuals and conformance may exercise adapters; library code may not depend
    on sources omitted by release publishing.
    """
    modules = {
        module_name_for(path.relative_to("adapters"))
        for path in files if path.parts[0] == "adapters"
    }
    errors = []
    for rel_path in files:
        owner = rel_path.parts[0].removesuffix(".lean")
        if owner not in libraries or owner == "HexManual":
            continue
        for line_no, line in enumerate((root / rel_path).read_text().splitlines(), start=1):
            match = IMPORT_RE.match(line.split("--", 1)[0])
            if not match:
                continue
            for module in match.group(1).split():
                if module in modules:
                    errors.append(f"{rel_path}:{line_no} imports development adapter {module} "
                                  "from library source")
    return errors


def check_sealed_import_all(root: Path, files: list[Path]) -> list[str]:
    """Reject trusted-internals imports outside exact reviewed owning paths.

    This scan deliberately covers every project Lean file, including roots such
    as ``conformance/`` and ``bench/`` which have no library DAG owner.
    """
    errors = []
    for rel_path in files:
        path = root / rel_path
        for line_no, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), start=1
        ):
            import_all = IMPORT_ALL_RE.match(line.split("--", 1)[0].rstrip())
            if not import_all:
                continue
            module = import_all.group(1)
            allowed = SEALED_IMPORT_ALL_ALLOWLIST.get(module)
            if allowed is not None and rel_path not in allowed:
                errors.append(
                    f"{rel_path}:{line_no} uses `import all {module}` outside its "
                    "exact trusted-internals allowlist"
                )
    return errors


# Lean's own packages. A Mathlib-free library imports only these and other
# Mathlib-free Hex modules (SPEC/design-principles.md), so in particular it
# does not reach Batteries, even through another library's imports.
CORE_IMPORT_ROOTS = {"Init", "Std", "Lean", "Lake"}
LEAN_GLOB_ENTRY_RE = re.compile(r"(?:\.(one|submodules|andSubmodules)\s+)?`([A-Z][A-Za-z0-9_.]+)")
HEADER_KEYWORDS = {"module", "prelude", "public", "private", "meta", "all"}


def header_imports(text: str) -> list[str]:
    """Modules imported by a Lean file's header.

    Comments (nested block comments included) are removed first, then the
    header is read token by token up to the first token that is not part of
    a `module`/`prelude`/`import` directive, so an import split across lines
    or sharing a line with another directive is still found.
    """
    stripped: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            if not depth:
                stripped.append(" ")
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            newline = text.find("\n", i)
            i = len(text) if newline < 0 else newline
        else:
            stripped.append(text[i])
            i += 1
    tokens = "".join(stripped).split()
    imports: list[str] = []
    index = 0
    while index < len(tokens):
        token = tokens[index]
        if token == "import" and index + 1 < len(tokens):
            index += 1
            if tokens[index] == "all" and index + 1 < len(tokens):
                index += 1
            imports.append(tokens[index])
        elif token not in HEADER_KEYWORDS:
            break
        index += 1
    return imports


def lean_lib_modules(lakefile: Path, targets: set[str]) -> dict[str, set[str]]:
    """Modules named in the `roots` and `globs` of the selected `lean_lib`s."""
    modules: dict[str, set[str]] = {target: set() for target in targets}
    lists: list[tuple[str, str]] = []
    current: str | None = None
    buffer: list[str] | None = None
    for line in lakefile.read_text(encoding="utf-8").splitlines():
        target_match = LEAN_LIB_RE.match(line)
        if target_match:
            current = target_match.group(1)
            buffer = None
        elif line and not line[0].isspace():
            current = None
            buffer = None
        if current not in targets:
            continue
        if buffer is None and ("roots := #[" in line or "globs := #[" in line):
            buffer = []
        if buffer is not None:
            line = line.split("--", 1)[0]
            buffer.append(line)
            if "]" in line:
                lists.append((current, " ".join(buffer)))
                buffer = None
    for target, text in lists:
        for kind, name in LEAN_GLOB_ENTRY_RE.findall(text):
            if kind in ("", "one", "andSubmodules"):
                modules[target].add(name)
            if kind in ("submodules", "andSubmodules"):
                directory = lakefile.parent / name.replace(".", "/")
                modules[target].update(
                    module_name_for(path.relative_to(lakefile.parent))
                    for path in directory.rglob("*.lean")
                )
    return modules


def check_mathlib_free_closure(root: Path, libraries) -> list[str]:
    """Walk each Mathlib-free library's import closure for non-core packages.

    The seeds are the modules of every `mathlib: false` library and of every
    native carrier `lean_lib`, which is Mathlib-free by contract. Modules found
    in this repository are followed through their own imports. A module of a
    Mathlib library, or of a package other than Lean's own, ends the walk with
    an error naming one import chain that reaches it. A carrier that takes
    modules of a Mathlib library (`HexRCFNative` takes `HexRCF`'s builders)
    has that library's modules followed instead.
    """
    memo: dict[tuple[str, frozenset[str]], list[str] | None] = {}

    def first_bad(module: str, follow: frozenset[str]) -> list[str] | None:
        key = (module, follow)
        if key in memo:
            return memo[key]
        memo[key] = None
        top = module.split(".", 1)[0]
        path = root / (module.replace(".", "/") + ".lean")
        if top in CORE_IMPORT_ROOTS:
            chain = None
        elif top in libraries and libraries[top].mathlib and top not in follow:
            chain = [module]
        elif not path.is_file():
            chain = [module]
        else:
            chain = None
            for imported in header_imports(path.read_text(encoding="utf-8")):
                tail = first_bad(imported, follow)
                if tail is not None:
                    chain = [module, *tail]
                    break
        memo[key] = chain
        return chain

    seeds: dict[str, tuple[list[str], frozenset[str]]] = {}
    for owner, info in libraries.items():
        if info.mathlib or info.is_external or owner in KNOWN_EXCEPTIONS:
            continue
        files = sorted((root / owner).rglob("*.lean")) if (root / owner).is_dir() else []
        if (root / f"{owner}.lean").is_file():
            files.append(root / f"{owner}.lean")
        seeds[owner] = ([module_name_for(path.relative_to(root)) for path in files],
                        frozenset())
    lakefile = root / "lakefile.lean"
    if lakefile.is_file():
        for carrier, modules in sorted(lean_lib_modules(lakefile, NATIVE_CARRIER_LIBS).items()):
            follow = frozenset(
                module.split(".", 1)[0] for module in modules
                if module.split(".", 1)[0] in libraries
            )
            seeds[carrier] = (sorted(modules), follow)

    errors: list[str] = []
    for owner, (modules, follow) in seeds.items():
        reported: set[str] = set()
        for module in modules:
            chain = first_bad(module, follow)
            if chain is None or chain[-1] in reported:
                continue
            reported.add(chain[-1])
            errors.append(
                f"Mathlib-free {owner} reaches {chain[-1]}: " + " -> ".join(chain)
            )
    return errors


def import_roots(line: str) -> list[str]:
    match = IMPORT_RE.match(line.split("--", 1)[0].rstrip())
    if not match:
        return []
    roots = []
    for token in match.group(1).replace(",", " ").split():
        token = token.strip()
        if token:
            roots.append(token.split(".", 1)[0])
    return roots


def tauceti_importers(
    root: Path, files: list[Path], libraries
) -> dict[str, list[tuple[Path, int]]]:
    """Libraries whose own sources (adapters included) import TauCeti."""
    found: dict[str, list[tuple[Path, int]]] = {}
    for rel_path in files:
        owner = library_owner_for_path(rel_path, libraries)
        if owner is None or owner not in libraries:
            continue
        lines = (root / rel_path).read_text(encoding="utf-8").splitlines()
        for line_no, line in enumerate(lines, start=1):
            if "TauCeti" in import_roots(line):
                found.setdefault(owner, []).append((rel_path, line_no))
    return found


def check_tiers(root: Path, files: list[Path], libraries, closure) -> list[str]:
    """Keep the release tiers of PLAN/Releases.md § "Release tiers" closed.

    An algorithmic (`mathlib: false`) library depends only on algorithmic
    libraries, so the algorithmic tier can be built and released against Lean
    core alone. A library that imports TauCeti, or depends on one that does,
    is in the tauceti tier and must say so with `tauceti: true`; every other
    `mathlib: true` library is in the mathlib tier and never imports TauCeti.
    The tier is derived from the imports and checked against the declaration,
    so a new TauCeti import cannot silently delay a library's release.
    """
    declared = library_tiers(libraries)
    importers = tauceti_importers(root, files, libraries)
    derived = derive_tiers(libraries, set(importers), closure)
    errors: list[str] = []
    for name, tier in declared.items():
        if tier != TIER_ALGORITHMIC:
            continue
        info = libraries[name]
        for dep in (*info.deps, *info.adapter_deps):
            if declared.get(dep, TIER_ALGORITHMIC) != TIER_ALGORITHMIC:
                errors.append(
                    f"algorithmic {name} depends on {dep} ({declared[dep]} tier); "
                    "algorithmic libraries depend only on algorithmic libraries"
                )
    for name, sites in sorted(importers.items()):
        if declared.get(name) == TIER_TAUCETI:
            continue
        rel_path, line_no = sites[0]
        more = f" and {len(sites) - 1} more" if len(sites) > 1 else ""
        errors.append(
            f"{rel_path}:{line_no}{more} imports TauCeti but {name} is in the "
            f"{declared.get(name, TIER_ALGORITHMIC)} tier; only tauceti: true "
            "libraries may import TauCeti"
        )
    for name, tier in derived.items():
        if declared[name] == tier or name in importers:
            continue
        if tier == TIER_TAUCETI:
            via = sorted(
                dep for dep in closure[name]
                if dep in importers or declared.get(dep) == TIER_TAUCETI
            )
            errors.append(
                f"{name} depends on tauceti-tier {', '.join(via)} but is in the "
                f"{declared[name]} tier; declare tauceti: true"
            )
        elif declared[name] == TIER_TAUCETI:
            errors.append(
                f"{name} has tauceti: true but neither it nor any dependency "
                "imports TauCeti; drop the flag to move it to the mathlib tier"
            )
    return errors


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    errors: list[str] = []

    try:
        libraries = load_libraries(root / "libraries.yml")
        lakefile_libs = load_lakefile_libs(root)
        topological_order(libraries)
        reachable = reachable_dependencies(libraries)
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        return 1

    errors.extend(check_lakefile_alignment(libraries, lakefile_libs))

    # Root-file existence per PLAN/Conventions.md §"Library status":
    #   active local entry  ⟺  <Name>.lean exists at repo root
    #   planned/draft entry  ⟹  <Name>.lean must not exist
    # External libraries are consumed via a git `require`; their sources
    # (root file included) live in the released repo, not locally, so they
    # are exempt from the local root-file existence check.
    active_names = [
        name for name, info in libraries.items()
        if info.is_active and not info.is_external
    ]
    nonactive_names = [name for name, info in libraries.items() if not info.is_active]
    for name in active_names + sorted(KNOWN_EXCEPTIONS):
        if not (root / f"{name}.lean").exists():
            errors.append(f"missing root file {name}.lean")
    for name in nonactive_names:
        if (root / f"{name}.lean").exists():
            info = libraries[name]
            errors.append(
                f"{name}.lean exists at repo root but {name} has status: {info.status}; "
                f"non-active libraries must not have a root file"
            )

    lakefile = root / "lakefile.lean"
    build_roots = lean_build_roots(lakefile) | lean_glob_modules(
        lakefile, UMBRELLA_BUILD_TARGETS
    )
    for target, modules in OPTIONAL_BUILD_MODULES.items():
        build_roots |= lean_glob_modules(lakefile, {target}) & modules
    errors.extend(check_umbrella_completeness(root, libraries, build_roots))

    lean_files = project_lean_files(root)
    errors.extend(check_sealed_import_all(root, lean_files))
    errors.extend(check_groebner_imports(root))
    errors.extend(check_adapter_imports(root, lean_files, libraries))
    errors.extend(check_mathlib_free_closure(root, libraries))
    errors.extend(check_tiers(root, lean_files, libraries, reachable))

    for rel_path in lean_files:
        owner = library_owner_for_path(rel_path, libraries)
        if owner is None:
            continue
        path = root / rel_path
        for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
            for imported_root in import_roots(line):
                if imported_root == owner:
                    continue
                if imported_root in PROOF_IMPORT_ROOTS:
                    if owner != "HexManual" and not libraries[owner].mathlib:
                        errors.append(
                            f"{rel_path}:{line_no} imports {imported_root} but {owner} is not a mathlib bridge"
                        )
                    continue
                if imported_root == "Verso":
                    if owner != "HexManual":
                        errors.append(f"{rel_path}:{line_no} imports Verso outside HexManual")
                    continue
                if imported_root in libraries:
                    if (
                        owner in libraries
                        and owner != "HexManual"
                        and not may_import(
                            owner, imported_root, libraries, reachable,
                            adapter=rel_path.parts[0] == "adapters",
                        )
                    ):
                        errors.append(
                            f"{rel_path}:{line_no} imports {imported_root} without a dependency path from {owner}"
                        )
                    continue
                if imported_root in EXTERNAL_IMPORT_ROOTS:
                    continue

    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
