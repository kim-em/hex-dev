#!/usr/bin/env python3
"""Require the module header in tracked Lean sources, without invoking Lean.

Lake configuration is a build script. Files in reports/ are retained artifacts,
not current source. The manual (HexManual.lean, HexManual/ and its
renderer Main.lean) is not module code: its chapters render library docstrings
and evaluate library definitions, which a module could only see through
`import all`. EXEMPT_FILES names the
other sources that inspect library internals. Every other tracked .lean
file is checked, including tests, benchmarks, conformance drivers, examples and
experiments.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path


def first_token(text: str) -> str:
    """Skip whitespace and nested Lean comments, then read the header token."""
    i = 1 if text.startswith("\ufeff") else 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                return ""
        else:
            start = i
            while i < len(text) and not text[i].isspace():
                if text.startswith(("--", "/-"), i):
                    break
                i += 1
            return text[start:i]
    return ""


EXEMPT_ROOTS = {"reports", "HexManual", "HexManual.lean", "Main.lean"}

# Sources that cannot be modules. Each stays a legacy (non-module) source, and
# only other legacy sources import it.
EXEMPT_FILES = {
    # Environment linters over whole libraries, kept from before the module
    # conversion; the newer lint files import their libraries with `import all`.
    "HexECPPTheory/LintTests.lean",
    "HexLatticeEnumTheory/LintTests.lean",
    "HexOrderedFnTheory/LintTests.lean",
    "HexRCF/LintTests.lean",
    "HexSmithTheory/LintTests.lean",
    "HexSparsePolyTheory/LintTests.lean",
    "HexSturmTheory/LintTests.lean",
    "HexTruncatedSeriesTheory/LintTests.lean",
    "conformance/HexPolyFast/Lint.lean",
    "conformance/HexSignDetTheory/Diagnostics/Lint.lean",
    # Independent axiom audits: `KernelReplay.AxiomClosure.collect` walks every checked
    # body down to `Init` and refuses one a module import hides, so it needs a legacy driver.
    "conformance/HexRCF/AlgebraicPreparationConformance.lean",
    "conformance/HexRCF/BoundedSource.lean",
    "conformance/HexRCF/BoundedSource/Proofs.lean",
    "conformance/HexRCF/CellFinishProofs.lean",
    "conformance/HexRCF/CellQuoteStageProofs.lean",
    "conformance/HexRCF/CellReplay/AssembledKernel.lean",
    "conformance/HexRCF/CellReplay/Assembled.lean",
    "conformance/HexRCF/CellSourceProofs.lean",
    "conformance/HexRCF/DependentQuoteProofs.lean",
    "conformance/HexRCF/DependentScalarProofs.lean",
    "conformance/HexRCF/EnumeratedSource/Proofs.lean",
    "conformance/HexRCF/FrozenSignatureProofs.lean",
    "conformance/HexRCF/MaximalCoefficientsKernel.lean",
    "conformance/HexRCF/NamedConstantProofs.lean",
    "conformance/HexRCF/PublicSignPacketProofs.lean",
    "conformance/HexRCF/QuotientQuoteProofs.lean",
    "conformance/HexRCF/RationalQuoteConformance.lean",
    "conformance/HexRCF/RecursiveScalarProofs.lean",
    "conformance/HexRCF/ReplayBoundaryProofs.lean",
    "conformance/HexRCF/ReplayHelperProofs.lean",
    "conformance/HexRCF/RootContextProofs.lean",
    "conformance/HexRCF/RootHeaderProofs.lean",
    "conformance/HexRCF/RootPrepareProofs.lean",
    "conformance/HexRCF/RootQuoteConformance.lean",
    "conformance/HexRCF/RootTableQuote/Conformance.lean",
    "conformance/HexRCF/RowQuoteProofs.lean",
    "conformance/HexRCF/ScalarQuoteConformance.lean",
    "conformance/HexRCF/SharedQuoteCallbackProofs.lean",
    "conformance/HexRCF/SharedQuoteConformance.lean",
    "conformance/HexRCF/SignPacketProofs.lean",
    "conformance/HexRCF/SourceBuild.lean",
    "conformance/HexRCF/SourceIdentityKernel.lean",
    "conformance/HexRCF/SourceIdentityProofs.lean",
    "conformance/HexRCF/SourceValuationProofs.lean",
    "conformance/HexRCF/TowerCompileProofs.lean",
    "conformance/HexRCF/TowerFinishProofs.lean",
    "conformance/HexRCF/TreeQuoteProofs.lean",
    # Forbidden-dependency audits: `ProofEvidence.projectDependencies` treats a body hidden
    # by a module import as a leaf, so a module driver would pass without checking.
    "conformance/HexRCF/FiniteDefaultProofs.lean",
    "conformance/HexRCF/FiniteFieldCompileProofs.lean",
    "conformance/HexRCF/FiniteFieldProofs.lean",
    "conformance/HexRCF/FiniteSourceProofs.lean",
    "conformance/HexRCF/FrozenReplayProofs.lean",
    "conformance/HexRCF/PolynomialIsolationProofs.lean",
    "conformance/HexRCF/PolynomialTacticProofs.lean",
    "conformance/HexRCF/QueryRingProofs.lean",
    # Audits that kernel-check library theorem bodies and walk their project
    # dependencies, listed before the import-all review.
    "conformance/HexRCF/AlgebraicCellsConformance.lean",
    "conformance/HexRCF/CellCodecProofs.lean",
    "conformance/HexRCF/CellDecisionProofs.lean",
    "conformance/HexRCF/CellDiscoverProofs.lean",
    "conformance/HexRCF/CellExecutionProofs.lean",
    "conformance/HexRCF/GatherCellsConformance.lean",
    # Not yet tried with `import all`: staged quotation controls (and the two files
    # that import them), source-selection and native-sample proof checks, realization.
    "conformance/HexRCF/CellQuoteStages.lean",
    "conformance/HexRCF/CellFinishCases.lean",
    "conformance/HexRCF/RowPacketControls.lean",
    "conformance/HexRCF/SourceSelectionConformance.lean",
    "conformance/HexRCF/SourceSelectionKernel.lean",
    "conformance/HexRCF/SourceSelectionNative.lean",
    "conformance/HexRCF/NativeSampleModelConformance.lean",
    "conformance/HexRCF/Realization.lean",
    # Converting it needs two plain imports, which changes the timed source, so the
    # cactus sweep would have to be re-measured.
    "bench/HexGraphIso/Cactus.lean",
    # Times the `meta` function `quoteTerms` from compiled code, which a module may not call.
    "bench/HexReflect/Bench.lean",
}


def is_source(path: Path) -> bool:
    return (path.suffix == ".lean" and path.name != "lakefile.lean"
            and path.parts[0] not in EXEMPT_ROOTS and path.as_posix() not in EXEMPT_FILES)


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    paths = subprocess.check_output(["git", "ls-files", "-z", "*.lean"], cwd=root)
    sources = [Path(p.decode()) for p in paths.split(b"\0") if p and is_source(Path(p.decode()))]
    offenders = [p for p in sources if first_token((root / p).read_text(encoding="utf-8")) != "module"]
    for path in offenders:
        print(f"{path}: missing module header", file=sys.stderr)
    if offenders:
        print(f"{len(offenders)} non-module Lean sources", file=sys.stderr)
        return 1
    print(f"module headers checked: {len(sources)} Lean sources")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
