from __future__ import annotations

import dataclasses
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_dag import (
    KNOWN_EXCEPTIONS,
    check_adapter_imports,
    check_groebner_imports,
    check_mathlib_free_closure,
    check_tiers,
    header_imports,
    check_sealed_import_all,
    import_roots,
    import_closure_in_library,
    parse_imports,
    main,
    lean_build_roots,
)
from libgraph import (TIER_ALGORITHMIC, TIER_MATHLIB, TIER_TAUCETI,
                      derive_tiers, library_tiers, load_libraries,
                      library_owner_for_path, may_import,
                      reachable_dependencies)


class GroebnerProofImportTest(unittest.TestCase):
    def test_proof_root_is_optional_and_indirect_import_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "HexGroebner").mkdir()
            entry = root / "HexGroebner/Elimination.lean"
            helper = root / "HexGroebner/MatrixState.lean"
            entry.write_text("public import HexGroebner.MatrixState\n")
            for name in ["EliminationProof", "MatrixStateFuel"]:
                with self.subTest(module=name):
                    helper.write_text("")
                    (root / f"HexGroebner/{name}.lean").write_text(
                        "public import HexGroebner.Elimination\n")
                    self.assertEqual(check_groebner_imports(root), [])
                    helper.write_text(f"import all HexGroebner.{name}\n")
                    self.assertEqual(check_groebner_imports(root), [
                        f"HexGroebner executable imports optional proof module HexGroebner.{name}"])

    def test_umbrella_imports_are_checked_independently(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "HexGroebner").mkdir()
            (root / "HexGroebner.lean").write_text("import HexGroebner.Runtime\n")
            (root / "HexGroebner/Runtime.lean").write_text(
                "import HexGroebner.EliminationDispatchProof\n")
            (root / "HexGroebner/EliminationDispatchProof.lean").write_text("")
            self.assertEqual(check_groebner_imports(root), [
                "HexGroebner executable imports optional proof module HexGroebner.EliminationDispatchProof"])


class AdapterOwnershipTest(unittest.TestCase):
    def test_development_adapter_keeps_library_owner(self) -> None:
        libraries = load_libraries()
        self.assertEqual(
            library_owner_for_path(Path("adapters/HexRCF/Extra.lean"), libraries),
            "HexRCF",
        )

    def test_adapter_imports_do_not_expand_base_or_published_closure(self) -> None:
        libraries = load_libraries()
        # No library currently declares adapter_deps; exercise the rule on a copy.
        libraries["HexRCF"] = dataclasses.replace(
            libraries["HexRCF"], adapter_deps=("HexRealAlgebraicTheory", "HexNumberFieldTheory"))
        closure = reachable_dependencies(libraries)
        for dependency in ["HexRealAlgebraicTheory", "HexNumberFieldTheory"]:
            self.assertTrue(may_import("HexRCF", dependency, libraries, closure, adapter=True))
            self.assertFalse(may_import("HexRCF", dependency, libraries, closure))
            self.assertNotIn(dependency, closure["HexRCF"])
        self.assertFalse(may_import("HexPoly", "HexNumberFieldTheory", libraries, closure,
                                    adapter=True))
        self.assertFalse(may_import("HexRCF", "HexGraphIso", libraries, closure, adapter=True))

    def test_adapter_dependencies_must_exist(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "libraries.yml"
            manifest.write_text("libraries:\n  HexCore:\n    deps: []\n"
                                "    adapter_deps: [HexMissing]\n    mathlib: false\n"
                                "    done_through: 0\n    status: active\n")
            with self.assertRaisesRegex(ValueError, "unknown library HexMissing"):
                load_libraries(manifest)


class AdapterImportBoundaryTest(unittest.TestCase):
    def test_library_imports_cannot_reach_adapters(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "adapters/HexCore/Optional.lean": "",
                "HexCore.lean": "public import HexCore.Optional\n",
                "HexCore/Proof.lean": "public meta import HexCore.Optional\n",
                "HexCore/Private.lean": "private import all HexCore.Optional -- hidden facet\n",
                "HexCore/Many.lean": "import HexCore.Safe HexCore.Optional\n",
                "HexOther/Use.lean": "import HexCore.Optional\n",
                "adapters/HexOther/Use.lean": "import HexCore.Optional\n",
                "conformance/HexCore/Use.lean": "import HexCore.Optional\n",
                "HexManual/Use.lean": "import HexCore.Optional\n",
                "HexCore/Safe.lean": "import Mathlib.Basic\n",
            }
            for name, text in sources.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            errors = check_adapter_imports(root, list(map(Path, sources)),
                                           {"HexCore", "HexOther", "HexManual"})
            self.assertEqual(len(errors), 5)
            self.assertTrue(all("development adapter HexCore.Optional" in e for e in errors))
            self.assertFalse(any(e.startswith(("adapters/", "conformance/", "HexManual/"))
                                 for e in errors))


class ExternalProofDependencyTest(unittest.TestCase):
    def test_tau_ceti_requires_a_mathlib_library(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "libraries.yml").write_text(
                "libraries:\n"
                "  HexCore:\n    deps: []\n    mathlib: false\n"
                "    done_through: 0\n    status: active\n"
                "  HexCoreTheory:\n    deps: [HexCore]\n    mathlib: true\n"
                "    tauceti: true\n    done_through: 0\n    status: active\n")
            names = {"HexCore", "HexCoreTheory"} | KNOWN_EXCEPTIONS
            for name in names:
                (root / f"{name}.lean").write_text("")
            (root / "lakefile.lean").write_text(
                "\n".join(f"lean_lib {name} where" for name in sorted(names)))
            (root / "HexCoreTheory.lean").write_text(
                "public import TauCeti.Algebra.Polynomial.Sturm.Infinity\n")
            with patch("check_dag.__file__", str(root / "scripts/check_dag.py")):
                self.assertEqual(main(), 0)
                for dependency in ["TauCeti", "Mathlib"]:
                    with self.subTest(dependency=dependency):
                        (root / "HexCore.lean").write_text(f"public import {dependency}.Basic\n")
                        errors = StringIO()
                        with redirect_stderr(errors):
                            self.assertEqual(main(), 1)
                        self.assertIn(f"imports {dependency} but HexCore is not a mathlib bridge",
                                      errors.getvalue())


class MathlibFreeClosureTest(unittest.TestCase):
    def test_batteries_is_rejected_through_another_library(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "libraries.yml").write_text(
                "libraries:\n"
                "  HexBase:\n    deps: []\n    mathlib: false\n"
                "    done_through: 0\n    status: active\n"
                "  HexTop:\n    deps: [HexBase]\n    mathlib: false\n"
                "    done_through: 0\n    status: active\n"
                "  HexTopTheory:\n    deps: [HexTop]\n    mathlib: true\n"
                "    done_through: 0\n    status: active\n")
            sources = {
                "HexBase.lean": "public import HexBase.Util\n",
                "HexBase/Util.lean": "import Std.Data.HashMap\n",
                "HexTop.lean": "public import HexTop.Main\n",
                "HexTop/Main.lean": "public import HexBase\nimport Lean.Elab\n",
                "HexTopTheory.lean": "public import HexTop\nimport Batteries.Data.List\n",
            }
            for name, text in sources.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            libraries = load_libraries(root / "libraries.yml")
            self.assertEqual(check_mathlib_free_closure(root, libraries), [])
            (root / "HexBase/Util.lean").write_text("public meta import Batteries.Util.Panic\n")
            self.assertEqual(check_mathlib_free_closure(root, libraries), [
                "Mathlib-free HexBase reaches Batteries.Util.Panic: "
                "HexBase.Util -> Batteries.Util.Panic",
                "Mathlib-free HexTop reaches Batteries.Util.Panic: "
                "HexTop.Main -> HexBase -> HexBase.Util -> Batteries.Util.Panic",
            ])
            (root / "HexBase/Util.lean").write_text("")
            (root / "HexTop/Main.lean").write_text("import HexTopTheory\n")
            self.assertEqual(check_mathlib_free_closure(root, libraries), [
                "Mathlib-free HexTop reaches HexTopTheory: "
                "HexTop.Main -> HexTopTheory",
            ])


class HeaderImportsTest(unittest.TestCase):
    def test_header_is_read_as_tokens(self) -> None:
        text = (
            "/- Copyright -/\nmodule\n\n"
            "public import A.B /- reason -/ import all C import/- c -/F\n"
            "public meta import\n  D.E -- trailing\n"
            "/- import Fake.Block /- nested -/ import Fake.Nested -/\n"
            "-- import Fake.Line\n"
            "public section\nimport Not.Header\n")
        self.assertEqual(header_imports(text), ["A.B", "C", "F", "D.E"])


class MathlibFreeCarrierTest(unittest.TestCase):
    def test_native_carrier_follows_its_mathlib_owner(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "libraries.yml").write_text(
                "libraries:\n"
                "  HexRCF:\n    deps: []\n    mathlib: true\n"
                "    done_through: 0\n    status: active\n")
            sources = {
                "HexRCF/Tick.lean": "public import HexRCF.Core\n",
                "HexRCF/Core.lean": "import Std\n",
                "HexRCF/Native/Extra.lean": "",
                "lakefile.lean": ("lean_lib HexRCFNative where\n  roots := #[`HexRCF.Tick]\n"
                                  "  globs := #[.submodules -- native modules\n    `HexRCF.Native]\n"),
            }
            for name, text in sources.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            libraries = load_libraries(root / "libraries.yml")
            self.assertEqual(check_mathlib_free_closure(root, libraries), [])
            (root / "HexRCF/Native/Extra.lean").write_text("import Batteries.Data.List\n")
            (root / "HexRCF/Core.lean").write_text("import Std\nimport Batteries.Util.Panic\n")
            self.assertEqual(check_mathlib_free_closure(root, libraries), [
                "Mathlib-free HexRCFNative reaches Batteries.Data.List: "
                "HexRCF.Native.Extra -> Batteries.Data.List",
                "Mathlib-free HexRCFNative reaches Batteries.Util.Panic: "
                "HexRCF.Tick -> HexRCF.Core -> Batteries.Util.Panic",
            ])


class MetaImportTest(unittest.TestCase):
    def test_meta_imports_are_edges(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "HexOwner.lean"
            path.write_text(
                "public meta import HexDependency.Tactic\n"
                "meta import HexDependency.Runtime\n",
                encoding="utf-8",
            )

            self.assertEqual(
                parse_imports(path),
                ["HexDependency.Tactic", "HexDependency.Runtime"],
            )
            self.assertEqual(
                import_roots("public meta import HexDependency.Tactic"),
                ["HexDependency"],
            )
            self.assertEqual(
                import_roots("meta import HexDependency.Runtime"),
                ["HexDependency"],
            )
            self.assertEqual(
                import_roots("meta public import HexDependency.Invalid"), []
            )


class ImportAllClosureTest(unittest.TestCase):
    def test_optional_library_entries_are_explicit_roots(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            lakefile = Path(directory) / "lakefile.lean"
            lakefile.write_text(
                "lean_lib HexCore where\n"
                "  roots := #[`HexCore,\n    `HexCore.Optional]\n"
                "  globs := #[.submodules `HexCore]\n"
                "lean_exe smoke where\n  root := `Smoke\n")
            self.assertEqual(lean_build_roots(lakefile),
                             {"HexCore", "HexCore.Optional", "Smoke"})

    def test_private_facets_are_build_dependencies(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "HexCore").mkdir()
            (root / "HexCore.lean").write_text("public import HexCore.Entry\n")
            (root / "HexCore/Entry.lean").write_text(
                "import all HexCore.Proof\nprivate import all HexCore.Helper -- private facet\n")
            (root / "HexCore/Proof.lean").write_text("meta import all HexCore.Meta\n")
            (root / "HexCore/Helper.lean").write_text("")
            (root / "HexCore/Meta.lean").write_text("")
            self.assertEqual(import_closure_in_library(root, "HexCore", "HexCore"),
                             {"HexCore", "HexCore.Entry", "HexCore.Proof",
                              "HexCore.Helper", "HexCore.Meta"})


class SealedImportAllTest(unittest.TestCase):
    def test_number_field_model_uses_public_imports(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = Path("HexRealCoefficients/NumberField.lean")
            full_path = root / path
            full_path.parent.mkdir(parents=True)
            module = "HexRealClosureTheory.NumberFieldTower"
            full_path.write_text(f"public import {module}\n", encoding="utf-8")
            self.assertEqual(check_sealed_import_all(root, [path]), [])
            full_path.write_text(f"import all {module}\n", encoding="utf-8")
            self.assertEqual(check_sealed_import_all(root, [path]), [
                f"{path}:1 uses `import all {module}` outside its exact "
                "trusted-internals allowlist"
            ])

    def test_matrix_state_proof_exceptions_are_exact(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            allowed = [
                Path("HexGroebner/MatrixStateProof.lean"),
                Path("HexGroebner/MatrixStateFuel.lean"),
                Path("HexGroebner/MatrixStateSchedule.lean"),
                Path("HexGroebner/EliminationOutcome.lean"),
                Path("HexGroebner/EliminationWorkProof.lean"),
                Path("HexGroebner/EliminationValidationProof.lean"),
                Path("HexGroebner/EliminationPhaseProof.lean"),
                Path("HexGroebner/EliminationGatherStep.lean"),
                Path("HexGroebner/EliminationGatherProof.lean"),
                Path("HexGroebner/EliminationScanStep.lean"),
                Path("HexGroebner/EliminationScanLoop.lean"),
                Path("HexGroebner/EliminationOrderProof.lean"),
                Path("HexGroebner/EliminationInputProof.lean"),
                Path("HexGroebner/EliminationInvariant.lean"),
                Path("HexGroebner/EliminationProof.lean"),
                Path("conformance/HexGroebner/MatrixStateReplay.lean"),
                Path("HexGroebnerTheory/Refines/MatrixStep.lean"),
            ]
            denied = [
                Path("HexGroebner/OtherProof.lean"),
                Path("HexGroebnerTheory/Refines/Other.lean"),
                Path("adapters/HexGroebner/MatrixStateProof.lean"),
                Path("conformance/Other/MatrixStateReplay.lean"),
            ]
            for path in allowed + denied:
                full_path = root / path
                full_path.parent.mkdir(parents=True, exist_ok=True)
                full_path.write_text("import all HexGroebner.MatrixState\n", encoding="utf-8")
            self.assertEqual(check_sealed_import_all(root, allowed + denied), [
                f"{path}:1 uses `import all HexGroebner.MatrixState` outside its exact "
                "trusted-internals allowlist" for path in denied
            ])

    def test_final_exception_is_exact(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            allowed = [
                Path("HexGroebnerTheory/Refines/Driver.lean"),
                Path("HexGroebnerTheory/Refines/Driver/Candidate.lean"),
            ]
            denied = [
                Path("HexGroebnerTheory/Refines/Round.lean"),
                Path("HexGroebnerTheory/Refines/Driver/Trace.lean"),
                Path("HexGroebner/Driver.lean"),
            ]
            for path in [*allowed, *denied]:
                full_path = root / path
                full_path.parent.mkdir(parents=True, exist_ok=True)
                full_path.write_text(
                    "import all HexGroebnerTheory.Refines.Final\n", encoding="utf-8")
            self.assertEqual(check_sealed_import_all(root, [*allowed, *denied]), [
                f"{path}:1 uses `import all HexGroebnerTheory.Refines.Final` outside its "
                "exact trusted-internals allowlist" for path in denied
            ])

    def test_sturm_basic_is_sealed(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            paths = [
                Path("conformance/KernelReplay/Assemble.lean"),
                Path("HexSturmTheory/Other.lean"),
            ]
            for path in paths:
                full_path = root / path
                full_path.parent.mkdir(parents=True, exist_ok=True)
                full_path.write_text("import all HexSturm.Basic\n", encoding="utf-8")
            self.assertEqual(check_sealed_import_all(root, paths), [
                f"{path}:1 uses `import all HexSturm.Basic` outside its exact "
                "trusted-internals allowlist" for path in paths
            ])

    def test_ownerless_roots_are_checked(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cases = [
                (Path("conformance/HexInterval/BypassExecutable.lean"),
                    "HexInterval.Executable"),
                (Path("bench/HexInterval/BypassExecutable.lean"),
                    "HexInterval.Executable"),
                (Path("conformance/HexInterval/BypassRuntime.lean"),
                    "HexInterval.Runtime"),
                (Path("bench/HexInterval/BypassRuntime.lean"),
                    "HexInterval.Runtime"),
                (Path("conformance/HexInterval/BypassRuntimeController.lean"),
                    "HexInterval.RuntimeController"),
                (Path("bench/HexInterval/BypassRuntimeController.lean"),
                    "HexInterval.RuntimeController"),
                (Path("conformance/HexInterval/Bypass.lean"), "HexInterval.Search"),
                (Path("bench/HexInterval/Bypass.lean"), "HexInterval.Search"),
                (Path("conformance/HexIntervalTheory/Bypass.lean"),
                    "HexIntervalTheory.Proof"),
                (Path("bench/HexIntervalTheory/Bypass.lean"),
                    "HexIntervalTheory.Proof"),
                (Path("conformance/HexIntervalTheory/BypassRuntimeProof.lean"),
                    "HexIntervalTheory.RuntimeProof"),
                (Path("bench/HexIntervalTheory/BypassRuntimeProof.lean"),
                    "HexIntervalTheory.RuntimeProof"),
                (Path("conformance/HexIntervalTheory/BypassRuntimeTerminal.lean"),
                    "HexIntervalTheory.RuntimeTerminal"),
                (Path("bench/HexIntervalTheory/BypassRuntimeTerminal.lean"),
                    "HexIntervalTheory.RuntimeTerminal"),
            ]
            files = [path for path, _ in cases]
            for path, module in cases:
                full_path = root / path
                full_path.parent.mkdir(parents=True, exist_ok=True)
                full_path.write_text(f"import all {module}\n", encoding="utf-8")

            self.assertEqual(
                check_sealed_import_all(root, files),
                [
                    "conformance/HexInterval/BypassExecutable.lean:1 uses `import all "
                    "HexInterval.Executable` outside its exact trusted-internals allowlist",
                    "bench/HexInterval/BypassExecutable.lean:1 uses `import all "
                    "HexInterval.Executable` outside its exact trusted-internals allowlist",
                    "conformance/HexInterval/BypassRuntime.lean:1 uses `import all "
                    "HexInterval.Runtime` outside its exact trusted-internals allowlist",
                    "bench/HexInterval/BypassRuntime.lean:1 uses `import all "
                    "HexInterval.Runtime` outside its exact trusted-internals allowlist",
                    "conformance/HexInterval/BypassRuntimeController.lean:1 uses `import all "
                    "HexInterval.RuntimeController` outside its exact trusted-internals "
                    "allowlist",
                    "bench/HexInterval/BypassRuntimeController.lean:1 uses `import all "
                    "HexInterval.RuntimeController` outside its exact trusted-internals "
                    "allowlist",
                    "conformance/HexInterval/Bypass.lean:1 uses `import all "
                    "HexInterval.Search` outside its exact trusted-internals allowlist",
                    "bench/HexInterval/Bypass.lean:1 uses `import all "
                    "HexInterval.Search` outside its exact trusted-internals allowlist",
                    "conformance/HexIntervalTheory/Bypass.lean:1 uses `import all "
                    "HexIntervalTheory.Proof` outside its exact trusted-internals allowlist",
                    "bench/HexIntervalTheory/Bypass.lean:1 uses `import all "
                    "HexIntervalTheory.Proof` outside its exact trusted-internals allowlist",
                    "conformance/HexIntervalTheory/BypassRuntimeProof.lean:1 uses "
                    "`import all HexIntervalTheory.RuntimeProof` outside its exact "
                    "trusted-internals allowlist",
                    "bench/HexIntervalTheory/BypassRuntimeProof.lean:1 uses "
                    "`import all HexIntervalTheory.RuntimeProof` outside its exact "
                    "trusted-internals allowlist",
                    "conformance/HexIntervalTheory/BypassRuntimeTerminal.lean:1 uses "
                    "`import all HexIntervalTheory.RuntimeTerminal` outside its exact "
                    "trusted-internals allowlist",
                    "bench/HexIntervalTheory/BypassRuntimeTerminal.lean:1 uses "
                    "`import all HexIntervalTheory.RuntimeTerminal` outside its exact "
                    "trusted-internals allowlist",
                ],
            )


class RemovedLibraryFieldTest(unittest.TestCase):
    def test_phase4_block_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "libraries.yml"
            path.write_text(
                "libraries:\n"
                "  HexFoo:\n"
                "    deps: []\n"
                "    mathlib: false\n"
                "    done_through: 4\n"
                "    status: active\n"
                "    phase4:\n"
                "      comparators:\n"
                "        - tool: FLINT\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "HexFoo has removed field 'phase4'"):
                load_libraries(path)


class ReleaseTierTest(unittest.TestCase):
    LIBRARIES = {
        "HexBase": ("[]", "false", None),
        "HexAlgo": ("[HexBase]", "false", None),
        "HexBaseTheory": ("[HexBase]", "true", None),
        "HexGeom": ("[HexBaseTheory]", "true", "true"),
        "HexGeomUser": ("[HexGeom]", "true", "true"),
    }

    def write(self, root: Path, overrides: dict[str, tuple] | None = None) -> None:
        entries = dict(self.LIBRARIES, **(overrides or {}))
        text = "libraries:\n"
        for name, (deps, mathlib, tauceti) in entries.items():
            text += f"  {name}:\n    deps: {deps}\n    mathlib: {mathlib}\n"
            if tauceti is not None:
                text += f"    tauceti: {tauceti}\n"
            text += "    done_through: 0\n    status: active\n"
        (root / "libraries.yml").write_text(text)
        for name in entries:
            (root / f"{name}.lean").write_text("")
        (root / "HexGeom").mkdir(exist_ok=True)
        (root / "HexGeom/Lazard.lean").write_text(
            "module\n\npublic import TauCeti.Geometry.RealAlgebraic\n")

    def errors(self, root: Path) -> list[str]:
        libraries = load_libraries(root / "libraries.yml")
        files = sorted(path.relative_to(root) for path in root.rglob("*.lean"))
        return check_tiers(root, files, libraries, reachable_dependencies(libraries))

    def test_declared_tiers_match_the_derivation(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root)
            self.assertEqual(self.errors(root), [])
            libraries = load_libraries(root / "libraries.yml")
            self.assertEqual(library_tiers(libraries), {
                "HexBase": TIER_ALGORITHMIC,
                "HexAlgo": TIER_ALGORITHMIC,
                "HexBaseTheory": TIER_MATHLIB,
                "HexGeom": TIER_TAUCETI,
                "HexGeomUser": TIER_TAUCETI,
            })
            self.assertEqual(
                derive_tiers(libraries, {"HexGeom"}), library_tiers(libraries))

    def test_algorithmic_library_depends_only_on_algorithmic_libraries(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root, {"HexAlgo": ("[HexBase, HexBaseTheory]", "false", None)})
            self.assertEqual(self.errors(root), [
                "algorithmic HexAlgo depends on HexBaseTheory (mathlib tier); "
                "algorithmic libraries depend only on algorithmic libraries",
            ])

    def test_mathlib_tier_library_never_imports_tau_ceti(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root)
            (root / "HexBaseTheory.lean").write_text(
                "import Mathlib.Order.Basic\n"
                "public import TauCeti.ModelTheory.Order -- reason\n"
                "public import TauCeti.ModelTheory.Algebra\n")
            self.assertEqual(self.errors(root), [
                "HexBaseTheory.lean:2 and 1 more imports TauCeti but HexBaseTheory "
                "is in the mathlib tier; only tauceti: true libraries may import TauCeti",
            ])

    def test_dependents_of_a_tau_ceti_library_join_its_tier(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root, {"HexGeomUser": ("[HexGeom]", "true", None)})
            self.assertEqual(self.errors(root), [
                "HexGeomUser depends on tauceti-tier HexGeom but is in the "
                "mathlib tier; declare tauceti: true",
            ])

    def test_stale_tau_ceti_flag_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root, {"HexBaseTheory": ("[HexBase]", "true", "true")})
            self.assertEqual(self.errors(root), [
                "HexBaseTheory has tauceti: true but neither it nor any dependency "
                "imports TauCeti; drop the flag to move it to the mathlib tier",
            ])

    def test_tau_ceti_flag_requires_mathlib(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.write(root, {"HexAlgo": ("[HexBase]", "false", "true")})
            with self.assertRaisesRegex(ValueError, "HexAlgo has tauceti: true but mathlib: false"):
                load_libraries(root / "libraries.yml")

    def test_repository_tiers(self) -> None:
        libraries = load_libraries()
        tiers = library_tiers(libraries)
        self.assertEqual(set(tiers.values()),
                         {TIER_ALGORITHMIC, TIER_MATHLIB, TIER_TAUCETI})
        self.assertEqual(tiers["HexPermGroup"], TIER_ALGORITHMIC)
        self.assertEqual(tiers["HexPermGroupTheory"], TIER_MATHLIB)
        self.assertEqual(tiers["HexRCF"], TIER_TAUCETI)


if __name__ == "__main__":
    unittest.main()
