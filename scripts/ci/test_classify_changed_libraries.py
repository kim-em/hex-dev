from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from classify_changed_libraries import classify_paths, load_oracle_owners, write_github_output


ORACLE_OWNERS = {
    "scripts/oracle/roots_flint.py": {"HexRoots"},
    "scripts/oracle/matrix_flint.py": {"HexBareiss", "HexDeterminant"},
}


class ClassifyChangedLibrariesTests(unittest.TestCase):
    def classify(self, *paths: str):
        return classify_paths(list(paths), oracle_owners=ORACLE_OWNERS)

    def test_library_source_selects_only_owner(self) -> None:
        result = self.classify("HexRoots/Basic.lean")
        self.assertFalse(result.all_libraries)
        self.assertEqual(result.libraries, ("HexRoots",))

    def test_auxiliary_roots_select_owner(self) -> None:
        for path in (
            "bench/HexRoots/Bench.lean",
            "conformance/HexRoots/Conformance.lean",
            "conformance-fixtures/HexRoots/roots.jsonl",
        ):
            with self.subTest(path=path):
                result = self.classify(path)
                self.assertFalse(result.all_libraries)
                self.assertEqual(result.libraries, ("HexRoots",))

    def test_oracle_script_selects_every_tuple_owner(self) -> None:
        result = self.classify("scripts/oracle/matrix_flint.py")
        self.assertFalse(result.all_libraries)
        self.assertEqual(set(result.libraries), {"HexBareiss", "HexDeterminant"})

    def test_common_oracle_selects_all(self) -> None:
        result = self.classify("scripts/oracle/common.py")
        self.assertTrue(result.all_libraries)
        self.assertEqual(result.library_filter, "")

    def test_exact_roots_helper_selects_all(self) -> None:
        result = self.classify("scripts/oracle/exact_roots.py")
        self.assertTrue(result.all_libraries)
        self.assertEqual(result.library_filter, "")

    def test_qqbar_wrapper_selects_all(self) -> None:
        result = self.classify("scripts/oracle/real_algebraic_qqbar.py")
        self.assertTrue(result.all_libraries)
        self.assertEqual(result.library_filter, "")

    def test_shared_paths_select_all(self) -> None:
        for path in (
            "Hex/Json.lean",
            "scripts/ci/run_oracles.sh",
            "lakefile.lean",
            ".github/workflows/ci.yml",
        ):
            with self.subTest(path=path):
                self.assertTrue(self.classify(path).all_libraries)

    def test_no_dependents_are_added(self) -> None:
        result = self.classify("HexPoly/Basic.lean")
        self.assertEqual(result.libraries, ("HexPoly",))

    def test_ordered_fn_selects_infinitesimal_fixtures(self) -> None:
        result = self.classify("HexOrderedFn/Infinitesimal.lean")
        self.assertFalse(result.all_libraries)
        self.assertEqual(set(result.libraries), {"HexOrderedFn", "HexSignDet", "HexRealClosure"})

    def test_documentation_does_not_widen_mixed_change(self) -> None:
        result = self.classify("HexRoots/Basic.lean", "SPEC/testing.md", "HexPoly/README.md")
        self.assertEqual(result.libraries, ("HexRoots",))

    def test_manual_changes_skip_computational_checks(self) -> None:
        for path in (
            "HexManual.lean",
            "HexManual/Chapters/HexPermGroup.lean",
            "HexManual/Chapters/NewChapter.lean",
        ):
            with self.subTest(path=path):
                result = self.classify(path, "SPEC/testing.md", "HexRoots/README.md")
                self.assertTrue(result.manual_only)
                self.assertFalse(result.all_libraries)
                self.assertEqual(result.libraries, ())
                # An empty filter normally means all libraries, so the workflow
                # must also receive the explicit manual-only guard.
                with tempfile.TemporaryDirectory() as directory:
                    output = Path(directory) / "output"
                    write_github_output(output, result)
                    self.assertEqual(
                        output.read_text(), "library_filter=\noracle_filter=\nmanual_only=true\n"
                    )

    def test_manual_does_not_widen_mixed_change(self) -> None:
        for paths in (
            ("HexRoots/Basic.lean", "HexManual/Chapters/HexPermGroup.lean"),
            ("HexManual.lean", "HexRoots/Basic.lean"),
        ):
            with self.subTest(paths=paths):
                result = self.classify(*paths)
                self.assertFalse(result.manual_only)
                self.assertEqual(result.library_filter, "HexRoots")

    def test_manual_does_not_hide_unknown_or_shared_changes(self) -> None:
        for path in ("scripts/libgraph.py", "lakefile.lean", ".github/workflows/ci.yml"):
            with self.subTest(path=path):
                result = self.classify("HexManual.lean", path)
                self.assertFalse(result.manual_only)
                self.assertTrue(result.all_libraries)

    def test_empty_diff_still_runs_all_checks(self) -> None:
        result = self.classify()
        self.assertFalse(result.manual_only)
        self.assertTrue(result.all_libraries)

    def test_conway_spec_is_documentation(self) -> None:
        result = self.classify("HexManual.lean", "HexConway/SPEC/hex-conway.md")
        self.assertTrue(result.manual_only)

    def test_single_library_ci_script_selects_owner(self) -> None:
        for path, owner in (
            ("scripts/ci/check_groebner_matrix.py", "HexGroebner"),
            ("scripts/ci/check_groebner_rows.sh", "HexGroebner"),
            ("scripts/ci/check_ecpp_pari.py", "HexECPP"),
            ("scripts/ci/check_primality_factor_replay.py", "HexPrimality"),
            ("scripts/bench/groebner_cactus.py", "HexGroebner"),
            ("scripts/bench/test_sign_det_joint.py", "HexSignDet"),
        ):
            with self.subTest(path=path):
                result = self.classify(path)
                self.assertFalse(result.all_libraries)
                self.assertEqual(result.libraries, (owner,))

    def test_shared_ci_and_bench_scripts_select_all(self) -> None:
        for path in (
            "scripts/ci/check_bench_records.py",
            "scripts/ci/check_no_mathlib_rebuild.sh",
            "scripts/ci/classify_changed_libraries.py",
            "scripts/ci/test_check_bench_records.py",
            "scripts/bench/neutral.py",
            "scripts/bench/sweep_freshness.py",
        ):
            with self.subTest(path=path):
                self.assertTrue(self.classify(path).all_libraries)

    def test_oracle_filter_adds_downstream_dependents(self) -> None:
        result = self.classify("HexGroebner/F4.lean")
        self.assertEqual(result.library_filter, "HexGroebner")
        oracle = result.oracle_filter.split()
        self.assertIn("HexGroebner", oracle)
        self.assertIn("HexGroebnerTheory", oracle)
        self.assertNotIn("HexPoly", oracle)
        upstream = self.classify("HexPoly/Basic.lean").oracle_filter.split()
        self.assertIn("HexRoots", upstream)
        self.assertIn("HexBerlekampZassenhaus", upstream)

    def test_oracle_filter_follows_conformance_driver_imports(self) -> None:
        # The HexSignDet common-field emitter imports HexRealAlgebraic, which
        # HexSignDet itself does not depend on.
        oracle = self.classify("HexRoots/Basic.lean").oracle_filter.split()
        self.assertIn("HexSignDet", oracle)
        # Top-level helpers count too: HexSparsePolyFixtures imports HexModArith.
        oracle = self.classify("HexModArith/Basic.lean").oracle_filter.split()
        self.assertIn("HexSparsePoly", oracle)

    def test_full_suite_has_empty_oracle_filter(self) -> None:
        self.assertEqual(self.classify("lakefile.lean").oracle_filter, "")

    def test_unclassified_path_widens_mixed_change(self) -> None:
        result = self.classify("HexRoots/Basic.lean", "scripts/libgraph.py")
        self.assertTrue(result.all_libraries)

    def test_hex_graph_is_owned_by_graph_iso(self) -> None:
        result = self.classify("HexGraph/Basic.lean")
        self.assertEqual(result.libraries, ("HexGraphIso",))

    def test_oracle_alias_selects_owner(self) -> None:
        result = self.classify("scripts/oracle/bz_trace_gate.py")
        self.assertEqual(result.libraries, ("HexBerlekampZassenhaus",))

    def test_auxiliary_suffix_uses_longest_owner(self) -> None:
        result = self.classify("conformance/HexPrimalityTheoryConformance/Test.lean")
        self.assertEqual(result.libraries, ("HexPrimalityTheory",))

    def test_live_oracle_registry_uses_library_owners(self) -> None:
        owners = load_oracle_owners()
        self.assertEqual(owners["scripts/oracle/roots_flint.py"], {"HexRoots"})
        self.assertEqual(
            owners["scripts/oracle/matrix_carriers.py"],
            {"HexBareiss", "HexDeterminant", "HexCharPoly", "HexDet", "HexGenericRank", "HexPolyDet"},
        )


if __name__ == "__main__":
    unittest.main()
