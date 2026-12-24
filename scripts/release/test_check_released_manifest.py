#!/usr/bin/env python3
"""Tests for release-manifest Phase-7 admission and rollback."""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path
from types import SimpleNamespace

from scripts.release.check_released_manifest import (
    check_build_settings,
    check_precompile_justified,
    check_ci_workflows,
    check_keep_paths,
    check_library_only,
    check_phase_admission,
    monorepo_dependency_links,
    parse_sync_baseline,
    published_import_closure_violations,
    published_repositories,
)


class MonorepoDependencyLinkTests(unittest.TestCase):
    released = {"HexExample": "leanprover/hex-example"}

    def test_released_dependency_tree_link_is_reported(self) -> None:
        text = "[`hex-example`](https://github.com/kim-em/hex-dev/tree/main/HexExample)"
        self.assertEqual(
            monorepo_dependency_links(text, self.released),
            ["https://github.com/kim-em/hex-dev/tree/main/HexExample "
             "(use https://github.com/leanprover/hex-example)"])

    def test_mirror_link_and_unreleased_library_pass(self) -> None:
        text = ("[`hex-example`](https://github.com/leanprover/hex-example) and "
                "[`hex-draft`](https://github.com/kim-em/hex-dev/tree/main/HexDraft), developed in "
                "[`hex-dev`](https://github.com/kim-em/hex-dev)")
        self.assertEqual(monorepo_dependency_links(text, self.released), [])

    def test_longer_library_name_is_not_a_prefix_match(self) -> None:
        text = "https://github.com/kim-em/hex-dev/tree/main/HexExampleTheory)"
        self.assertEqual(monorepo_dependency_links(text, self.released), [])


class LibraryOnlyTests(unittest.TestCase):
    def test_library_entry_is_accepted(self) -> None:
        check_library_only({"repo": "leanprover/hex-example", "lib": "HexExample"})

    def test_bench_and_oracle_fields_are_rejected(self) -> None:
        for field, value in (("bench", True), ("conformance", True),
                             ("fixtures", ["HexExample"]), ("oracles", ["e.py"])):
            with self.subTest(field=field):
                with self.assertRaisesRegex(ValueError, "stay in hex-dev"):
                    check_library_only(
                        {"repo": "leanprover/hex-example", field: value}
                    )

    def test_remove_paths_is_retired(self) -> None:
        with self.assertRaisesRegex(ValueError, "remove_paths is retired"):
            check_library_only(
                {"repo": "leanprover/hex-example", "remove_paths": ["bench"]}
            )


class KeepPathsTests(unittest.TestCase):
    def test_mirror_local_file_is_accepted(self) -> None:
        check_keep_paths(
            {"repo": "leanprover/hex-test-kit", "keep_paths": ["HexTestKit.lean"]}
        )

    def test_unpublished_trees_are_rejected(self) -> None:
        for path in ("bench", "conformance/HexExample",
                     "conformance-fixtures", "scripts/oracle/example.py",
                     "reports/hex-example-performance.md",
                     "reports/figures/hex-example.svg",
                     ".claude/CLAUDE.md", ".github/workflows/bench.yml"):
            with self.subTest(path=path):
                with self.assertRaisesRegex(ValueError, "stay in hex-dev"):
                    check_keep_paths(
                        {"repo": "leanprover/hex-example", "keep_paths": [path]}
                    )

    def test_skeleton_paths_are_rejected_as_redundant(self) -> None:
        for path in ("LICENSE", "lean-toolchain"):
            with self.subTest(path=path):
                with self.assertRaisesRegex(ValueError, "unmanaged skeleton"):
                    check_keep_paths(
                        {"repo": "leanprover/hex-example", "keep_paths": [path]}
                    )


class BuildSettingTests(unittest.TestCase):
    """The mirror's build settings are derived from lakefile.lean, not declared."""

    def test_a_released_library_is_accepted(self) -> None:
        check_build_settings({"repo": "leanprover/hex-lll", "lib": "HexLLL"})

    def test_a_declared_precompile_flag_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "drop the key"):
            check_build_settings({
                "repo": "leanprover/hex-lll",
                "lib": "HexLLL",
                "precompile_modules": True,
            })

    def test_a_library_absent_from_the_lakefile_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "declares no lean_lib HexGone"):
            check_build_settings({"repo": "leanprover/hex-gone", "lib": "HexGone"})


class PrecompileJustificationTests(unittest.TestCase):
    """A published precompileModules needs an extern or a cited measurement."""

    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        (self.root / "lakefile.lean").write_text(
            "lean_lib HexFoo where\n  precompileModules := true\n\nlean_lib HexBar\n",
            encoding="utf-8")
        (self.root / "HexFoo" / "SPEC").mkdir(parents=True)
        self.source = self.root / "HexFoo" / "Basic.lean"
        self.source.write_text("def f : Nat := 1\n", encoding="utf-8")
        self.spec = self.root / "HexFoo" / "SPEC" / "hex-foo.md"
        self.spec.write_text("# hex-foo\n", encoding="utf-8")

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def check(self, lib: str = "HexFoo") -> None:
        check_precompile_justified({"repo": "leanprover/hex-foo", "lib": lib},
                                   self.root)

    def test_an_unflagged_library_needs_nothing(self) -> None:
        self.check("HexBar")

    def test_an_undocumented_flag_is_rejected(self) -> None:
        self.source.write_text('@[extern "f"] def f : Nat := 1\n', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "does not say why"):
            self.check()

    def test_a_conditional_flag_still_needs_justification(self) -> None:
        (self.root / "lakefile.lean").write_text(
            'lean_lib HexFoo where\n'
            '  precompileModules := get_config? native != some "false"\n')
        with self.assertRaisesRegex(ValueError, "does not say why"):
            self.check()

    def test_a_documented_extern_flag_is_accepted(self) -> None:
        self.source.write_text('@[expose, extern "f"] def f : Nat := 1\n',
                               encoding="utf-8")
        self.spec.write_text("It sets `precompileModules` for `f`.\n",
                             encoding="utf-8")
        self.check()

    def test_a_speed_flag_must_cite_a_measurement(self) -> None:
        self.spec.write_text("It sets `precompileModules` for speed.\n",
                             encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "must cite the measurement"):
            self.check()
        self.spec.write_text("It sets `precompileModules`; see\n"
                             "reports/hex-foo-precompile.md.\n", encoding="utf-8")
        self.check()


class Phase7AdmissionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.repo = Path(self.temporary.name)
        self.git_env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
        }
        self._git("init", "-q")
        (self.repo / "synced.json").write_text(
            json.dumps({"hex-example": "a" * 40}), encoding="utf-8"
        )
        self._git("add", "synced.json")
        self._git(
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "baseline",
        )
        self._git(
            "update-ref", "refs/remotes/origin/release-sync-baseline", "HEAD"
        )

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def _git(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["git", "-C", str(self.repo), *args],
            check=True,
            capture_output=True,
            text=True,
            env=self.git_env,
        )

    @staticmethod
    def entry() -> dict:
        return {"repo": "leanprover/hex-example", "lib": "HexExample"}

    def test_live_baseline_records_published_repository(self) -> None:
        self.assertEqual(published_repositories(self.repo), {"hex-example"})

    def test_published_repository_may_roll_back(self) -> None:
        check_phase_admission(
            [self.entry()],
            {"HexExample": SimpleNamespace(done_through=3)},
            {"hex-example"},
        )

    def test_unpublished_repository_cannot_enter_below_phase7(self) -> None:
        with self.assertRaisesRegex(ValueError, "new released.yml entry requires"):
            check_phase_admission(
                [self.entry()],
                {"HexExample": SimpleNamespace(done_through=3)},
                set(),
            )

    def test_unpublished_repository_may_enter_at_phase7(self) -> None:
        check_phase_admission(
            [self.entry()],
            {"HexExample": SimpleNamespace(done_through=7)},
            set(),
        )

    def test_malformed_baseline_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "malformed baseline entry"):
            parse_sync_baseline('{"hex-example": "short"}', "test baseline")


class ReleasedCiTests(unittest.TestCase):
    @staticmethod
    def workflow() -> str:
        from scripts.release.sync_released import released_ci_workflows

        return released_ci_workflows()["hex-basic"]

    def test_explicit_external_dependency_cache_is_checked(self) -> None:
        from scripts.release.sync_released import released_ci_workflows
        workflow = released_ci_workflows()["hex-ecpp-theory"]
        self.check(workflow, dependency_caches=["TauCeti"])
        with self.assertRaisesRegex(ValueError, "cache paths differ"):
            self.check(workflow)
        with self.assertRaisesRegex(ValueError, "unique package names"):
            self.check(workflow, dependency_caches=["TauCeti", "TauCeti"])
        with self.assertRaisesRegex(ValueError, "unlocked package"):
            self.check(workflow, dependency_caches=["missing"])

        for package in ("mathlib", "batteries"):
            with self.subTest(package=package), self.assertRaisesRegex(
                ValueError, "upstream cache"
            ):
                self.check(workflow, dependency_caches=[package])

    def check(self, workflow: str, **entry_fields) -> None:
        entries = [{"repo": "leanprover/hex-example", **entry_fields}]
        with patch(
            "scripts.release.check_released_manifest.released_ci_workflows",
            return_value={"hex-example": workflow},
        ):
            check_ci_workflows(entries)

    def test_workflow_set_must_match_manifest(self) -> None:
        entries = [{"repo": "leanprover/hex-example"}]
        with (
            patch(
                "scripts.release.check_released_manifest.released_ci_workflows",
                return_value={"hex-other": "name: CI\n"},
            ),
            self.assertRaisesRegex(ValueError, "differs from the release manifest"),
        ):
            check_ci_workflows(entries)

    def test_complete_workflow_is_accepted(self) -> None:
        self.check(self.workflow())

    def test_declared_test_modules_must_be_built(self) -> None:
        workflow = self.workflow().replace(
            "run: lake build", "run: lake build HexExample", 1
        )
        fields = {"lib": "HexExample", "test_modules": ["HexExample.Check"]}
        with self.assertRaisesRegex(ValueError, "explicitly build HexExampleTests"):
            self.check(workflow, **fields)
        self.check(workflow.replace("lake build HexExample",
                                    "lake build HexExample HexExampleTests"), **fields)

    def test_comment_and_similar_target_do_not_build_tests(self) -> None:
        workflow = self.workflow().replace(
            "run: lake build",
            "run: |\n            # lake build HexExampleTests\n"
            "            lake build HexExampleTestsExtra", 1
        )
        with self.assertRaisesRegex(ValueError, "explicitly build HexExampleTests"):
            self.check(workflow, lib="HexExample", test_modules=["HexExample.Check"])

    def test_restore_and_save_paths_must_match(self) -> None:
        workflow = self.workflow()
        marker = "            .lake/packages/Hex*/.lake/build\n"
        head, tail = workflow.rsplit(marker, 1)
        with self.assertRaisesRegex(ValueError, "run-unique save key"):
            self.check(
                head + "            .lake/packages/HexOther/.lake/build\n" + tail
            )

    def test_restore_prefix_must_match_unique_key(self) -> None:
        workflow = self.workflow().replace(
            "restore-keys: |\n            lake-build-",
            "restore-keys: |\n            wrong-build-",
            1,
        )
        with self.assertRaisesRegex(ValueError, "run-unique save key"):
            self.check(workflow)

    def test_main_run_must_not_be_cancelled(self) -> None:
        workflow = self.workflow().replace(
            "cancel-in-progress: ${{ github.ref != 'refs/heads/main' }}",
            "cancel-in-progress: true",
            1,
        )
        with self.assertRaisesRegex(ValueError, "terminal cache save"):
            self.check(workflow)

    def test_main_push_trigger_is_required(self) -> None:
        workflow = self.workflow().replace("branches: [main]", "branches: [dev]", 1)
        with self.assertRaisesRegex(ValueError, "main pushes"):
            self.check(workflow)


if __name__ == "__main__":
    unittest.main()


class MathlibOnlyRowTests(unittest.TestCase):
    """A Mathlib-facing library with no computational half takes the Theory column."""

    def test_theory_only_entry_links_in_the_theory_column(self) -> None:
        from scripts.release import aggregate_readme

        manifest = {
            "repos": [
                {"repo": "leanprover/hex-foo", "lib": "HexFoo", "component": "Foo", "pins": []},
                {"repo": "leanprover/hex-foo-theory", "lib": "HexFooTheory", "pins": ["hex-foo"]},
                {
                    "repo": "leanprover/hex-tac",
                    "lib": "HexTac",
                    "component": "A tactic",
                    "theory_only": True,
                    "pins": [],
                },
                {"repo": "leanprover/hex", "pins_only": True, "pins": ["hex-foo", "hex-foo-theory", "hex-tac"]},
            ]
        }
        table = aggregate_readme.render_table(manifest)
        self.assertIn(
            "| Foo | [HexFoo](https://github.com/leanprover/hex-foo) | "
            "[HexFooTheory](https://github.com/leanprover/hex-foo-theory) |",
            table,
        )
        self.assertIn(
            "| A tactic | n/a | [HexTac](https://github.com/leanprover/hex-tac) |",
            table,
        )

class PublishedImportClosureTests(unittest.TestCase):
    """A released umbrella may reach only published libraries."""

    def _write(self, root: Path, module: str, imports: list[str]) -> None:
        path = root / Path(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = ["module", ""] + [f"public import {name}" for name in imports]
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def test_umbrella_reaching_unpublished_library_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(root, "HexBasic", [])
            self._write(root, "HexFoo", ["HexBasic", "HexFoo.Kernel"])
            self._write(root, "HexFoo.Kernel", ["HexPhantom.Fast"])
            self._write(root, "HexPhantom.Fast", [])
            entries = [
                {"repo": "leanprover/hex-basic", "lib": "HexBasic", "pins": []},
                {"repo": "leanprover/hex-foo", "lib": "HexFoo", "pins": ["hex-basic"]},
            ]
            violations = published_import_closure_violations(entries, root)
            self.assertEqual(
                violations,
                [
                    "leanprover/hex-foo: HexFoo.Kernel imports HexPhantom.Fast, "
                    "whose library HexPhantom is not in released.yml"
                ],
            )

    def test_extra_paths_root_and_test_kit_are_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(root, "HexBasic", [])
            self._write(root, "HexGraph", ["HexBasic"])
            self._write(root, "HexFoo", ["HexBasic", "HexGraph", "Hex.BenchKit"])
            self._write(root, "HexFoo.Tests", ["HexFoo"])
            entries = [
                {"repo": "leanprover/hex-basic", "lib": "HexBasic", "pins": []},
                {
                    "repo": "leanprover/hex-foo",
                    "lib": "HexFoo",
                    "pins": ["hex-basic"],
                    "test_modules": ["HexFoo.Tests"],
                    "extra_paths": [{"src": "HexGraph", "dest": "HexGraph"}],
                },
            ]
            self.assertEqual(published_import_closure_violations(entries, root), [])

    def test_pinned_upstream_extra_root_is_allowed_downstream(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(root, "HexGraph", [])
            self._write(root, "HexFoo", ["HexGraph"])
            self._write(root, "HexFooTheory", ["HexFoo", "HexGraph.Basic"])
            entries = [
                {
                    "repo": "leanprover/hex-foo",
                    "lib": "HexFoo",
                    "pins": [],
                    "extra_paths": [{"src": "HexGraph", "dest": "HexGraph"}],
                },
                {"repo": "leanprover/hex-foo-theory", "lib": "HexFooTheory", "pins": ["hex-foo"]},
            ]
            self.assertEqual(published_import_closure_violations(entries, root), [])
