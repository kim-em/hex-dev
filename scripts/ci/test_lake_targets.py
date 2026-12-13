from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import lake_targets
from lake_targets import derive, parse

class ParseTests(unittest.TestCase):
    def test_tags_and_lists(self) -> None:
        targets, errors = parse(
            "-- ci: lib\n@[default_target]\nlean_lib HexFoo where\n  srcDir := \"x\"\n\n"
            "-- Tests for HexFoo.\n-- ci: conformance\nlean_lib HexFooTests\n"
            "-- ci: exe bench=HexFoo\nlean_exe hexfoo_bench where\n"
            "-- ci: none\n-- A probe.\nlean_exe hexfoo_probe where\n"
        )
        self.assertEqual(errors, [])
        self.assertEqual(
            derive(targets),
            {
                "lib": ["HexFoo"],
                "exe": ["hexfoo_bench"],
                "conformance": ["HexFooTests"],
                "bench": ["HexFoo=hexfoo_bench"],
            },
        )

    def test_unmarked_declaration_is_an_error(self) -> None:
        _, errors = parse("lean_lib HexFoo where\n  srcDir := \"x\"\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("HexFoo has no `-- ci:` marker", errors[0])

    def test_malformed_markers(self) -> None:
        cases = {
            "-- ci:\nlean_lib HexFoo where\n": "empty",
            "-- ci: none lib\nlean_lib HexFoo where\n": "cannot combine",
            "-- ci: cache\nlean_lib HexFoo where\n": "unknown tag",
            "-- ci: bench\nlean_lib HexFoo where\n": "unknown tag",
            "-- ci: exe\nlean_lib HexFoo where\n": "does not apply",
            "-- ci: lib\nlean_exe hexfoo where\n": "does not apply",
            "-- ci: exe exe\nlean_exe hexfoo where\n": "duplicate tag",
            "-- a comment\nlean_exe hexfoo where\n": "no `-- ci:` marker",
            "-- ci: exe\n-- ci: none\nlean_exe hexfoo where\n": "more than one",
            "-- ci: lib\n\nlean_lib HexFoo where\n": "not directly above",
            "lean_lib HexFoo where -- ci: lib\n": "unparsed declaration",
            "-- ci: lib=\nlean_lib HexFoo where\n": "unknown tag",
            "-- ci: bench=\nlean_exe hexfoo where\n": "unknown tag",
            "@[default_target] lean_lib HexFoo where\n": "unparsed declaration",
            "-- ci: lib\n  lean_lib HexFoo where\n": "unparsed declaration",
            "-- ci: lib\nlean_lib «HexFoo» where\n": "unparsed declaration",
            # An inline-attribute line does not pass its marker on.
            "-- ci: exe\n@[default_target] lean_exe first where\nlean_exe second where\n":
                "second has no `-- ci:` marker",
            # A block comment ends the preamble.
            "-- ci: lib\n/- note -/\nlean_lib HexFoo where\n": "no `-- ci:` marker",
            # A declaration behind a comment on its own line is still seen.
            "/-- doc -/ lean_lib HexGhost\n": "unparsed declaration",
            "/- a\n-/ lean_lib HexGhost\n": "unparsed declaration",
        }
        for text, message in cases.items():
            with self.subTest(text=text):
                _, errors = parse(text)
                self.assertTrue(any(message in error for error in errors), errors)

    def test_block_comments_are_skipped(self) -> None:
        targets, errors = parse(
            "/-- Doc\n-- ci: lib\nlean_lib HexOld where\n-/\n"
            "/- nested /- -/\nlean_exe hexold\n-/\n"
            "/-- A docstring. -/\n-- ci: exe\nlean_exe hexfoo where\n"
            'def s := "/- lean_lib HexNot"\n-- ci: lib\nlean_lib HexFoo where\n'
        )
        self.assertEqual(errors, [])
        self.assertEqual([(t.name, t.tags) for t in targets], [("hexfoo", ["exe"]), ("HexFoo", ["lib"])])

    def test_unknown_bench_owner(self) -> None:
        targets, errors = parse("-- ci: exe bench=HexNoSuchLibrary\nlean_exe hexfoo_bench where\n")
        self.assertEqual(errors, [])
        problems = lake_targets.check(targets, errors)
        self.assertTrue(any("not a libraries.yml library" in p for p in problems), problems)


class RepositoryTests(unittest.TestCase):
    def setUp(self) -> None:
        self.targets, errors = parse((REPO_ROOT / "lakefile.lean").read_text(encoding="utf-8"))
        self.assertEqual(errors, [])

    def test_lakefile_markers_check(self) -> None:
        self.assertEqual(lake_targets.check(self.targets, []), [])

    def test_workflow_reads_derived_lists(self) -> None:
        workflow = (REPO_ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        self.assertIn('python3 scripts/ci/lake_targets.py --env >> "$GITHUB_ENV"', workflow)
        for variable in lake_targets.LISTS.values():
            self.assertIn(f"${{{variable}}}", workflow)
        for variable in lake_targets.LISTS.values():
            self.assertNotIn(f"{variable}=", workflow)


if __name__ == "__main__":
    unittest.main()
