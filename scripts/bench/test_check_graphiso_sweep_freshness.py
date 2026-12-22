#!/usr/bin/env python3
"""Fail-closed checks for independent Lake target additions."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts.bench import check_graphiso_sweep_freshness as check

BASE = "lean_exe measured where\n  root := `HexGraphIso.Cactus\n"
EXE = ('lean_exe independent where\n  srcDir := "bench"\n'
       '  root := `HexOther.Check\n')
LIB = ('lean_lib IndependentSupport where\n  srcDir := "bench"\n'
       '  roots := #[`HexOther.First,\n    `HexOther.Second]\n')
NEXT = 'lean_exe next where\n  root := `Main\n'


class NativeDependencyTests(unittest.TestCase):
    BASE = "lean_lib HexBasic where\n\nlean_lib HexGraphIso where\n  precompileModules := true\n"

    def test_already_native_dependency(self):
        after = self.BASE.replace("lean_lib HexBasic where", "lean_lib HexBasic where\n  precompileModules := true")
        self.assertFalse(check.lakefile_texts_differ(self.BASE, after))

    def test_interpreted_graph_cannot_use_allowance(self):
        before = self.BASE.replace("  precompileModules := true\n", "")
        after = before.replace("lean_lib HexBasic where", "lean_lib HexBasic where\n  precompileModules := true")
        self.assertTrue(check.lakefile_texts_differ(before, after))

    def test_native_codegen_options_still_matter(self):
        after = self.BASE.replace("lean_lib HexBasic where",
            'lean_lib HexBasic where\n  precompileModules := true\n  moreLeancArgs := #["-O1"]')
        self.assertTrue(check.lakefile_texts_differ(self.BASE, after))

    def test_shared_parser_unknown_commands_stay_relevant(self):
        for declaration in ('set_option maxRecDepth 1000', 'abbrev flag := 1000',
                            '@[default_instance] instance : Nat := 1000'):
            before = self.BASE + '\n' + declaration + '\nlean_lib Other\n'
            with self.subTest(declaration=declaration):
                self.assertTrue(check.lakefile_texts_differ(before, before.replace('1000', '2000')))
        uncertain = self.BASE + '\nscript s do\n  let c := (\n'
        self.assertTrue(check.lakefile_texts_differ(self.BASE, uncertain))

    def test_handwritten_target_attribute_stays_relevant(self):
        before = self.BASE + '\n@[extern_lib] def configured := "-O3"\n'
        self.assertTrue(check.lakefile_texts_differ(before, before.replace('-O3', '-O0')))

    def test_attribute_with_split_modifier_stays_relevant(self):
        before = self.BASE + '\nlean_lib Other\n@[extern_lib]\n  private\n  def nativeArchive := "-O3"\n'
        self.assertTrue(check.lakefile_texts_differ(before, before.replace('-O3', '-O0')))

    def test_inline_attribute_with_split_modifier_stays_relevant(self):
        before = self.BASE + '\nlean_lib Other\n  @[extern_lib] private\n  def nativeArchive := "-O3"\n'
        self.assertTrue(check.lakefile_texts_differ(before, before.replace('-O3', '-O0')))

    def test_quoted_flag_does_not_establish_native_loading(self):
        before = self.BASE.replace('  precompileModules := true',
            '  moreLeancArgs := #["\n  precompileModules := true\n"]')
        after = before.replace("lean_lib HexBasic where", "lean_lib HexBasic where\n  precompileModules := true")
        self.assertTrue(check.lakefile_texts_differ(before, after))

    def test_nonliteral_flags_are_not_ignored(self):
        after = self.BASE.replace("lean_lib HexBasic where",
            "lean_lib HexBasic where\n  precompileModules := (true && true)")
        self.assertTrue(check.lakefile_texts_differ(self.BASE, after))

    def test_exact_independent_thom_pin(self):
        requirement = ('\nrequire TauCeti from git\n'
                       '  "https://github.com/TauCetiProject/TauCeti.git" @\n'
                       '    "ff72a2e86930d5268476ee33d55ab054ed1c3ea5"\n')
        before = self.BASE + requirement
        after = before.replace('ff72a2e86930d5268476ee33d55ab054ed1c3ea5',
                               '0dbbe255a4f418084b30a3ffe6763d824a6b4250')
        with patch.object(check, "graph_import_prefixes",
                          return_value={"HexGraphIso", "HexBasic"}):
            self.assertFalse(check.lakefile_texts_differ(before, after))
            self.assertTrue(check.lakefile_texts_differ(
                before.replace('ff72a2e86930d5268476ee33d55ab054ed1c3ea5', 'a' * 40), after))
            self.assertTrue(check.lakefile_texts_differ(after, before))
            self.assertTrue(check.lakefile_texts_differ(before,
                after.replace('0dbbe255a4f418084b30a3ffe6763d824a6b4250', 'b' * 40)))
            self.assertTrue(check.lakefile_texts_differ(before,
                after.replace('TauCetiProject', 'other')))
            self.assertTrue(check.lakefile_texts_differ(before,
                after.replace('lean_lib HexBasic where',
                              'lean_lib HexBasic where\n  moreLeancArgs := #["-O1"]')))
        for prefixes in (None, {"HexGraphIso", "TauCeti"}):
            with patch.object(check, "graph_import_prefixes", return_value=prefixes):
                self.assertTrue(check.lakefile_texts_differ(before, after))

    def test_exact_independent_nautyffi_pin(self):
        requirement = ('\nrequire NautyFFI from git\n'
                       '  "https://github.com/leanprover/nauty-ffi.git" @\n'
                       '    "ec8597014d0ae82490a616b855d59a35e6bfa21f"\n')
        before = self.BASE + requirement
        after = before.replace('ec8597014d0ae82490a616b855d59a35e6bfa21f',
                               'c3aa3d03b4f35bc220b6e5fc262b9138a807bc06')
        with patch.object(check, "graph_import_prefixes",
                          return_value={"HexGraphIso", "HexBasic"}):
            self.assertFalse(check.lakefile_texts_differ(before, after))
            self.assertTrue(check.lakefile_texts_differ(after, before))
            self.assertTrue(check.lakefile_texts_differ(before,
                after.replace('c3aa3d03b4f35bc220b6e5fc262b9138a807bc06', 'b' * 40)))
            self.assertTrue(check.lakefile_texts_differ(before,
                after.replace('leanprover/nauty-ffi', 'other/nauty-ffi')))
        for prefixes in (None, {"HexGraphIso", "NautyFFI"}):
            with patch.object(check, "graph_import_prefixes", return_value=prefixes):
                self.assertTrue(check.lakefile_texts_differ(before, after))


# The two nauty object declarations before and after the reviewed trace-only
# change (leanprover/lean4#17410 and #17411 are the related Lake cache issues;
# see BUILD_EXEMPTIONS for why fixing them removes no exemption).
OLD_NAUTY = """private def nautyVendorOTarget (pkg : Package) (src : String) : FetchM (Job FilePath) := do
  let stem := (src.dropEnd 2).toString
  let oFile := pkg.dir / defaultBuildDir / "vendor" / "nauty-2.9.3" / s!"{stem}.o"
  let srcTarget ← inputTextFile <| pkg.dir / "vendor" / "nauty-2.9.3" / src
  buildFileAfterDep oFile srcTarget fun srcFile => do
    let flags := #["-I", (pkg.dir / "vendor" / "nauty-2.9.3").toString,
      "-fPIC", "-O2", "-std=c11", "-DUSE_TLS"]
    compileO oFile srcFile flags

private def nautyCanonOTarget (pkg : Package) : FetchM (Job FilePath) := do
  let oFile := pkg.dir / defaultBuildDir / "Hex" / "BenchOracle" / "ffi" /
    "nauty_canon.o"
  let srcTarget ← inputTextFile <| pkg.dir / "Hex" / "BenchOracle" / "ffi" /
    "nauty_canon.c"
  buildFileAfterDep oFile srcTarget fun srcFile => do
    let flags := #["-I", (← getLeanIncludeDir).toString,
      "-I", (pkg.dir / "vendor" / "nauty-2.9.3").toString,
      "-fPIC", "-O2", "-std=c11", "-DUSE_TLS"]
    compileO oFile srcFile flags
"""
NEW_NAUTY = """private def nautyVendorOTarget (pkg : Package) (src : String) : FetchM (Job FilePath) := do
  let stem := (src.dropEnd 2).toString
  let oFile := pkg.dir / defaultBuildDir / "vendor" / "nauty-2.9.3" / s!"{stem}.o"
  let srcTarget ← inputTextFile <| pkg.dir / "vendor" / "nauty-2.9.3" / src
  -- nauty's own sources do not include `lean.h`, so no Lean trace.
  buildO oFile srcTarget #["-I", (pkg.dir / "vendor" / "nauty-2.9.3").toString]
    #["-fPIC", "-O2", "-std=c11", "-DUSE_TLS"]
    (extraDepTrace := do addPureTrace "cc" "compiler"; pure BuildTrace.nil)

private def nautyCanonOTarget (pkg : Package) : FetchM (Job FilePath) := do
  let oFile := pkg.dir / defaultBuildDir / "Hex" / "BenchOracle" / "ffi" /
    "nauty_canon.o"
  let vendor := pkg.dir / "vendor" / "nauty-2.9.3"
  let source ← inputTextFile <| pkg.dir / "Hex" / "BenchOracle" / "ffi" /
    "nauty_canon.c"
  -- The shim's only non-system header outside `lean.h`.
  let header ← inputTextFile (vendor / "nauty.h")
  let inputs := source.zipWith (fun source _ => source) header
  buildO oFile inputs #["-I", (← getLeanIncludeDir).toString, "-I", vendor.toString]
    #["-fPIC", "-O2", "-std=c11", "-DUSE_TLS"]
    (extraDepTrace := do addLeanTrace; addPureTrace "cc" "compiler"; pure BuildTrace.nil)
"""


def _flag_change(text: str, declaration: str) -> str:
    start = text.index(f"private def {declaration} ")
    end = text.find("\n\n", start)
    end = len(text) if end < 0 else end
    block = text[start:end]
    assert '"-O2"' in block
    return text[:start] + block.replace('"-O2"', '"-O1"', 1) + text[end:]


class TraceExemptionTests(unittest.TestCase):
    """Reviewed exact transitions of the nauty native-object declarations."""

    def test_committed_exemptions_key_this_change(self):
        old, new = check.graphiso_blocks(OLD_NAUTY), check.graphiso_blocks(NEW_NAUTY)
        exemptions = check.load_build_exemptions()
        for name in ("def nautyVendorOTarget", "def nautyCanonOTarget"):
            with self.subTest(declaration=name):
                self.assertIn((name, check.block_digest(old[name]),
                               check.block_digest(new[name])), exemptions)

    def test_reviewed_trace_change_is_accepted(self):
        self.assertFalse(check.lakefile_texts_differ(OLD_NAUTY, NEW_NAUTY))

    def test_change_without_exemption_is_stale(self):
        self.assertTrue(check.lakefile_texts_differ(OLD_NAUTY, NEW_NAUTY, exemptions=set()))

    def test_reverse_transition_is_stale(self):
        self.assertTrue(check.lakefile_texts_differ(NEW_NAUTY, OLD_NAUTY))

    def test_flag_change_is_stale(self):
        for declaration in ("nautyVendorOTarget", "nautyCanonOTarget"):
            with self.subTest(declaration=declaration):
                self.assertTrue(check.lakefile_texts_differ(
                    OLD_NAUTY, _flag_change(NEW_NAUTY, declaration)))
                self.assertTrue(check.lakefile_texts_differ(
                    NEW_NAUTY, _flag_change(NEW_NAUTY, declaration)))
                self.assertTrue(check.lakefile_texts_differ(
                    OLD_NAUTY, _flag_change(OLD_NAUTY, declaration)))

    def test_flag_change_without_fresh_results_is_not_runtime_neutral(self):
        blobs = {"old": OLD_NAUTY, "new": NEW_NAUTY,
                 "flags": _flag_change(NEW_NAUTY, "nautyVendorOTarget")}
        with patch.object(check.freshness, "blob_text", side_effect=blobs.__getitem__):
            self.assertTrue(check.build_only_lakefile_edit(
                check.freshness.Difference("lakefile.lean", "old", "new")))
            self.assertFalse(check.build_only_lakefile_edit(
                check.freshness.Difference("lakefile.lean", "old", "flags")))

    def test_loader_fails_closed(self):
        good = {"declaration": "def nautyCanonOTarget", "before_sha256": "a" * 64,
                "after_sha256": "b" * 64, "reason": "trace only"}
        bad = [dict(good, declaration="def hexArithOTarget"),
               dict(good, declaration="lean_exe hexgraphiso_cactus"),
               dict(good, after_sha256="a" * 64),
               dict(good, before_sha256="xyz"),
               dict(good, reason=" "),
               {k: v for k, v in good.items() if k != "reason"},
               dict(good, extra=1)]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "entry.json"
            path.write_text(json.dumps(good))
            self.assertEqual(check.load_build_exemptions(Path(directory)),
                             {("def nautyCanonOTarget", "a" * 64, "b" * 64)})
            for entry in bad:
                with self.subTest(entry=entry):
                    path.write_text(json.dumps(entry))
                    with self.assertRaises(SystemExit):
                        check.load_build_exemptions(Path(directory))


class IndependentTargetTests(unittest.TestCase):
    def allowed(self, before, after):
        return check.independent_target_additions(before, after, {"HexOther"},
                                                  {"HexGraphIso", "Init", "Lean", "Std", "Lake"})

    def test_plain_executable_append(self):
        self.assertTrue(self.allowed(BASE, BASE + "\n" + EXE))

    def test_literal_library_insertion(self):
        self.assertTrue(self.allowed(BASE + "\n" + NEXT,
                                     BASE + "\n" + LIB + "\n" + NEXT))
        self.assertTrue(self.allowed(BASE, BASE + "\n" + LIB.replace("roots", "globs")))

    def test_globs_do_not_override_default_roots(self):
        for name in ("HexGraphIso", "Init", "Lean", "Std", "Lake"):
            self.assertFalse(self.allowed(BASE, BASE + "\n" + LIB.replace("roots", "globs")
                                          .replace("IndependentSupport", name)))

    def test_sweep_selector_uses_the_same_allowance(self):
        from scripts.bench import graphiso_pernode_fit as fit
        from types import SimpleNamespace
        observation = SimpleNamespace(label="covered.jsonl")
        with patch.object(check, "observations", return_value=([observation], [])), \
                patch.object(fit.freshness, "assess", return_value=SimpleNamespace(
                    matched=None, baseline=observation, fresh=True)) as assess:
            self.assertEqual(fit.current_sweep(), fit.RESULTS / observation.label)
            self.assertIs(assess.call_args.kwargs["allow"], check.runtime_neutral)

    def test_multiple_new_targets(self):
        self.assertTrue(self.allowed(BASE, BASE + "\n" + LIB + "\n" + EXE))

    def test_existing_configuration_change(self):
        self.assertFalse(self.allowed(BASE, BASE.replace("Cactus", "Bench") + "\n" + EXE))

    def test_added_build_flags(self):
        self.assertFalse(self.allowed(BASE, BASE + "\n" + EXE + '  moreLeanArgs := #["-O3"]\n'))

    def test_default_target_attribute(self):
        self.assertFalse(self.allowed(BASE, BASE + "\n@[default_target]\n" + EXE))

    def test_existing_attribute_cannot_move(self):
        before = BASE + "\n@[default_target]\n" + NEXT
        after = BASE + "\n@[default_target]\n" + EXE + "\n" + NEXT
        self.assertFalse(self.allowed(before, after))

    def test_existing_scoped_option_cannot_move(self):
        before = BASE + "\nset_option maxRecDepth 100 in\n" + NEXT
        after = BASE + "\nset_option maxRecDepth 100 in\n" + EXE + "\n" + NEXT
        self.assertFalse(self.allowed(before, after))

    def test_existing_field_cannot_be_stolen(self):
        field = '  moreLeanArgs := #["-O3"]\n'
        self.assertFalse(self.allowed(BASE + field + "\n" + NEXT,
                                     BASE + "\n" + EXE + field + "\n" + NEXT))

    def test_reachable_namespace_cannot_gain_an_owner(self):
        self.assertFalse(self.allowed(BASE, BASE + "\n" + EXE.replace("HexOther", "HexGraphIso")))

    def test_target_name_cannot_be_reused(self):
        self.assertFalse(self.allowed(BASE, BASE + "\n" + EXE.replace("independent", "measured")))
        self.assertFalse(self.allowed(BASE, BASE + "\n" + EXE + "\n" + EXE))

    def test_fields_must_be_literal_and_match_target_kind(self):
        for changed in (EXE.replace("`HexOther.Check", "(by exact `HexOther.Check)"),
                        EXE.replace("root :=", "roots :="),
                        LIB.replace("roots :=", "root :="),
                        LIB.replace("`HexOther.First", ".submodules `HexOther.First"),
                        EXE.replace('"bench"', '"."')):
            with self.subTest(changed=changed):
                self.assertFalse(self.allowed(BASE, BASE + "\n" + changed))

    def test_removed_target_is_not_an_addition(self):
        self.assertFalse(self.allowed(BASE + "\n" + EXE, BASE))

    def test_real_driver_namespaces_are_independent(self):
        prefixes = check.graph_import_prefixes()
        self.assertIsNotNone(prefixes)
        self.assertTrue({"Hex", "HexBasic", "HexGraph", "HexGraphIso", "HexMatrix"}
                        <= prefixes)
        self.assertNotIn("HexNumberFieldTower", prefixes)
        self.assertNotIn("HexRationalFn", prefixes)

    def test_nested_init_keeps_toolchain_imports_external(self):
        sources = {
            Path("HexGraphIso.lean"): ["root"],
            Path("HexGraphIso/Cactus.lean"): ["driver"],
            Path("Init/Present.lean"): ["shadow"],
            Path("Hidden/Local.lean"): ["local"],
        }
        blobs = {
            "root": "import Init.Data.List.Sort.Basic\nimport Init.Present\n",
            "driver": "",
            "shadow": "import Hidden.Local\n",
            "local": "",
        }
        with patch.object(check, "index_lean_sources", return_value=(
                sources, {"HexGraphIso", "Init", "Hidden"})), \
                patch.object(check.freshness, "blob_text", side_effect=blobs.__getitem__):
            prefixes = check.graph_import_prefixes()
            self.assertIsNotNone(prefixes)
            self.assertIn("Hidden", prefixes)
            self.assertIn("Init", prefixes)
            blobs["root"] = "import Hidden.Missing\n"
            self.assertIsNone(check.graph_import_prefixes())

    def test_lake_allowance_guards_and_imported_namespace(self):
        old, new = "old-lake", "new-lake"
        difference = check.freshness.Difference(
            "lakefile.lean", old, new, "100644", "100644")
        before, after = BASE, BASE + "\n" + EXE
        listing = "100644 source 0\tHexOther.lean\n"
        def fake_git(*args):
            if args == ("cat-file", "blob", old):
                return before
            if args == ("cat-file", "blob", new):
                return after
            if args[:3] == ("ls-files", "-s", "--"):
                return listing
            raise AssertionError(args)
        with patch.object(check.freshness, "git", side_effect=fake_git), \
                patch.object(check, "graph_import_prefixes",
                             return_value={"HexGraphIso"}):
            self.assertTrue(check.independent_lake_targets(difference))
        with patch.object(check.freshness, "git", side_effect=fake_git), \
                patch.object(check, "graph_import_prefixes",
                             return_value={"HexGraphIso", "HexOther"}):
            self.assertFalse(check.independent_lake_targets(difference))
        with patch.object(check, "graph_import_prefixes", return_value=None):
            self.assertFalse(check.independent_lake_targets(difference))
        self.assertFalse(check.independent_lake_targets(
            check.freshness.Difference("other", old, new, "100644", "100644")))
        self.assertFalse(check.independent_lake_targets(
            check.freshness.Difference("lakefile.lean", old, new, "100644", "100755")))

    def test_import_all_and_ambiguous_local_locations(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = {"HexGraphIso.lean": "public import all HexHelper.Core\n",
                     "bench/HexGraphIso/Cactus.lean": "import HexGraphIso\n",
                     "HexHelper/Core.lean": "import Lean\n",
                     "bench/HexHelper/Core.lean": "import HexOther.Used\n"}
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            blobs = {}
            listing = []
            for number, (name, text) in enumerate(files.items()):
                blob = f"blob{number}"
                blobs[blob] = text
                listing.append(f"100644 {blob} 0\t{name}")
            def fake_git(*args):
                if args[:3] == ("ls-files", "-s", "--"):
                    return "\n".join(listing) + "\n"
                if args[:2] == ("cat-file", "blob"):
                    return blobs[args[2]]
                raise AssertionError(args)
            with patch.object(check.freshness, "git", side_effect=fake_git):
                self.assertEqual(check.graph_import_prefixes(),
                                 {"HexGraphIso", "HexHelper", "Lean", "HexOther",
                                  "Init", "Std", "Lake"})
                blobs["blob0"] = "import HexHelper.«Core»\n"
                self.assertIsNone(check.graph_import_prefixes())

    def test_closure_reads_index_and_all_source_directories(self):
        files = {
            "HexGraphIso.lean": "import Hidden.Entry\n",
            "bench/HexGraphIso/Cactus.lean": "import HexGraphIso\n",
            "examples/Hidden/Entry.lean": "import HexOther.Reached\n",
            "generated/HexOther/Reached.lean": "import Std\n",
        }
        blobs = {}
        listing = []
        for number, (name, body) in enumerate(files.items()):
            blob = f"blob{number}"
            blobs[blob] = body
            listing.append(f"100644 {blob} 0\t{name}")
        def fake_git(*args):
            if args[:3] == ("ls-files", "-s", "--"):
                return "\n".join(listing) + "\n"
            if args[:2] == ("cat-file", "blob"):
                return blobs[args[2]]
            raise AssertionError(args)
        with patch.object(check.freshness, "git", side_effect=fake_git):
            self.assertTrue({"Hidden", "HexOther"} <= check.graph_import_prefixes())


if __name__ == "__main__":
    unittest.main()
