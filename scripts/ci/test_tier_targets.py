from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from tier_targets import tier_targets, without_requires  # noqa: E402

LAKEFILE = '''module

public import Lake

open Lake DSL

package Hex where
  leanOptions := #[⟨`doc.verso, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "0000000000000000000000000000000000000000"

-- Test-only.
require «lean-bench» from git "https://github.com/kim-em/lean-bench.git" @ "master"

-- ci: lib
lean_lib HexAlgo

-- ci: lib
lean_lib HexAlgoTheory

-- ci: lib
lean_lib HexAlgoTests where
  globs := #[.one `HexAlgo.Tests, .one `HexAlgoTheory.Tests]

-- ci: lib
lean_lib HexAlgoBenchSupport where
  srcDir := "bench"
  globs := #[.submodules `HexAlgoBench]

-- ci: exe
lean_exe hexalgo_emit where
  srcDir := "conformance"
  root := `HexAlgo.Emit
'''

FILES = {
    "HexAlgo.lean": "module\n\npublic import HexAlgo.Basic\n",
    "HexAlgo/Basic.lean": "module\n\nimport Std.Data.HashMap\n",
    "HexAlgo/Tests.lean": "import HexAlgo\n",
    "HexAlgoTheory.lean": "import HexAlgo\nimport Mathlib.Order.Basic\n",
    "HexAlgoTheory/Tests.lean": "import HexAlgoTheory\n",
    "bench/HexAlgoBench/Inputs.lean": "import HexAlgo\n",
    "bench/HexAlgoBench/Main.lean": "import LeanBench\nimport HexAlgo\n",
    "conformance/HexAlgo/Emit.lean": "import HexAlgo\n",
}


class TierTargetsTest(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "libraries.yml").write_text(
            "libraries:\n"
            "  HexAlgo:\n    deps: []\n    mathlib: false\n"
            "    done_through: 0\n    status: active\n"
            "  HexAlgoTheory:\n    deps: [HexAlgo]\n    mathlib: true\n"
            "    done_through: 0\n    status: active\n")
        (self.root / "lakefile.lean").write_text(LAKEFILE)
        for name, text in FILES.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)

    def test_algorithmic_targets_and_mixed_modules(self) -> None:
        targets, missing = tier_targets(self.root)
        # The mixed test library contributes its algorithmic module only; the
        # bench library's LeanBench driver keeps the whole library out but its
        # input module, which resolves to that library, stays; executables are
        # never listed.
        self.assertEqual(targets, ["HexAlgo", "+HexAlgo.Tests", "+HexAlgoBench.Inputs"])
        self.assertEqual(missing, [])

    def test_algorithmic_library_reaching_another_package_is_reported(self) -> None:
        (self.root / "HexAlgo/Basic.lean").write_text("import Batteries.Data.List\n")
        targets, missing = tier_targets(self.root)
        self.assertNotIn("HexAlgo", targets)
        self.assertEqual(missing, ["HexAlgo"])

    def test_requires_are_removed_and_everything_else_kept(self) -> None:
        text = without_requires(LAKEFILE)
        self.assertNotIn("require", text)
        self.assertNotIn("mathlib4", text)
        self.assertIn("-- Test-only.\n\n-- ci: lib\nlean_lib HexAlgo\n", text)
        self.assertIn("package Hex where\n  leanOptions", text)
        self.assertIn("lean_exe hexalgo_emit where\n  srcDir", text)


if __name__ == "__main__":
    unittest.main()
