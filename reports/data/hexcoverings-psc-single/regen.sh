set -o pipefail
lake build HexCoverings HexCAD HexCADTheory HexCoveringsTheory HexCoverings.Conformance HexCoverings.CoveringConformance HexCAD.Conformance HexCoverings.KernelModels HexCoverings.KernelRefutations hexcoverings_emit_fixtures hexcad_emit_fixtures hexcoverings_det_bench > /var/tmp/w22e-4p-build.log 2>&1 || { grep -E "^error|✖" -A6 /var/tmp/w22e-4p-build.log | head -40; echo BUILD-FAILED; exit 1; }
F=conformance-fixtures/HexCoverings
.lake/build/bin/hexcoverings_emit_fixtures > /var/tmp/w22e-4p-s.jsonl && { cmp -s /var/tmp/w22e-4p-s.jsonl $F/search.jsonl && echo SEARCH-SAME || { echo SEARCH-CHANGED; cp /var/tmp/w22e-4p-s.jsonl $F/search.jsonl; }; }
.lake/build/bin/hexcoverings_emit_fixtures refutations > /var/tmp/w22e-4p-r.jsonl && { cmp -s /var/tmp/w22e-4p-r.jsonl $F/refutations.jsonl && echo REFUT-SAME || { echo REFUT-CHANGED; cp /var/tmp/w22e-4p-r.jsonl $F/refutations.jsonl; }; }
.lake/build/bin/hexcad_emit_fixtures | cmp - conformance-fixtures/HexCAD/qe.jsonl && echo FIXTURE-SAME HexCAD || echo FIXTURE-CHANGED HexCAD
for mode_name in models refutations; do
  module="conformance/HexCoverings/Kernel${mode_name^}.lean"
  names=$(sed -n "s/^\`hexcoverings_emit_fixtures lean-$mode_name \(.*\)\`.*/\1/p" "$module")
  .lake/build/bin/hexcoverings_emit_fixtures "lean-$mode_name" $names > /var/tmp/w22e-4p-k.lean; cmp -s /var/tmp/w22e-4p-k.lean "$module" && echo "KERNEL-SAME $mode_name" || { echo "KERNEL-CHANGED $mode_name"; cp /var/tmp/w22e-4p-k.lean "$module"; }
done
git status --short
. /var/tmp/w22e-ov/bin/activate && HEX_LIBRARY_FILTER=HexCoverings HEX_REQUIRE_ORACLES=1 bash scripts/ci/run_oracles.sh 2>&1 | grep -v "has no effect" | grep -E "PASS|FAIL|ERROR|TIMING|mismatch|differ|refutations," | tail -20
