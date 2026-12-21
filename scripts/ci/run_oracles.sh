#!/usr/bin/env bash
# Parallel oracle runner used by `.github/workflows/ci.yml`.
#
# Replaces the per-oracle matrix that previously fanned out into 11
# ubuntu jobs. All oracle dependencies (FLINT, PARI, SymPy, Conway
# tables) are installed once at the top of the workflow; this script
# loops over every (lib, emit, oracle, fixture) tuple. Fixture emitters
# are compared with their committed output before the oracle runs;
# the compiled-input SQUFOF oracle checks its committed corpus directly.
#
# Single source of truth for "which library needs which oracle"
# lives below. Adding a new oracle-backed library means appending
# one tuple to ORACLES — do not introduce a new top-level CI job
# (see SPEC/CI.md § Job-count budget).
#
# Oracles are independent, so they run through a worker pool
# (HEX_ORACLE_JOBS, default nproc) after one combined `lake build` of
# every emit executable; per-library output is captured and printed in
# tuple order. Exits non-zero if any library failed, with a clear
# marker per failing library. Same-runner process parallelism is the
# form SPEC/CI.md permits: it raises no runner count.
#
# HEX_LIBRARY_FILTER is an optional whitespace-separated list of libraries.
# Empty or unset means all libraries. HEX_ORACLE_SKIP_EMITS is an optional
# whitespace-separated list of emit executables whose tuples are skipped (CI
# skips the two long HexGroebner tuples on pull requests; SPEC/CI.md § Tiers). `--list` prints the tuple registry without
# building or checking oracle dependencies for use by the CI classifier.
# `--build-only` prepares the selected native targets before parallel CI tails.

set -uo pipefail

mode="${1:-}"
if [ "$#" -gt 1 ] || { [ -n "$mode" ] && [ "$mode" != "--list" ] && [ "$mode" != "--build-only" ]; }; then
  echo "usage: $0 [--list|--build-only]" >&2
  exit 2
fi

work_dir="$(mktemp -d "${TMPDIR:-/tmp}/hex-oracles.XXXXXX")"
trap 'rm -rf -- "$work_dir"' EXIT

# Tuples are encoded as `lib|emit_exe|oracle_script|fixture_path`; an
# `oracle_script` of `-` checks only that the emitter reproduces the fixture.
ORACLES=(
  "HexGroebner|hexgroebner_emit_fixtures|scripts/oracle/groebner_matrix.py|conformance-fixtures/HexGroebner/matrix.jsonl"
  "HexGroebner|hexgroebner_emit_division|scripts/oracle/groebner_division.py|conformance-fixtures/HexGroebner/division.jsonl"
  "HexGroebner|hexgroebner_emit_f4|scripts/oracle/groebner_sympy.py|conformance-fixtures/HexGroebner/f4.jsonl"
  "HexGroebner|hexgroebner_emit_extension|scripts/oracle/groebner_extension.py|conformance-fixtures/HexGroebner/extension.jsonl"
  # python-flint backed
  "HexPoly|hexpoly_emit_fixtures|scripts/oracle/poly_flint.py|conformance-fixtures/HexPoly/poly.jsonl"
  "HexPolyFast|hexpolyfast_emit_fixtures|scripts/oracle/polyfast_flint.py|conformance-fixtures/HexPolyFast/polyfast.jsonl"
  "HexPolyFp|hexpolyfp_emit_fixtures|scripts/oracle/polyfp_flint.py|conformance-fixtures/HexPolyFp/poly.jsonl"
  "HexBerlekamp|hexberlekamp_emit_fixtures|scripts/oracle/berlekamp_flint.py|conformance-fixtures/HexBerlekamp/berlekamp.jsonl"
  "HexBerlekampZassenhaus|hexbz_emit_fixtures|scripts/oracle/bz_flint.py|conformance-fixtures/HexBerlekampZassenhaus/bz.jsonl"
  "HexPolyZ|hexpolyz_emit_fixtures|scripts/oracle/polyz_flint.py|conformance-fixtures/HexPolyZ/polyz.jsonl"
  "HexGF2|hexgf2_emit_fixtures|scripts/oracle/gf2_flint.py|conformance-fixtures/HexGF2/gf2.jsonl"
  "HexGFq|hexgfq_emit_fixtures|scripts/oracle/gfq_flint.py|conformance-fixtures/HexGFq/gfq.jsonl"
  "HexGFqRing|hexgfqring_emit_fixtures|scripts/oracle/gfqring_flint.py|conformance-fixtures/HexGFqRing/gfqring.jsonl"
  "HexGFqField|hexgfqfield_emit_fixtures|scripts/oracle/gfqfield_flint.py|conformance-fixtures/HexGFqField/gfqfield.jsonl"
  "HexRowReduce|hexrowreduce_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexRowReduce/rowreduce.jsonl"
  "HexDeterminant|hexdeterminant_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexDeterminant/determinant.jsonl"
  "HexBareiss|hexbareiss_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexBareiss/bareiss.jsonl"
  "HexPosDef|hexposdef_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexPosDef/pos-def.jsonl"
  "HexModularMatrix|hexmodularmatrix_emit_fixtures|scripts/oracle/modmat_flint.py|conformance-fixtures/HexModularMatrix/modmat.jsonl"
  "HexDet|hexdet_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexDet/det.jsonl"
  "HexGenericRank|hexgenericrank_emit_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexGenericRank/generic.jsonl"
  "HexRank|hexrank_emit_fixtures|scripts/oracle/rank_carriers.py|conformance-fixtures/HexRank/rank.jsonl"
  "HexHermite|hexhermite_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexHermite/hermite.jsonl"
  "HexSmith|hexsmith_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexSmith/smith.jsonl"
  "HexCharPoly|hexcharpoly_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexCharPoly/charpoly.jsonl"
  "HexMinPoly|hexminpoly_emit_fixtures|scripts/oracle/matrix_flint.py|conformance-fixtures/HexMinPoly/minpoly.jsonl"
  "HexGramSchmidt|hexgramschmidt_emit_fixtures|scripts/oracle/gs_flint.py|conformance-fixtures/HexGramSchmidt/gram_schmidt.jsonl"
  "HexSturm|hexsturm_emit_fixtures|scripts/oracle/sturm_flint.py|conformance-fixtures/HexSturm/sturm.jsonl"
  "HexRealRoots|hexrealroots_emit_fixtures|scripts/oracle/realroots_flint.py|conformance-fixtures/HexRealRoots/realroots.jsonl"
  "HexSignDet|hexsigndet_json_bytes|scripts/oracle/sign_det_json_bytes.py|conformance-fixtures/HexSignDet/json-bytes.jsonl"
  "HexSignDet|hexsigndet_emit_fixtures|scripts/oracle/sign_det_flint.py|conformance-fixtures/HexSignDet/sign_det.jsonl"
  "HexSignDet|hexsigndet_emit_field_signs|scripts/oracle/sign_det_field_signs.py|conformance-fixtures/HexSignDet/field-signs.jsonl"
  "HexSignDet|hexsigndet_emit_common_fields|scripts/oracle/sign_det_common_fields.py|conformance-fixtures/HexSignDet/common-fields.jsonl"
  "HexRCF|hexrcf_emit_fixtures|scripts/oracle/rcf_flint.py|conformance-fixtures/HexRCF/rcf.jsonl"
  "HexRoots|hexroots_emit_fixtures|scripts/oracle/roots_flint.py|conformance-fixtures/HexRoots/roots.jsonl"
  "HexRealAlgebraic|hexrealalgebraic_emit_fixtures|scripts/oracle/real_algebraic_flint.py|conformance-fixtures/HexRealAlgebraic/real_algebraic.jsonl"
  # Pinned Z3 RCF, exact nested-infinitesimal roots
  "HexSignDet|hexsigndet_emit_infinitesimal|scripts/oracle/sign_det_z3.py|conformance-fixtures/HexSignDet/infinitesimal.jsonl"
  "HexSignDet|hexsigndet_emit_nested_fields|scripts/oracle/sign_det_nested_z3.py|conformance-fixtures/HexSignDet/nested-fields.jsonl"
  "HexOrderedFn|hexorderedfn_emit_fixtures|scripts/oracle/ordered_fn_z3.py|conformance-fixtures/HexOrderedFn/infinitesimal.jsonl"
  "HexCoverings|hexcoverings_emit_fixtures|scripts/oracle/coverings_z3.py|conformance-fixtures/HexCoverings/search.jsonl"
  "HexCoverings|hexcoverings_emit_fixtures|scripts/oracle/coverings_cvc5.py|conformance-fixtures/HexCoverings/search.jsonl"
  "HexCoverings|hexcoverings_emit_fixtures|scripts/oracle/coverings_flint.py|conformance-fixtures/HexCoverings/search.jsonl"
  "HexCoverings|hexcoverings_emit_fixtures|scripts/oracle/coverings_refutation_flint.py|conformance-fixtures/HexCoverings/refutations.jsonl"
  "HexVirtualSubst|hexvirtualsubst_emit_fixtures|scripts/oracle/virtual_subst_z3.py|conformance-fixtures/HexVirtualSubst/elim.jsonl"
  # Pinned Redlog (REDUCE CSL snapshot), installed by
  # scripts/oracle/setup_virtual_subst_redlog.sh: required under
  # HEX_REQUIRE_ORACLES=1. It is the only checker of the `local` fixture of the
  # seeded eliminations pinned Z3 does not decide (#12201), every record of
  # which it must decide.
  "HexVirtualSubst|hexvirtualsubst_emit_fixtures|scripts/oracle/virtual_subst_redlog.py|conformance-fixtures/HexVirtualSubst/elim.jsonl"
  "HexVirtualSubst|hexvirtualsubst_emit_fixtures|scripts/oracle/virtual_subst_redlog.py|conformance-fixtures/HexVirtualSubst/local.jsonl"
  # The AFP Virtual_Substitution export: `if_available` (a missing install is a SKIP).
  "HexVirtualSubst|hexvirtualsubst_emit_fixtures|scripts/oracle/virtual_subst_isabelle.py|conformance-fixtures/HexVirtualSubst/elim.jsonl"
  "HexCAD|hexcad_emit_fixtures|scripts/oracle/cad_z3.py|conformance-fixtures/HexCAD/qe.jsonl"
  "HexOrderedFn|hexorderedfn_emit_real_fixtures|scripts/oracle/ordered_fn_real.py|conformance-fixtures/HexOrderedFn/real.jsonl"
  # SymPy backed
  "HexKronecker|hexkronecker_emit_fixtures|scripts/oracle/kronecker_sympy.py|conformance-fixtures/HexKronecker/identities.jsonl"
  "HexPolyDet|hexpolydet_emit_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexPolyDet/det.jsonl"
  "HexBareiss|hexbareiss_emit_carrier_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexBareiss/carriers.jsonl"
  "HexDeterminant|hexdeterminant_emit_carrier_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexDeterminant/carriers.jsonl"
  "HexCharPoly|hexcharpoly_emit_carrier_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexCharPoly/carriers.jsonl"
  "HexDet|hexdet_emit_carrier_fixtures|scripts/oracle/matrix_carriers.py|conformance-fixtures/HexDet/carriers.jsonl"
  "HexRationalFn|hexrationalfn_emit_fixtures|scripts/oracle/rationalfn_sympy.py|conformance-fixtures/HexRationalFn/rationalfn.jsonl"
  "HexMvPoly|hexmvpoly_emit_fixtures|scripts/oracle/mvpoly_sympy.py|conformance-fixtures/HexMvPoly/mvpoly.jsonl"
  "HexDeterminantalIdeal|hexdeterminantalideal_emit_fixtures|scripts/oracle/detideal_sympy.py|conformance-fixtures/HexDeterminantalIdeal/detideal.jsonl"
  "HexTruncatedSeries|hextruncatedseries_emit_fixtures|scripts/oracle/series_sympy.py|conformance-fixtures/HexTruncatedSeries/series.jsonl"
  "HexSparsePoly|hexsparsepoly_emit_fixtures|scripts/oracle/sparsepoly_sympy.py|conformance-fixtures/HexSparsePoly/sparsepoly.jsonl"
  "HexModular|hexmodular_emit_fixtures|scripts/oracle/modular_sympy.py|conformance-fixtures/HexModular/modular.jsonl"
  "HexPolyZGcd|hexpolyzgcd_emit_fixtures|scripts/oracle/zgcd_sympy.py|conformance-fixtures/HexPolyZGcd/zgcd.jsonl"
  "HexMvGcd|hexmvgcd_emit_fixtures|scripts/oracle/mvgcd_sympy.py|conformance-fixtures/HexMvGcd/mvgcd.jsonl"
  "HexMvHensel|hexmvhensel_emit_fixtures|scripts/oracle/mvhensel_sympy.py|conformance-fixtures/HexMvHensel/mvhensel.jsonl"
  "HexMvFactor|hexmvfactor_emit_fixtures|scripts/oracle/mvfactor_sympy.py|conformance-fixtures/HexMvFactor/mvfactor.jsonl"
  "HexPolySmith|hexpolysmith_emit_fixtures|scripts/oracle/polymatrix.py|conformance-fixtures/HexPolySmith/smith.jsonl"
  # python-flint + PARI backed
  "HexResultant|hexresultant_emit_fixtures|scripts/oracle/resultant_flint_pari.py|conformance-fixtures/HexResultant/resultant.jsonl"
  # PARI backed
  "HexHensel|hexhensel_emit_fixtures|scripts/oracle/hensel_pari.py|conformance-fixtures/HexHensel/hensel.jsonl"
  "HexPrimality|hexprimality_emit_fixtures|scripts/oracle/primality_pari.py|conformance-fixtures/HexPrimality/primality.jsonl"
  "HexPrimality|hexprimality_squfof_measure|scripts/oracle/primality_squfof.py|conformance-fixtures/HexPrimality/squfof-corpus.jsonl"
  "HexECPP|hexecpp_emit_fixtures|scripts/oracle/ecpp_pari.py|conformance-fixtures/HexECPP/ecpp.jsonl"
  "HexECPP|hexecpp_emit_class_polynomials|scripts/oracle/ecpp_class_polynomials.py|conformance-fixtures/HexECPP/class-polynomials.jsonl"
  "HexIntFactor|hexintfactor_emit_fixtures|scripts/oracle/intfactor_pari.py|conformance-fixtures/HexIntFactor/intfactor.jsonl"
  "HexNumberField|hexnumberfield_emit_fixtures|scripts/oracle/number_field_flint_pari.py|conformance-fixtures/HexNumberField/number_field.jsonl"
  "HexNumberFieldTower|hexnumberfieldtower_emit_fixtures|scripts/oracle/number_field_tower_pari.py|conformance-fixtures/HexNumberFieldTower/number_field_tower.jsonl"
  # Exact Python integer/Fraction formula evaluation
  "HexRealFormula|hexrealformula_emit_fixtures|scripts/oracle/real_formula.py|conformance-fixtures/HexRealFormula/formula.jsonl"
  "HexRealClosure|hexrealclosure_trivial_conformance|scripts/oracle/real_closure_trivial.py|conformance-fixtures/HexRealClosure/trivial.jsonl"
  "HexRealClosure|hexrealclosure_number_field_conformance|scripts/oracle/real_closure_number_field.py|conformance-fixtures/HexRealClosure/number-field.jsonl"
  "HexRealClosure|hexrealclosure_number_field_samples|scripts/oracle/real_closure_number_field_samples.py|conformance-fixtures/HexRealClosure/number-field-samples.jsonl"
  "HexRealClosure|hexrealclosure_bytes_conformance|scripts/oracle/real_closure_bytes.py|conformance-fixtures/HexRealClosure/bytes.jsonl"
  "HexRealClosure|hexrealclosure_basic_conformance|scripts/oracle/real_closure_basic.py|conformance-fixtures/HexRealClosure/basic.jsonl"
  "HexRealClosure|hexrealclosure_rioboo_conformance|scripts/oracle/real_closure_rioboo.py|conformance-fixtures/HexRealClosure/rioboo.jsonl"
  "HexRealClosure|hexrealclosure_strz_conformance|scripts/oracle/real_closure_strz.py|conformance-fixtures/HexRealClosure/strz.jsonl"
  "HexRealClosure|hexrealclosure_root_format_conformance|scripts/oracle/real_closure_root_format.py|conformance-fixtures/HexRealClosure/root-format.jsonl"

  "HexRealClosure|hexrealclosure_repr_conformance|scripts/oracle/real_closure_repr.py|conformance-fixtures/HexRealClosure/repr.jsonl"
  "HexRealClosure|hexrealclosure_bounds_conformance|scripts/oracle/real_closure_bounds.py|conformance-fixtures/HexRealClosure/bounds.jsonl"
  "HexRealClosure|hexrealclosure_deflation_conformance|scripts/oracle/real_closure_deflation.py|conformance-fixtures/HexRealClosure/deflation.jsonl"
  "HexRealClosure|hexrealclosure_isolation_conformance|scripts/oracle/real_closure_isolation.py|conformance-fixtures/HexRealClosure/isolation.jsonl"
  "HexRealClosure|hexrealclosure_policy_conformance|scripts/oracle/real_closure_policies.py|conformance-fixtures/HexRealClosure/policies.jsonl"
  "HexRealClosure|hexrealclosure_sample_conformance|scripts/oracle/real_closure_samples.py|conformance-fixtures/HexRealClosure/samples.jsonl"
  "HexRealClosure|hexrealclosure_samples_bench|scripts/oracle/real_closure_sample_measurements.py|conformance-fixtures/HexRealClosure/sample-measurements.jsonl"
  "HexRealClosure|hexrealclosure_trivial_bench|scripts/oracle/real_closure_trivial_measurements.py|conformance-fixtures/HexRealClosure/trivial-measurements.jsonl"
  "HexRealClosure|hexrealclosure_trivial_bench|scripts/oracle/real_closure_trivial_measurements.py|conformance-fixtures/HexRealClosure/trivial-distinct.jsonl"
  "HexRealClosure|hexrealclosure_normalization_bench|scripts/oracle/real_closure_normalization.py|conformance-fixtures/HexRealClosure/normalization.jsonl"
  "HexRealClosure|hexrealclosure_phase4|scripts/oracle/real_closure_metitarski_scaling.py|conformance-fixtures/HexRealClosure/metitarski-scaling.jsonl"
  "HexRealClosure|hexrealclosure_replay_size|scripts/oracle/real_closure_replay_size.py|conformance-fixtures/HexRealClosure/replay-size.jsonl"
  "HexRealClosure|hexrealclosure_nested_normalization|scripts/oracle/real_closure_nested_normalization.py|conformance-fixtures/HexRealClosure/nested-normalization.jsonl"
  "HexRealClosure|hexrealclosure_nested_normalization|scripts/oracle/real_closure_nested_normalization.py|conformance-fixtures/HexRealClosure/monic-normalization.jsonl"
  # Exact Python integer/Fraction Cartesian enumeration
  "HexLatticeEnum|hexlatticeenum_emit_fixtures|scripts/oracle/lattice_enum.py|conformance-fixtures/HexLatticeEnum/latticeenum.jsonl"
  # Conway tables backed
  "HexConway|hexconway_emit_fixtures|scripts/oracle/conway_luebeck.py|conformance-fixtures/HexConway/conway.jsonl"
  # pinned external nauty 2.9.3 backed (vendored source, project shim)
  "HexGraphIso|hexgraphiso_emit_fixtures|scripts/oracle/graphiso_nauty.py|conformance-fixtures/HexGraphIso/graphiso.jsonl"
  "HexGraphIso|hexgraphiso_emit_sparse|scripts/oracle/graphiso_nauty.py|conformance-fixtures/HexGraphIso/sparse.jsonl"
  # GAP 4.x, required for permutation-group conformance
  "HexPermGroup|hexpermgroup_emit_fixtures|scripts/oracle/perm_group_gap.py|conformance-fixtures/HexPermGroup/permgroup.jsonl"
)

if [ "${1:-}" = "--list" ]; then
  printf '%s\n' "${ORACLES[@]}"
  exit 0
fi

library_selected() {
  local wanted="$1"
  [ -z "${HEX_LIBRARY_FILTER:-}" ] || [[ " $HEX_LIBRARY_FILTER " == *" $wanted "* ]]
}

emit_skipped() {
  [[ " ${HEX_ORACLE_SKIP_EMITS:-} " == *" $1 "* ]]
}

if [ -z "${HEX_LIBRARY_FILTER:-}" ]; then
  echo "Oracle library filter: all libraries (no filter)"
else
  echo "Oracle library filter: $HEX_LIBRARY_FILTER"
fi
if [ -n "${HEX_ORACLE_SKIP_EMITS:-}" ]; then
  echo "Oracle tuples skipped by emit executable: $HEX_ORACLE_SKIP_EMITS"
fi

# Local development may intentionally run only the installed comparators, but
# release CI must never turn a missing oracle dependency into a green `SKIP`.
# Preflight the required oracle dependency families before emitting any fixtures so a
# broken installation fails early and unambiguously.
if [ "$mode" != "--build-only" ] && [ "${HEX_REQUIRE_ORACLES:-0}" = "1" ]; then
  if ! command -v gap >/dev/null 2>&1; then
    echo "FAIL: required GAP oracle is unavailable" >&2
    exit 1
  fi
  if ! python3 - <<'PY'
import flint
import cypari2
import conway_polynomials
import sympy
import z3
PY
  then
    echo "FAIL: required oracle dependencies are unavailable" >&2
    exit 1
  fi
  if ! python3 scripts/oracle/real_algebraic_flint.py --preflight --require-oracles; then
    echo "FAIL: required real-algebraic oracle capabilities are unavailable" >&2
    exit 1
  fi
fi

# Skipped tuples are still built (compile coverage), just not run.
FILTERED_ORACLES=()
BUILD_ORACLES=()
for entry in "${ORACLES[@]}"; do
  IFS='|' read -r lib emit _ _ <<<"$entry"
  if library_selected "$lib"; then
    BUILD_ORACLES+=("$entry")
    if ! emit_skipped "$emit"; then
      FILTERED_ORACLES+=("$entry")
    fi
  fi
done

failed=0

# One combined build of every emit executable: parallel `lake exe`
# invocations would contend on the Lake build lock, and one build
# parallelizes internally anyway.
emits=()
for entry in "${BUILD_ORACLES[@]}"; do
  IFS='|' read -r _ emit _ _ <<<"$entry"
  emits+=("$emit")
done
if library_selected HexGroebner; then
  emits+=("hexgroebner_compute" "hexgroebner_compute_full" "hexgroebner_sample" "hexgroebner_sample_full" "hexgroebner_sampling_checks")
fi
if library_selected HexRealClosure; then
  emits+=("hexrealclosure_trivial_tests")
fi
if library_selected HexRealClosure || library_selected HexSignDet; then
  emits+=("hexrealclosure_codec_bytes")
fi
if [ "${#emits[@]}" -gt 0 ] && ! lake build "${emits[@]}"; then
  echo "FAIL: building emit executables" >&2
  exit 1
fi
if [ "$mode" = "--build-only" ]; then
  exit 0
fi

run_tuple() {
  local entry="$1"
  local index="$2"
  local lib emit oracle fixture
  IFS='|' read -r lib emit oracle fixture <<<"$entry"
  local fresh="$work_dir/${lib}-${index}-fresh.jsonl"

  echo
  echo "=========================================================="
  echo ">>> $lib :: emit=$emit oracle=$oracle"
  echo "=========================================================="

  # The byte-parser oracle supplies untrusted inputs to the compiled driver.
  if [ "$oracle" = "scripts/oracle/sign_det_json_bytes.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_sign_det_json_bytes ||
        ! python3 "$oracle" --check "$fixture" --exe ".lake/build/bin/$emit" ||
        ! python3 scripts/oracle/sign_det_json_stress.py --ci --exe ".lake/build/bin/$emit"; then
      echo "FAIL: $lib :: integer-only JSON byte conformance"
      return 1
    fi
    echo "OK: $lib :: integer-only JSON byte conformance"
    return 0
  fi

  # This compiled-input oracle runs the committed corpus through the measured
  # native executable; its input fixture is checked by independent division.
  if [ "$oracle" = "scripts/oracle/primality_squfof.py" ]; then
    if ! python3 "$oracle" --exe ".lake/build/bin/$emit" --corpus "$fixture"; then
      echo "FAIL: $lib :: SQUFOF divisor oracle reported a divergence"
      return 1
    fi
    echo "OK: $lib"
    return 0
  fi

  local emit_command=(".lake/build/bin/$emit")
  if [ "$fixture" = "conformance-fixtures/HexRealClosure/monic-normalization.jsonl" ]; then
    emit_command=(env LEAN_ABORT_ON_PANIC=1 "${emit_command[@]}" monic)
  fi
  if [ "$fixture" = "conformance-fixtures/HexRealClosure/trivial-distinct.jsonl" ]; then
    emit_command+=(emit-distinct)
  fi
  if [ "$fixture" = "conformance-fixtures/HexCoverings/refutations.jsonl" ]; then
    emit_command+=(refutations)
  fi
  if [ "$fixture" = "conformance-fixtures/HexVirtualSubst/local.jsonl" ]; then
    emit_command+=(local)
  fi
  if [ "$oracle" = "scripts/oracle/real_closure_trivial.py" ]; then
    # Operational CI bound; manual validation retains the complete driver
    # without a limit. This does not set a scientific performance budget.
    if timeout 3600 env LEAN_ABORT_ON_PANIC=1 .lake/build/bin/hexrealclosure_trivial_tests; then
      :
    else
      local native_status=$?
      if [ "$native_status" -eq 124 ]; then
        echo "TIMEOUT: native rational-tower backend differential tests exceeded 3600 seconds" >&2
      else
        echo "FAIL: native rational-tower backend differential tests (exit $native_status)" >&2
      fi
      return 1
    fi
    emit_command=(env LEAN_ABORT_ON_PANIC=1 "${emit_command[@]}")
  fi
  if [ "$oracle" = "scripts/oracle/real_closure_basic.py" ] ||
      [ "$oracle" = "scripts/oracle/real_closure_rioboo.py" ] ||
      [ "$oracle" = "scripts/oracle/real_closure_strz.py" ] ||
      [ "$oracle" = "scripts/oracle/real_closure_trivial_measurements.py" ] ||
      [ "$emit" = "hexrealclosure_replay_size" ]; then
    emit_command=(env LEAN_ABORT_ON_PANIC=1 "${emit_command[@]}")
  fi
  if ! "${emit_command[@]}" >"$fresh"; then
    echo "FAIL: $lib :: $emit exited non-zero"
    return 1
  fi

  if ! diff -u "$fixture" "$fresh"; then
    echo "FAIL: $lib :: fresh emission diverges from committed fixture"
    return 1
  fi
  # A `-` oracle marks a `local`-profile fixture: CI checks only its freshness,
  # under its own tag and summary line, never as an oracle check.
  if [ "$oracle" = "-" ]; then
    echo "FRESH-ONLY: $lib :: $fixture is fresh (local-profile oracle not run; see #12201)"
    echo "$lib :: $fixture" >"$work_dir/fresh-${index}"
    return 0
  fi

  # The kernel replay modules embed exported certificates; regenerate them from
  # the case names recorded in their headers and compare.
  if [ "$lib" = "HexCoverings" ]; then
    local mode_name module names
    for mode_name in models refutations; do
      module="conformance/HexCoverings/Kernel${mode_name^}.lean"
      names=$(sed -n "s/^\`hexcoverings_emit_fixtures lean-$mode_name \(.*\)\`.*/\1/p" "$module")
      if [ -z "$names" ] ||
          ! ".lake/build/bin/$emit" "lean-$mode_name" $names | diff -u "$module" -; then
        echo "FAIL: $lib :: $module diverges from a fresh export"
        return 1
      fi
    done
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_repr.py" ]; then
    local repr_fresh="$work_dir/HexRealClosure-ReprChecks.lean"
    if ! python3 "$oracle" --lean-checks "$fresh" >"$repr_fresh" ||
        ! diff -u conformance/HexRealClosure/ReprChecks.lean "$repr_fresh"; then
      echo "FAIL: $lib :: printed Lean reconstruction checks differ from the compiled fixture"
      return 1
    fi
  fi

  if [ "$lib" = "HexRealAlgebraic" ]; then
    local repr_fresh="$work_dir/HexRealAlgebraic-ReprChecks.lean"
    if ! ".lake/build/bin/$emit" --repr >"$repr_fresh" ||
        ! diff -u conformance/HexRealAlgebraic/ReprChecks.lean "$repr_fresh"; then
      echo "FAIL: $lib :: generated Lean Repr checks differ from the compiled fixture"
      return 1
    fi
    if ! python3 -m unittest scripts.oracle.test_real_algebraic_flint; then
      echo "FAIL: $lib :: oracle rejection tests failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/matrix_carriers.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_matrix_carriers; then
      echo "FAIL: $lib :: carrier oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/groebner_matrix.py" ]; then
    if ! bash scripts/ci/check_groebner_rows.sh; then
      echo "FAIL: $lib :: native row-update paths failed"
      return 1
    fi
    if ! python3 -m unittest scripts.oracle.test_groebner_matrix; then
      echo "FAIL: $lib :: matrix oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/groebner_division.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_groebner_division; then
      echo "FAIL: $lib :: division oracle rejection checks failed"
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/groebner_extension.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_groebner_extension; then
      echo "FAIL: $lib :: extension-field oracle rejection checks failed"
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/groebner_sympy.py" ]; then
    if ! .lake/build/bin/hexgroebner_sampling_checks ||
        ! python3 scripts/ci/check_groebner_sampling.py ||
        ! python3 scripts/ci/check_groebner_initialization.py --require-pinned --default .lake/build/bin/hexgroebner_sample --reference .lake/build/bin/hexgroebner_sample_full; then
      echo "FAIL: HexGroebner :: sampled candidate/certification conformance"
      return 1
    fi
    if ! python3 scripts/ci/check_groebner_initialization.py --require-pinned ||
        ! python3 scripts/ci/check_groebner_driver.py ||
        ! python3 scripts/ci/check_groebner_handover.py; then
      echo "FAIL: HexGroebner :: standalone candidate driver conformance"
      return 1
    fi
    if ! python3 -m unittest scripts.oracle.test_groebner_sympy scripts.oracle.test_groebner_singular \
        scripts.bench.test_groebner_capsule scripts.bench.test_groebner_corpus \
        scripts.bench.test_groebner_cli_measure scripts.bench.test_groebner_comparators; then
      echo "FAIL: $lib :: Groebner oracle rejection checks failed"
      return 1
    fi
    if ! python3 scripts/bench/groebner_corpus_report.py \
        --archive reports/bench-results/raw/f4-fixed-corpus-v2.tar.xz \
        --report reports/bench-results/hexgroebner-corpus.md --check --current ||
        ! python3 scripts/bench/groebner_corpus_report.py \
        --archive reports/bench-results/raw/f4-fixed-corpus-v3.tar.xz \
        --report reports/bench-results/hexgroebner-corpus-v3.md --check --current; then
      echo "FAIL: $lib :: fixed Groebner corpus validation failed"
      return 1
    fi
    if ! python3 -m unittest scripts.bench.test_groebner_parts scripts.bench.test_groebner_sparse_basis; then
      echo "FAIL: $lib :: scientific capsule parts validation failed"
      return 1
    fi
    if ! python3 -m unittest scripts.bench.test_groebner_cactus scripts.bench.test_groebner_translated ||
        ! python3 scripts/bench/groebner_cactus.py render --check; then
      echo "FAIL: $lib :: F4 cactus plot is stale or its records are invalid"
      return 1
    fi
    # Archived-measurement replays are pure functions of the archives listed
    # in reports/bench-results/raw/MANIFEST.tsv (fetched by
    # scripts/bench/fetch_raw.py), reports and checkers; CI sets
    # HEX_GROEBNER_EVIDENCE=false on pull requests that change none of those
    # inputs. Unset means replay.
    if [ "${HEX_GROEBNER_EVIDENCE:-true}" = false ]; then
      echo "SKIP: $lib :: archived F4 evidence replays (inputs unchanged in this pull request)"
    else
      if ! python3 scripts/bench/groebner_sparse_report.py \
          --archive reports/bench-results/raw/f4-sparse-production-5fd07b982681.tar.xz \
          --experiments reports/bench-results/raw/f4-sparse-experiments-e36a6d3dba87.tar.xz \
          --heldout reports/bench-results/raw/f4-sparse-heldout-5fd07b982681.parts.json \
          --report reports/bench-results/hexgroebner-sparse.md --check; then
        echo "FAIL: $lib :: sparse F2 measured-snapshot evidence replay failed"
        return 1
      fi
      if ! python3 scripts/bench/groebner_buffers_report.py \
          --archive reports/bench-results/raw/f4-sparse-buffers-45745225e6b0.tar.xz \
          --heldout reports/bench-results/raw/f4-buffer-heldout-45745225e6b0.parts.json \
          --report reports/bench-results/hexgroebner-buffers.md --check; then
        echo "FAIL: $lib :: sparse buffer evidence replay failed"
        return 1
      fi
      if ! python3 scripts/bench/groebner_scatter_report.py \
          --archive reports/bench-results/raw/f4-wide-production-8b78fab53166.parts.json \
          --heldout reports/bench-results/raw/f4-wide-heldout-8b78fab53166.parts.json \
          --report reports/bench-results/hexgroebner-wide-prime.md --check; then
        echo "FAIL: $lib :: wide-prime measured-snapshot evidence replay failed"
        return 1
      fi
      if ! python3 scripts/bench/groebner_prime_report.py \
          --archive reports/bench-results/raw/f4-prime-current-c4cb8197a53d.tar.xz \
          --replay reports/bench-results/raw/f4-delayed-m31-replay-fa4f77c3cf24.tar.xz \
          --report reports/bench-results/hexgroebner-prime.md --check --snapshot; then
        echo "FAIL: $lib :: delayed prime-field evidence replay failed"
        return 1
      fi
      if ! python3 scripts/bench/groebner_delayed_report.py \
          --archive reports/bench-results/raw/f4-delayed-p16-5d76c73aac25.tar.xz \
          --replay reports/bench-results/raw/f4-delayed-replay-11e6d0100e34.tar.xz \
          --audit reports/bench-results/raw/f4-delayed-config-dd9d311285d9.tar.xz \
          --report reports/bench-results/hexgroebner-delayed.md --check; then
        echo "FAIL: $lib :: historical small-prime evidence replay failed"
        return 1
      fi
    fi
  fi

  if [ "$oracle" = "scripts/oracle/sturm_flint.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_sturm_flint; then
      echo "FAIL: $lib :: oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/sign_det_flint.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_sign_det_flint; then
      echo "FAIL: $lib :: oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/sign_det_common_fields.py" ] ||
      [ "$oracle" = "scripts/oracle/sign_det_field_signs.py" ]; then
    local test_class=CommonFieldOracle
    if [ "$oracle" = "scripts/oracle/sign_det_field_signs.py" ]; then
      test_class=FieldSignOracle
    fi
    if ! python3 -m unittest "scripts.oracle.test_sign_det_common_fields.$test_class"; then
      echo "FAIL: $lib :: common-field oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/sign_det_z3.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_sign_det_z3; then
      echo "FAIL: $lib :: infinitesimal oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/sign_det_nested_z3.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_sign_det_nested_z3; then
      echo "FAIL: $lib :: nested-field oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_trivial.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_trivial; then
      echo "FAIL: native trivial-root oracle mutation tests" >&2
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/real_closure_bounds.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_bounds; then
      echo "FAIL: $lib :: finite-bound oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_metitarski_scaling.py" ]; then
    if ! HEX_METI_COUNTS_DRIVER=".lake/build/bin/$emit" python3 -m unittest scripts.bench.test_meti_counts \
        scripts.bench.test_meti_counts_observer scripts.bench.test_meti_capture \
        scripts.bench.test_meti_archive scripts.bench.test_meti_mode; then
      echo "FAIL: $lib :: MetiTarski counter protocol tests failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_normalization.py" ]; then
    if ! ".lake/build/bin/$emit" verify; then
      echo "FAIL: $lib :: normalization exact-result hashes failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_policies.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_policies; then
      echo "FAIL: $lib :: RootSet policy oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_isolation.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_isolation; then
      echo "FAIL: $lib :: isolation completion oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$fixture" = "conformance-fixtures/HexRealClosure/trivial-measurements.jsonl" ]; then
    if ! env LEAN_ABORT_ON_PANIC=1 ".lake/build/bin/$emit" verify ||
        ! python3 -m unittest scripts.oracle.test_real_closure_trivial_measurements \
        scripts.bench.test_analyze_real_closure_trivial scripts.bench.test_real_closure_order; then
      echo "FAIL: $lib :: rational route oracle rejection tests"
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/real_closure_sample_measurements.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_sample_measurements \
        scripts.bench.test_analyze_real_closure_samples; then
      echo "FAIL: $lib :: matched sample oracle rejection tests"
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/real_closure_samples.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_samples; then
      echo "FAIL: $lib :: section/sector sample oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/real_closure_deflation.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_real_closure_deflation; then
      echo "FAIL: $lib :: exact-deflation oracle rejection checks failed"
      return 1
    fi
  fi

  if [ "$oracle" = "scripts/oracle/ordered_fn_z3.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_ordered_fn_z3; then
      echo "FAIL: $lib :: ordered-function oracle rejection checks failed"
      return 1
    fi
  fi
  if [ "$oracle" = "scripts/oracle/ordered_fn_real.py" ]; then
    if ! python3 -m unittest scripts.oracle.test_ordered_fn_real; then
      echo "FAIL: $lib :: ordered-function oracle rejection checks failed"
      return 1
    fi
  fi

  local oracle_args=()
  case "$oracle" in
    *primality_pari.py|*virtual_subst_redlog.py)
      if [ "${HEX_REQUIRE_ORACLES:-0}" = "1" ]; then
        oracle_args=(--require-oracles)
      fi
      ;;
    *conway_luebeck.py)
      if [ "${HEX_REQUIRE_ORACLES:-0}" = "1" ]; then
        oracle_args=(--require-conway-polynomials)
      else
        # The committed Lübeck cache is always checked. Locally, add the
        # package-backed leg when available and report a clean SKIP otherwise.
        oracle_args=(--check-conway-polynomials)
      fi
      ;;
  esac

  if [ "$fixture" = "conformance-fixtures/HexRealClosure/trivial-distinct.jsonl" ]; then
    oracle_args+=(--suite distinct)
  fi
  # Every record of the `local` fixture must be decided (#12201). The records
  # carry `"profile": "local"`, which the oracle enforces under either profile;
  # release CI also names the profile. Locally, a missing Redlog still SKIPs.
  if [ "$fixture" = "conformance-fixtures/HexVirtualSubst/local.jsonl" ] &&
      [ "${HEX_REQUIRE_ORACLES:-0}" = "1" ]; then
    oracle_args+=(--profile local)
  fi
  local oracle_out="$work_dir/${lib}-${index}-oracle.out"
  if ! python3 "$oracle" "${oracle_args[@]}" <"$fresh" | tee "$oracle_out"; then
    echo "FAIL: $lib :: oracle $oracle reported a divergence"
    return 1
  fi
  # An `if_available` oracle that is not installed prints a single `SKIP` line;
  # record it for the summary rather than reporting the tuple as checked.
  if [ "$(grep -c . "$oracle_out")" = 1 ] && grep -q '^SKIP ' "$oracle_out"; then
    echo "SKIP: $lib :: $oracle"
    echo "$lib :: $oracle" >"$work_dir/skip-${index}"
    return 0
  fi

  echo "OK: $lib"
}

run_one() {
  local entry="$1"
  local index="$2"
  local lib emit _oracle _fixture
  IFS='|' read -r lib emit _oracle _fixture <<<"$entry"
  local log="$work_dir/oracle-${index}.log"
  local start end elapsed rc
  start=$(date +%s)
  if run_tuple "$entry" "$index" >"$log" 2>&1; then rc=0; else rc=$?; fi
  end=$(date +%s)
  elapsed=$((end - start))
  printf 'TIMING: %s (%s) %ss\n' "$lib" "$emit" "$elapsed" >>"$log"
  return "$rc"
}

# The pool starts with HEX_ORACLE_JOBS workers. When HEX_ORACLE_WIDEN_FILE is
# set, it widens to HEX_ORACLE_WIDE_JOBS workers (and HEX_EMIT_JOBS to
# HEX_EMIT_WIDE_JOBS for tuples launched afterwards) once that file exists. CI
# uses this to stay narrow while the concurrently running bench verify, which
# has a wallclock cap, still needs the runner's CPUs.
jobs="${HEX_ORACLE_JOBS:-$(nproc)}"
wide_jobs="${HEX_ORACLE_WIDE_JOBS:-$jobs}"
widen_file="${HEX_ORACLE_WIDEN_FILE:-}"
widen() {
  jobs="$wide_jobs"
  if [ -n "${HEX_EMIT_WIDE_JOBS:-}" ]; then
    export HEX_EMIT_JOBS="$HEX_EMIT_WIDE_JOBS"
  fi
  echo "Oracle pool: widened to $jobs workers at ${SECONDS}s"
}
watcher=
if [ -n "$widen_file" ] && [ "$wide_jobs" -gt "$jobs" ]; then
  if [ -e "$widen_file" ]; then
    widen
  else
    # A child that exits when the file appears, so `wait -n` below wakes
    # for it exactly as it does for a finished tuple.
    (while [ ! -e "$widen_file" ]; do sleep 2; done) &
    watcher=$!
  fi
fi
running=0
declare -A index_of_pid status_of
reap() {
  local done_pid st
  if wait -n -p done_pid; then st=0; else st=$?; fi
  if [ -n "$watcher" ] && [ "$done_pid" = "$watcher" ]; then
    watcher=
    widen
    return
  fi
  status_of["${index_of_pid[$done_pid]}"]=$st
  running=$((running - 1))
}
for index in "${!FILTERED_ORACLES[@]}"; do
  entry="${FILTERED_ORACLES[$index]}"
  run_one "$entry" "$index" &
  index_of_pid[$!]="$index"
  running=$((running + 1))
  while [ "$running" -ge "$jobs" ]; do
    reap
  done
done
while [ "$running" -gt 0 ]; do
  reap
done
if [ -n "$watcher" ]; then
  kill "$watcher" 2>/dev/null || true
  wait "$watcher" 2>/dev/null || true
fi
for index in "${!FILTERED_ORACLES[@]}"; do
  if [ "${status_of[$index]:-1}" -ne 0 ]; then
    failed=1
  fi
  cat "$work_dir/oracle-${index}.log"
done

if [ "$failed" -ne 0 ]; then
  echo
  echo "Conformance: oracle run failed; see preceding markers for the libraries." >&2
  exit 1
fi

# Native context capacity covers the owning library and its JSON dependency.
if library_selected HexRealClosure || library_selected HexSignDet; then
  context_start=$SECONDS
  if ! (PYTHONPATH=scripts/oracle python3 -c \
      'from pathlib import Path; from sign_det_json_stress import check_stack; check_stack(Path(".lake/build/bin/hexrealclosure_codec_bytes"))' &&
      ulimit -s 8192 && LEAN_MAIN_USE_THREAD=0 LEAN_STACK_SIZE_KB=8192 \
      .lake/build/bin/hexrealclosure_codec_bytes 1000000); then
    echo "Conformance: native context codec capacity failed." >&2
    exit 1
  fi
  printf 'TIMING: HexRealClosure (hexrealclosure_codec_bytes) %ss\n' "$((SECONDS - context_start))"
fi

# Exercise the independent Lean/native binding in process against the same
# committed corpus: canonical forms on every record, and on every
# graphisoautos record the generators, orbits and group order hex-graph-iso
# emits. The executable is built by the shared build phase above;
# this adds only the FFI calls (about 0.1 s locally), not another elaboration.
if library_selected HexGraphIso && ! .lake/packages/NautyFFI/.lake/build/bin/nautyffi_tests; then
  echo "Conformance: in-process nauty-ffi fixture check failed." >&2
  exit 1
fi

skipped=$(cat "$work_dir"/skip-* 2>/dev/null || true)
if [ -n "$skipped" ]; then
  echo
  echo "Conformance: oracles skipped as not installed:"
  echo "$skipped" | sed 's/^/  /'
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
    { echo "Oracles skipped as not installed:"; echo "$skipped" | sed 's/^/- /'; } >>"$GITHUB_STEP_SUMMARY"
  fi
fi
fresh_only=$(cat "$work_dir"/fresh-* 2>/dev/null || true)
if [ -n "$fresh_only" ]; then
  echo
  echo "Conformance: local-profile fixtures checked for freshness only (no oracle run):"
  echo "$fresh_only" | sed 's/^/  /'
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
    { echo "Local-profile fixtures checked for freshness only (no oracle run):"
      echo "$fresh_only" | sed 's/^/- /'; } >>"$GITHUB_STEP_SUMMARY"
  fi
fi
echo
echo "Conformance: all oracles passed."
