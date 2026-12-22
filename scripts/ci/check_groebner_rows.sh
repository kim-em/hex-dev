#!/usr/bin/env bash
# Check bounded monomial operations, pair-installation plans, modular reduction,
# signature elimination bands, the interreduction lead scan, the decoded-row
# column remap, the packed interchange writer, signature exponent vectors, the
# signature rewriter scan, the reducer-index build, canonical-row validation,
# the native symbolic closure attempt and exact optional SIMD.
# The Lean conformance module checks the wrapper's ownership and aliasing.
set -euo pipefail
cd "$(dirname "$0")/../.."
row_probe_dir="$(mktemp -d)"
trap 'rm -rf "$row_probe_dir"' EXIT
row_probe_cc="${CC:-cc}"
for variant in native remainder; do
  row_probe_flags=(-O2 -std=c11 -Wall -Wextra -Werror)
  if [ "$variant" = remainder ]; then
    row_probe_flags+=(-DHEX_GROEBNER_NO_UINT128)
  fi
  if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
    row_probe_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
  fi
  "$row_probe_cc" "${row_probe_flags[@]}" HexGroebner/ffi/row_update_selftest.c -o "$row_probe_dir/$variant"
  "$row_probe_dir/$variant"
done
for variant in simd scalar; do
  row_probe_flags=(-O2 -std=c11 -Wall -Wextra -Werror)
  if [ "$variant" = scalar ]; then
    row_probe_flags+=(-DHEX_GROEBNER_NO_AVX2)
  fi
  if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
    row_probe_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
  fi
  "$row_probe_cc" "${row_probe_flags[@]}" HexGroebner/ffi/matrix_scan_selftest.c -o "$row_probe_dir/$variant"
  "$row_probe_dir/$variant"
  "$row_probe_cc" "${row_probe_flags[@]}" HexGroebner/ffi/matrix_avx512_selftest.c -o "$row_probe_dir/$variant-avx512"
  "$row_probe_dir/$variant-avx512"
done

# Compile the actual production helper in both native and bytewise modes.
# Unused FFI entry points are discarded; this standalone test needs no Lean runtime.
row_probe_sdk="$(lean --print-prefix)"
for variant in native portable; do
  row_probe_flags=(-O2 -std=c11 -Wall -Wextra -Werror -ffunction-sections -fdata-sections
    "-I$row_probe_sdk/include")
  if [ "$(uname)" = Darwin ]; then
    row_probe_flags+=(-Wl,-dead_strip)
  else
    row_probe_flags+=(-Wl,--gc-sections)
  fi
  if [ "$variant" = portable ]; then row_probe_flags+=(-U__BYTE_ORDER__); fi
  if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
    row_probe_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
    # Clang links its static sanitizer runtimes with --export-dynamic, which
    # keeps every exported Lean entry point alive past --gc-sections.
    if [ "$(uname)" != Darwin ]; then row_probe_flags+=(-Wl,--no-export-dynamic); fi
  fi
  "$row_probe_cc" "${row_probe_flags[@]}" HexGroebner/ffi/matrix_index_selftest.c -o "$row_probe_dir/index-$variant"
  "$row_probe_dir/index-$variant"
done

trie_probe_flags=(-O2 -std=c11 -Wall -Wextra -Werror)
if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
  trie_probe_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
fi
"$row_probe_cc" "${trie_probe_flags[@]}" HexGroebner/ffi/trie_selftest.c -o "$row_probe_dir/trie"
"$row_probe_dir/trie"
"$row_probe_cc" "${trie_probe_flags[@]}" HexGroebner/ffi/pair_install_selftest.c -o "$row_probe_dir/install"
"$row_probe_dir/install"
"$row_probe_cc" "${trie_probe_flags[@]}" -DHEX_GROEBNER_NO_AVX512 HexGroebner/ffi/pair_install_selftest.c \
  -o "$row_probe_dir/install-scalar"
"$row_probe_dir/install-scalar"
# Signature elimination bands (AVX-512 where available, scalar always) and
# masked syzygy sets, in native and bytewise byte order.
"$row_probe_cc" "${trie_probe_flags[@]}" HexGroebner/ffi/signature_selftest.c -o "$row_probe_dir/signature"
"$row_probe_dir/signature"
"$row_probe_cc" "${trie_probe_flags[@]}" -U__BYTE_ORDER__ HexGroebner/ffi/signature_selftest.c \
  -o "$row_probe_dir/signature-portable"
"$row_probe_dir/signature-portable"
# AVX-512BW canonical-row validation against the scalar specification, with
# guard pages after both arrays.
"$row_probe_cc" "${trie_probe_flags[@]}" HexGroebner/ffi/row_valid_selftest.c -o "$row_probe_dir/row-valid"
"$row_probe_dir/row-valid"

# Multithreaded matrix frames against the sequential frame, linked to the Lean
# runtime. HEX_GROEBNER_TSAN=1 adds a ThreadSanitizer build.
lean_prefix="$(lean --print-prefix)"
parallel_variants=(native avx2 scalar)
if [ "${HEX_GROEBNER_TSAN:-0}" = 1 ]; then parallel_variants+=(tsan); fi
for variant in "${parallel_variants[@]}"; do
  parallel_flags=(-O2 -std=c11 -Wall -Wextra -Werror -I"$lean_prefix/include")
  if [ "$variant" = scalar ]; then
    parallel_flags+=(-DHEX_GROEBNER_NO_AVX2)
  elif [ "$variant" = avx2 ]; then
    parallel_flags+=(-DHEX_GROEBNER_NO_AVX512)
  fi
  if [ "$variant" = tsan ]; then
    parallel_flags+=(-fsanitize=thread -fno-omit-frame-pointer)
  elif [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
    parallel_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
  fi
  "$row_probe_cc" "${parallel_flags[@]}" HexGroebner/ffi/matrix_parallel_selftest.c \
    -o "$row_probe_dir/parallel-$variant" -L"$lean_prefix/lib/lean" -lleanshared \
    -Wl,-rpath,"$lean_prefix/lib/lean" -lpthread
  ASAN_OPTIONS=detect_leaks=0 TSAN_OPTIONS=halt_on_error=1 "$row_probe_dir/parallel-$variant"
done

# Grouped GF(2^n) elimination at every row update level this machine has,
# against the sequential elimination; and the build without vector updates.
for variant in native portable; do
  extension_flags=(-O2 -std=c11 -Wall -Wextra -Werror -I"$lean_prefix/include")
  if [ "$variant" = portable ]; then extension_flags+=(-DHEX_GROEBNER_NO_EXTENSION_SIMD); fi
  if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
    extension_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
  fi
  "$row_probe_cc" "${extension_flags[@]}" HexGroebner/ffi/extension_group_selftest.c \
    -o "$row_probe_dir/extension-$variant" -L"$lean_prefix/lib/lean" -lleanshared \
    -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/extension-$variant"
done

# Certificate replay and quotient combination against a dense reference,
# linked to the Lean runtime.
certificate_flags=(-O2 -std=c11 -Wall -Wextra -Werror -I"$lean_prefix/include")
if [ "${HEX_GROEBNER_SANITIZE:-0}" = 1 ]; then
  certificate_flags+=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)
fi
"$row_probe_cc" "${certificate_flags[@]}" HexGroebner/ffi/certificate_native_selftest.c \
  HexGroebner/ffi/replay.c HexGroebner/ffi/combination.c HexGroebner/ffi/divide.c -o "$row_probe_dir/certificate" \
  -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
"$row_probe_dir/certificate"
# Interreduction lead scan against an independent model, in native and
# bytewise byte order and without AVX-512, linked to the Lean runtime.
for variant in native portable scalar; do
  leads_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then leads_flags+=(-U__BYTE_ORDER__); fi
  if [ "$variant" = scalar ]; then leads_flags+=(-DHEX_GROEBNER_NO_AVX512); fi
  "$row_probe_cc" "${leads_flags[@]}" HexGroebner/ffi/leads_selftest.c -o "$row_probe_dir/leads-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/leads-$variant"
done
# Decoded-row column remap against a bytewise model, in native and bytewise
# byte order, linked to the Lean runtime.
for variant in native portable; do
  remap_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then remap_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${remap_flags[@]}" HexGroebner/ffi/decode_remap_selftest.c -o "$row_probe_dir/remap-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/remap-$variant"
done
# Packed interchange writer against an independent `snprintf` rendering, in
# native and bytewise byte order, linked to the Lean runtime.
for variant in native portable; do
  encode_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then encode_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${encode_flags[@]}" HexGroebner/ffi/raw_encode_selftest.c -o "$row_probe_dir/encode-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/encode-$variant"
done
# Certified-exit kernels against transcriptions of their Lean references, with
# and without the AVX2 dot product.
for variant in simd portable; do
  exit_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then exit_flags+=(-DHEX_GROEBNER_NO_AVX2); fi
  "$row_probe_cc" "${exit_flags[@]}" HexGroebner/ffi/exit_kernels_selftest.c HexGroebner/ffi/exit_kernels.c \
    -o "$row_probe_dir/exit-$variant" -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/exit-$variant"
done
# Signature exponent-vector kernels against an independent model, in native
# and bytewise byte order, linked to the Lean runtime.
for variant in native portable; do
  vectors_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then vectors_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${vectors_flags[@]}" HexGroebner/ffi/vectors_selftest.c -o "$row_probe_dir/vectors-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/vectors-$variant"
done
# Native packed intern, owned products and product batches against an
# independent model of `internOwned`, in native and bytewise byte order, linked
# to the Lean runtime. `scripts/bench/groebner_close_mutants.py` records the
# index-probing mutants it kills.
for variant in native portable; do
  intern_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then intern_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${intern_flags[@]}" HexGroebner/ffi/intern_packed_selftest.c -o "$row_probe_dir/intern-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/intern-$variant"
done
# Native symbolic closure attempt against an independent model of
# `SymbolicMatrix.step`, in native and bytewise byte order, linked to the Lean
# runtime. `scripts/bench/groebner_close_mutants.py` records the mutants it kills.
for variant in native portable; do
  close_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then close_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${close_flags[@]}" HexGroebner/ffi/close_attempt_selftest.c -o "$row_probe_dir/close-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/close-$variant"
done
# Native reducer-row attempt against an independent model of
# `Signature.reducerStep`, in native and bytewise byte order, linked to the Lean
# runtime. `scripts/bench/groebner_close_mutants.py` records the mutants it kills.
for variant in native portable; do
  rows_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then rows_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${rows_flags[@]}" HexGroebner/ffi/reducer_rows_selftest.c -o "$row_probe_dir/reducer-rows-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/reducer-rows-$variant"
done
# Signature rewriter scan against an independent model, in native and
# bytewise byte order, linked to the Lean runtime.
for variant in native portable; do
  rewrite_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then rewrite_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${rewrite_flags[@]}" HexGroebner/ffi/rewrite_selftest.c -o "$row_probe_dir/rewrite-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/rewrite-$variant"
done
# Reducer-index build against an independent model, in native and bytewise
# byte order, linked to the Lean runtime.
for variant in native portable; do
  build_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then build_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${build_flags[@]}" HexGroebner/ffi/trie_build_selftest.c -o "$row_probe_dir/trie-build-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/trie-build-$variant"
done
# Signature row copies carved from frame chunks against their source rows, with
# every frame allocation released, in native and bytewise byte order, linked to
# the Lean runtime.
for variant in native portable; do
  rows_flags=("${certificate_flags[@]}")
  if [ "$variant" = portable ]; then rows_flags+=(-U__BYTE_ORDER__); fi
  "$row_probe_cc" "${rows_flags[@]}" HexGroebner/ffi/signature_rows_selftest.c -o "$row_probe_dir/signature-rows-$variant" \
    -L"$lean_prefix/lib/lean" -lleanshared -Wl,-rpath,"$lean_prefix/lib/lean"
  ASAN_OPTIONS=detect_leaks=0 "$row_probe_dir/signature-rows-$variant"
done
python3 scripts/ci/check_groebner_matrix.py
if [ "${HEX_GROEBNER_MATRIX_PROFILE:-regular}" = regular ]; then
  for matrix_profile in forced packed; do
    HEX_GROEBNER_NATIVE_LOG_DIR= \
      HEX_GROEBNER_MATRIX_PROFILE="$matrix_profile" HEX_GROEBNER_MATRIX_VARIANTS=Native \
      python3 scripts/ci/check_groebner_matrix.py
  done
fi
