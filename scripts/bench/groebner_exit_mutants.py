#!/usr/bin/env python3
"""Check that the certified-exit kernel selftest rejects every recorded mutant.

Each mutation changes one exact fragment of `ffi/exit_kernels.h` or
`ffi/exit_kernels.c`; the selftest is built with and without the AVX2 dot
product, and a mutant is killed when either build fails at run time. The
unmutated control must pass both builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FFI = ROOT/'HexGroebner/ffi'
MUTATIONS = [
    ('scalar-high-half', 'exit_kernels.h', '        hi += t >> 32;\n    }', '    }'),
    ('avx2-odd-lanes', 'exit_kernels.h',
     '        lo = _mm256_add_epi64(lo, _mm256_and_si256(odd, mask));\n', ''),
    ('fold-shift', 'exit_kernels.h', '(((hi % p) << 32) % p)', '(hi % p)'),
    ('quotient-branch', 'exit_kernels.h', 'if (m >= n) { free(work); return lp; }',
     'if (m > n) { free(work); return lp; }'),
    ('inverse-prefix', 'exit_kernels.h', 'low[k] = k < nI ? I[k] : 0;', 'low[k] = k + 1 < nI ? I[k] : 0;'),
    ('quotient-order', 'exit_kernels.h', 'quotient[k] = product[m - k];', 'quotient[k] = product[k];'),
    ('difference-sign', 'exit_kernels.h', '+ p - product[k]) % p', '+ product[k]) % p'),
    ('result-trim', 'exit_kernels.h', '    return exit_trim(result, lp);\n}', '    return lp;\n}'),
    ('series-length', 'exit_kernels.h', '        size_t len = N - j;', '        size_t len = N - j - (j > 0);'),
    ('euclid-remainder', 'exit_kernels.h', 'size_t nr = db - 1 < n0 ? db - 1 : n0;', 'size_t nr = db < n0 ? db : n0;'),
    ('fermat-exponent', 'exit_kernels.h', 'e = q - 2;', 'e = q - 1;'),
    ('dense-repeats', 'exit_kernels.c', 'dense[j] = (uint32_t)(((uint64_t)dense[j] + a) % p);',
     'dense[j] = (uint32_t)a;'),
    ('dense-wide-words', 'exit_kernels.c',
     'lean_array_get_core(u, k)) >> 32) return NULL;', 'lean_array_get_core(u, k)) >> 34) return NULL;'),
    ('narrow-words', 'exit_kernels.c', 'lean_array_get_core(u_obj, k)) < EXIT_NARROW;',
     'lean_array_get_core(u_obj, k)) < 2 * EXIT_NARROW;'),
    ('narrow-modulus', 'exit_kernels.c', 'int narrow = p <= EXIT_NARROW;', 'int narrow = p <= 2 * EXIT_NARROW;'),
    ('narrow-convolve', 'exit_kernels.h', 'if (p <= EXIT_NARROW) {', 'if (p <= 2 * EXIT_NARROW) {'),
    ('narrow-high-pair', 'exit_kernels.h', '        acc = _mm256_add_epi64(acc, _mm256_unpackhi_epi32(sum, zero));\n', ''),
    ('sequence-entry', 'exit_kernels.h', '        s[k] = u[0];\n        if (k < N)\n            for (size_t i = 0; i < nvars; ++i) sx[i * N + k] = exit_entry16',
     '        s[k] = u[N - 1];\n        if (k < N)\n            for (size_t i = 0; i < nvars; ++i) sx[i * N + k] = exit_entry16'),
    ('dense-wide-modulus', 'exit_kernels.c', 'p == 0 || p > ((uint64_t)1 << 32) ||',
     'p == 0 || p > ((uint64_t)1 << 33) ||'),
    ('series-wide-modulus', 'exit_kernels.c', 'p <= ((uint64_t)1 << 32);', 'p <= ((uint64_t)1 << 33);'),
    ('euclid-wide-modulus', 'exit_kernels.c', 'p < 2 || p > ((uint64_t)1 << 32)', 'p < 2 || p > ((uint64_t)1 << 33)'),
    ('iterate-size', 'exit_kernels.c', '            size = N;\n', ''),
    ('zero-modulus', 'exit_kernels.c', 'if (p == 0) acc += a * x;', 'if (p == 0) acc = 0;'),
    ('value-length', 'exit_kernels.c', 'uint64_t a = k < nv ? lean_unbox_uint64(lean_array_get_core(values, k)) : 0;',
     'uint64_t a = k < nv ? lean_unbox_uint64(lean_array_get_core(values, k)) : 1;'),
]


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--lean-prefix', default=None)
    args = p.parse_args()
    prefix = args.lean_prefix or subprocess.run(['lean', '--print-prefix'], check=True,
                                                capture_output=True, text=True).stdout.strip()
    args.output.mkdir(exist_ok=False)
    sources = {name: (FFI/name).read_text() for name in ['exit_kernels.h', 'exit_kernels.c']}
    copies = ['exit_kernels_selftest.c', 'matrix_simd.h']
    records = []
    for name, target, old, new in [('control', 'exit_kernels.h', '', ''), *MUTATIONS]:
        changed = dict(sources)
        if name != 'control':
            if sources[target].count(old) != 1 or new == old:
                raise ValueError('mutation must change one exact fragment: '+name)
            changed[target] = sources[target].replace(old, new)
        directory = args.output/name
        directory.mkdir()
        for file, text in changed.items():
            (directory/file).write_text(text)
        for file in copies:
            shutil.copy2(FFI/file, directory/file)
        record = dict(name=name, target=target, old=old, new=new,
                      source_sha256=hashlib.sha256(sources[target].encode()).hexdigest(), runs={})
        for variant, flags in [('simd', []), ('portable', ['-DHEX_GROEBNER_NO_AVX2'])]:
            binary = directory/('test-'+variant)
            command = [args.cc, '-O2', '-std=c11', '-Wall', '-Wextra', *flags, '-I', prefix+'/include',
                       str(directory/'exit_kernels_selftest.c'), str(directory/'exit_kernels.c'),
                       '-o', str(binary), '-L', prefix+'/lib/lean', '-lleanshared',
                       '-Wl,-rpath,'+prefix+'/lib/lean']
            with (directory/('compile-'+variant+'.log')).open('w') as log:
                compiled = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
            if compiled.returncode:
                raise RuntimeError('mutant did not compile: '+name)
            with (directory/('stdout-'+variant)).open('w') as out, \
                    (directory/('stderr-'+variant)).open('w') as err:
                try:
                    run = subprocess.run([str(binary)], stdout=out, stderr=err, preexec_fn=no_core,
                                         timeout=300)
                    code = run.returncode
                except subprocess.TimeoutExpired:
                    code = 'timeout'
            record['runs'][variant] = code
        records.append(record)
        (args.output/'status.json').write_text(json.dumps(records, indent=2)+'\n')
        codes = list(record['runs'].values())
        if name == 'control':
            if codes != [0, 0]:
                raise RuntimeError('control failed: '+str(codes))
        elif codes == [0, 0]:
            raise RuntimeError('mutant survived: '+name)
        print(name, record['runs'], flush=True)
    shutil.copy2(__file__, args.output/'collector.py')


if __name__ == '__main__':
    main()
