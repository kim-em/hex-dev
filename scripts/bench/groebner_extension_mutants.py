#!/usr/bin/env python3
"""Check that the extension elimination selftest rejects every recorded mutant
of the wide `GF(2^n)` path, 32 < n <= 63.

Each mutation changes one exact fragment of `ffi/extension_group.h` or
`ffi/extension_eliminate.c`; the selftest is built with and without the vector
row updates, and a mutant is killed when either build fails at run time. The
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
H, C = 'extension_group.h', 'extension_eliminate.c'
MUTATIONS = [
    ('clmul-high-half', H, 'h ^= i ? a >> (64 - i) : 0;', 'h ^= i > 1 ? a >> (64 - i) : 0;'),
    ('portable-first-entry', H,
     'for (size_t k = 1; k < len; k++) {\n        uint64_t lo, hi;\n        xg_clmul128(c',
     'for (size_t k = 2; k < len; k++) {\n        uint64_t lo, hi;\n        xg_clmul128(c'),
    ('portable-high-word', H, 'acc[2 * (size_t)cols[k] + 1] ^= hi;', '(void)hi;'),
    ('pclmul-selector', H, '(long long)vals[k]), 0x00);\n        __m128i *q = (__m128i *)(acc + 2',
     '(long long)vals[k]), 0x01);\n        __m128i *q = (__m128i *)(acc + 2'),
    ('pclmul-accumulate', H,
     '__m128i *q = (__m128i *)(acc + 2 * (size_t)cols[k]);\n        _mm_storeu_si128(q, _mm_xor_si128(_mm_loadu_si128(q), p));',
     '__m128i *q = (__m128i *)(acc + 2 * (size_t)cols[k]);\n        _mm_storeu_si128(q, p);'),
    ('pclmul-product-high', H, '*hi = (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(p, p));',
     '*hi = 0;'),
    ('reduce-mask', C, 'uint64_t x = lo & ((UINT64_C(1) << f->n) - 1);', 'uint64_t x = lo;'),
    ('reduce-high-shift', C, '(hi << (64 - f->n))', '(hi << (63 - f->n))'),
    ('fold-shift', C, 'unsigned shift = f->n + 4 * i;\n                uint64_t lo',
     'unsigned shift = f->n + 4 * i + 1;\n                uint64_t lo'),
    ('slow-reduce-carry', C, 'hi ^= s == 0 ? 0 : s < 64 ? irr >> (64 - s) : irr << (s - 64);',
     'hi ^= s < 64 ? 0 : irr << (s - 64);'),
    ('wide-threshold', C, 'if (n > 32) {\n        f->kind = CLMUL_WIDE;',
     'if (n > 33) {\n        f->kind = CLMUL_WIDE;'),
    ('degree-bound', C, 'read_nat(lean_ctor_get(F, 0), 64, &n)', 'read_nat(lean_ctor_get(F, 0), 65, &n)'),
    ('code-bound', C, 'prow_read(lean_array_get_core(targets, i), f.q, columns, 0, &rows_t[i])',
     'prow_read(lean_array_get_core(targets, i), 2 * f.q, columns, 0, &rows_t[i])'),
    ('field-mul-reduce', C, 'xg_clmul128(a, b, &lo, &hi);\n        return wide_reduce(f, lo, hi);',
     'xg_clmul128(a, b, &lo, &hi);\n        return wide_reduce(f, lo, 0);'),
    ('column-clear', C, 'acc[2 * col] = 0; acc[2 * col + 1] = 0;', 'acc[2 * col] = 0;'),
    ('target-lead', C, 'for (size_t k = 0; k < t->len; k++) acc[2 * (size_t)t->cols[k]] = t->vals[k];',
     'for (size_t k = 1; k < t->len; k++) acc[2 * (size_t)t->cols[k]] = t->vals[k];'),
    ('row-extent', C,
     'xg_wide(level, acc, r->cols, r->vals, r->len, c);\n                work += r->len;\n                if (r->cols[r->len - 1] > last) last = r->cols[r->len - 1];',
     'xg_wide(level, acc, r->cols, r->vals, r->len, c);\n                work += r->len;'),
    ('work-units', C, 'xg_wide(level, acc, r->cols, r->vals, r->len, c);\n                work += r->len;',
     'xg_wide(level, acc, r->cols, r->vals, r->len, c);\n                work += r->len - 1;'),
    ('scale-rows', C,
     'for (size_t k = 0; k < len; k++) values[k] = field_mul(&f, m, values[k]);\n                    work += len;\n                    if (provenance) {\n                        lean_object *op = lean_alloc_ctor(1, 2, 0);\n                        lean_ctor_set(op, 0, box_u64(node));\n                        lean_ctor_set(op, 1, box_u64(m));\n                        trace = lean_array_push(trace, op);\n                        node = base + ntrace++;\n                    }\n                }\n                prow_t',
     'for (size_t k = 1; k < len; k++) values[k] = field_mul(&f, m, values[k]);\n                    work += len;\n                    if (provenance) {\n                        lean_object *op = lean_alloc_ctor(1, 2, 0);\n                        lean_ctor_set(op, 0, box_u64(node));\n                        lean_ctor_set(op, 1, box_u64(m));\n                        trace = lean_array_push(trace, op);\n                        node = base + ntrace++;\n                    }\n                }\n                prow_t'),
    ('wide-values', C, 'prime_pivot(keys, values, len, ti, provenance, node, m, 0)',
     'prime_pivot(keys, values, len - (len > 1), ti, provenance, node, m, 0)'),
    ('packed-wide', C, 'if (f.q > (UINT64_C(1) << (8 * width))) { field_free(&f); return lean_box(0); }',
     'if (width < 4 && f.q > (UINT64_C(1) << (8 * width))) { field_free(&f); return lean_box(0); }'),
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
    sources = {name: (FFI/name).read_text() for name in [H, C]}
    for name, target, old, new in MUTATIONS:
        if sources[target].count(old) != 1 or new == old:
            raise ValueError('mutation must change one exact fragment: '+name)
    args.output.mkdir(exist_ok=False)
    copies = ['extension_group_selftest.c']
    records = []
    for name, target, old, new in [('control', H, '', ''), *MUTATIONS]:
        changed = dict(sources)
        if name != 'control':
            changed[target] = sources[target].replace(old, new)
        directory = args.output/name
        directory.mkdir()
        for file, text in changed.items():
            (directory/file).write_text(text)
        for file in copies:
            shutil.copy2(FFI/file, directory/file)
        record = dict(name=name, target=target, old=old, new=new,
                      source_sha256=hashlib.sha256(sources[target].encode()).hexdigest(), runs={})
        for variant, flags in [('native', []), ('portable', ['-DHEX_GROEBNER_NO_EXTENSION_SIMD'])]:
            binary = directory/('test-'+variant)
            command = [args.cc, '-O2', '-std=c11', '-Wall', '-Wextra', *flags, '-I', prefix+'/include',
                       str(directory/'extension_group_selftest.c'),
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
