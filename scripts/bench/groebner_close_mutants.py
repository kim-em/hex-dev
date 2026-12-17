#!/usr/bin/env python3
"""Check that the native closure attempt selftest rejects every recorded mutant.

Each mutation changes one exact fragment of `ffi/close_attempt.c`; the selftest
(`ffi/close_attempt_selftest.c`) is built against the mutated copy and a mutant
is killed when it fails at run time. The unmutated control must pass."""
import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FFI = ROOT/'HexGroebner/ffi'
MUTATIONS = [
    ('closed-cursor', '{++cursor;++steps;continue;}', '{++steps;continue;}'),
    ('choice-divides', 'if(divides) {reducer=(int64_t)rv;search=0;}', '{reducer=(int64_t)rv;search=0;}'),
    ('choice-coordinates', 'divides=read_le(arena+(a*arity+i)*width,width)<=read_le(arena+(m*arity+i)*width,width);',
     'divides=read_le(arena+(a*arity+i)*width,width)<=read_le(arena+(m*arity+i)*width,width)+1;'),
    ('choice-work', 'w=work+vars+1;', 'w=work;'),
    ('width-bound', 'if((width==1 && degree>255) || (width==2 && degree>65535)) break;', ''),
    ('monomial-bound', 'if(count+terms+1>=max_count) break;', 'if(count+terms+1>max_count) break;'),
    ('work-bound', 'if(w>max_work || need_work>max_work-w) break;',
     'if(w>max_work || need_work>max_work-w+1) break;'),
    ('byte-bound', 'need_bytes>packed-allocated-tb) break;', 'need_bytes>packed-allocated-tb+1) break;'),
    ('young-base', '''                    if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {
                        product=ep;lean_inc(ep);
                    }''', '''                    if(cl_same_bytes(lean_ctor_get(eb,0),gs)) {
                        product=ep;lean_inc(ep);
                    }'''),
    ('constant-quotient', 'if(qdeg==0) {product=g;lean_inc(g);}', 'if(qdeg==1) {product=g;lean_inc(g);}'),
    ('sugar', 'lean_nat_add(lean_ctor_get(elem,1),lean_box(qdeg))', 'lean_nat_add(lean_ctor_get(elem,1),lean_box(0))'),
    ('queue-push', '                    queue=lean_array_push(queue,lean_box(id));\n', ''),
    ('bitmap-mark', '                    target[id/8]|=mask;\n', ''),
    ('batch-start', 'for(size_t start=0;start<terms;start+=batch) {', 'for(size_t start=0;start+1<terms;start+=batch) {'),
    ('cursor-commit', 'lean_dec(cursor_o);cursor_o=lean_uint64_to_nat(cursor);', 'lean_dec(cursor_o);cursor_o=lean_uint64_to_nat(cursor+1);'),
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
    source = (FFI/'close_attempt.c').read_text()
    records = []
    for name, old, new in [('control', '', ''), *MUTATIONS]:
        text = source
        if name != 'control':
            if source.count(old) != 1 or new == old:
                raise ValueError('mutation must change one exact fragment: '+name)
            text = source.replace(old, new)
        directory = args.output/name
        shutil.copytree(FFI, directory, ignore=shutil.ignore_patterns('*.o'))
        (directory/'close_attempt.c').write_text(text)
        binary = directory/'test'
        command = [args.cc, '-O1', '-std=c11', '-Wall', '-Wextra', '-I', prefix+'/include',
                   str(directory/'close_attempt_selftest.c'), '-o', str(binary),
                   '-L', prefix+'/lib/lean', '-lleanshared', '-Wl,-rpath,'+prefix+'/lib/lean']
        with (directory/'compile.log').open('w') as log:
            if subprocess.run(command, stdout=log, stderr=subprocess.STDOUT).returncode:
                raise RuntimeError('mutant did not compile: '+name)
        with (directory/'stdout').open('w') as out, (directory/'stderr').open('w') as err:
            try:
                code = subprocess.run([str(binary)], stdout=out, stderr=err, preexec_fn=no_core,
                                      timeout=60).returncode
            except subprocess.TimeoutExpired:
                code = 'timeout'
        records.append(dict(name=name, old=old, new=new, code=code))
        (args.output/'status.json').write_text(json.dumps(records, indent=2)+'\n')
        if name == 'control' and code != 0:
            raise RuntimeError('control failed: '+str(code))
        if name != 'control' and code == 0:
            raise RuntimeError('mutant survived: '+name)
        print(name, code, flush=True)


if __name__ == '__main__':
    main()
