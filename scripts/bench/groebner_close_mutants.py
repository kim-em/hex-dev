#!/usr/bin/env python3
"""Check that the native closure attempt, reducer-row attempt and monomial index
selftests reject every recorded mutant.

Each mutation changes one exact fragment of `ffi/close_attempt.c`, of
`ffi/reducer_rows.c` or of the open-addressed index probes in
`ffi/monomial_hit.c`; the corresponding selftest (`ffi/close_attempt_selftest.c`,
`ffi/reducer_rows_selftest.c` or `ffi/intern_packed_selftest.c`) is built
against the mutated copy and a mutant is killed when it fails at run time. The
unmutated control of each selftest must pass."""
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
    ('young-base', '''lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {''',
     '''lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs)) {'''),
    ('young-miss', 'if(y) {', 'if(!y) {'),
    ('old-miss', 'if(o) {', 'if(!o) {'),
    ('probe-step', '''        i=(i+1)&mask;
    }
    return 0;
}
uint64_t lean_hex_groebner_cache_probe''', '''        i=(i+2)&mask;
    }
    return 0;
}
uint64_t lean_hex_groebner_cache_probe'''),
    ('probe-empty', '        if(!v) return 0;\n', ''),
    ('probe-tag', 'if(hit_read32(s+8*i)==tag) return v;', 'return v;'),
    ('place-step', '''        }
        i=(i+1)&mask;
    }
    return slots;''', '''        }
        i=(i+2)&mask;
    }
    return slots;'''),
    ('place-occupied', 'if(!hit_read32(at+4) || hit_read32(at)==h>>32) {', 'if(1) {'),
    ('place-replace', 'if(!hit_read32(at+4) || hit_read32(at)==h>>32) {', 'if(!hit_read32(at+4)) {'),
    ('place-shared', '            slots=lean_sarray_ensure_exclusive(slots);\n', ''),
    ('find-key', 'return lean_ctor_get_uint64(e,2*sizeof(void*))==key?e:NULL;', 'return e;'),
    ('find-range', '    if(!v || v-1>=lean_array_size(entries)) return NULL;', '    if(!v) return NULL;'),
    ('constant-quotient', 'if(qdeg==0) {product=g;lean_inc(g);}', 'if(qdeg==1) {product=g;lean_inc(g);}'),
    ('sugar', 'lean_nat_add(lean_ctor_get(elem,1),lean_box(qdeg))', 'lean_nat_add(lean_ctor_get(elem,1),lean_box(0))'),
    ('queue-push', '                    queue=lean_array_push(queue,lean_box(id));\n', ''),
    ('bitmap-mark', '                    target[id/8]|=mask;\n', ''),
    ('batch-start', 'for(size_t start=0;start<terms;start+=batch) {', 'for(size_t start=0;start+1<terms;start+=batch) {'),
    ('cursor-commit', 'lean_dec(cursor_o);cursor_o=lean_uint64_to_nat(cursor);', 'lean_dec(cursor_o);cursor_o=lean_uint64_to_nat(cursor+1);'),
    ('remember-admitted', '        cache=cl_remember(cache,m,(uint64_t)reducer+1);\n', ''),
    ('remember-value', 'cache=cl_remember(cache,m,(uint64_t)reducer+1);', 'cache=cl_remember(cache,m,(uint64_t)reducer);'),
    ('remember-shared', 'lean_is_exclusive(cache) && lean_is_exclusive(leads)) {', 'lean_is_exclusive(cache)) {'),
    ('remember-copy', 'if(!lean_is_exclusive(leads) || grown>lean_sarray_capacity(leads)) {',
     'if(grown>lean_sarray_capacity(leads)) {'),
    ('remember-double', 'if(4*m+4>size) {grown=2*size;', 'if(4*m+4>size) {grown=size;'),
    ('remember-zeros', '    memset(lean_sarray_cptr(leads)+size,0,grown-size);\n', ''),
]
# Probes of the open-addressed monomial index: the owned product (`hit_compute`),
# the packed intern and product batches with planned insertions.
INDEX_MUTATIONS = [
    ('hit-step', """        pos=(pos+1)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(coordinates""", """        pos=(pos+2)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(coordinates"""),
    ('hit-tag', """        if(stored!=key) continue;
        if(coordinates""", """        if(coordinates"""),
    ('hit-empty', 'while(link && visits<=count && visits<4096) {', 'while(visits<=count && visits<4096) {'),
    ('hit-capacity', 'count>=lean_unbox(max_count) || (count+1)*8>capacity) goto fallback;',
     'count>=lean_unbox(max_count)) goto fallback;'),
    ('intern-step', """        pos=(pos+1)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;""", """        pos=(pos+2)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;"""),
    ('intern-wrap', """        pos=(pos+1)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;""", """        pos=pos+1<capacity?pos+1:pos;
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;"""),
    ('intern-tag', """        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;""", """        if(arity>allowed-work) goto portable;"""),
    ('intern-home', """    size_t pos=(size_t)(mixed&(capacity-1));
    const uint8_t *arena=lean_sarray_cptr(exponents),*slot_data""", """    size_t pos=(size_t)((mixed>>32)&(capacity-1));
    const uint8_t *arena=lean_sarray_cptr(exponents),*slot_data"""),
    ('intern-capacity', 'if(link || count>=lean_unbox(max_count) || (count+1)*8>capacity) goto portable;',
     'if(link || count>=lean_unbox(max_count)) goto portable;'),
    ('intern-stored-tag', """hit_write64(m,degree);hit_write64(m+8,mask);hit_write64(m+16,hash);
        lean_object *sl=lean_sarray_ensure_exclusive(lean_ctor_get(updated,5));
        lean_ctor_set(updated,5,sl);
        hit_write32(lean_sarray_cptr(sl)+pos*8,count+1);
        hit_write32(lean_sarray_cptr(sl)+pos*8+4,key);""", """hit_write64(m,degree);hit_write64(m+8,mask);hit_write64(m+16,hash);
        lean_object *sl=lean_sarray_ensure_exclusive(lean_ctor_get(updated,5));
        lean_ctor_set(updated,5,sl);
        hit_write32(lean_sarray_cptr(sl)+pos*8,count+1);
        hit_write32(lean_sarray_cptr(sl)+pos*8+4,key^1);"""),
    ('batch-overlay', '''if(!link && inserted) {
                    /* An empty slot may hold a planned insertion. */
                    probe=pos&s.overlay_mask;''', '''if(!link && !inserted) {
                    /* An empty slot may hold a planned insertion. */
                    probe=pos&s.overlay_mask;'''),
    ('batch-overlay-slot', 's.slots[s.overlay[probe]-1]!=pos', 's.slots[s.overlay[probe]-1]==pos'),
    ('batch-step', """                pos=(pos+1)&(capacity-1);
                if((word>>32)==key) {""", """                pos=(pos+2)&(capacity-1);
                if((word>>32)==key) {"""),
    ('batch-tag', """if((word>>32)==key) {
                    if(arity>limit-work) PRODUCTS_REFUSE();""", """if(1) {
                    if(arity>limit-work) PRODUCTS_REFUSE();"""),
    ('batch-capacity', 'current>=lean_unbox(max_count) || (current+1)*8>capacity) PRODUCTS_REFUSE();',
     'current>=lean_unbox(max_count)) PRODUCTS_REFUSE();'),
    ('batch-published-tag', 'hit_write32(published+s.slots[i]*8+4,s.keys[i]);',
     'hit_write32(published+s.slots[i]*8+4,0);'),
]
# The native reducer-row attempt (`Signature.reducerStep` iterations).
ROWS_MUTATIONS = [
    ('rows-empty', 'if(!k) continue;', 'if(!k) break;'),
    ('rows-reducer-range', 'if(k-1>=nel) break;', 'if(k-1>=nel) continue;'),
    ('rows-label-range', '4*d+4>lean_sarray_size(lindex) || ', ''),
    ('rows-divides', 'if(!hit_divides(md,arena,arity,width,lead,m)) break;', ''),
    ('rows-degree', 'if(dm>cap_width || ds>cap_width-dm) break;', 'if(dm>cap_width) break;'),
    ('rows-monomial-bound', 'if(count+terms+3>=max_count) break;', 'if(count+terms+3>max_count) break;'),
    ('rows-work-bound', 'if(work>max_work || need_work>max_work-work) break;',
     'if(work>max_work || need_work>max_work-work+1) break;'),
    ('rows-byte-bound', 'need_bytes>packed-allocated-tb) break;', 'need_bytes>packed-allocated-tb+1) break;'),
    ('rows-fuel', 'for(;j<nwave && steps<fuel;++j,++steps) {', 'for(;j<nwave;++j,++steps) {'),
    ('rows-signature-product', 'table=rr_product(table,q,sch,', 'table=rr_product(table,q,lead,'),
    ('rows-order', 'if(c>=0) {++dropped;work=w;continue;}', 'if(c>0) {++dropped;work=w;continue;}'),
    ('rows-order-index', 'if(!c) c=idx<lidx?-1:idx>lidx?1:0;', 'if(!c) c=idx<=lidx?-1:1;'),
    ('rows-order-grevlex', 'if(x!=y) return grevlex?(y<x?-1:1):(x<y?-1:1);', 'if(x!=y) return x<y?-1:1;'),
    ('rows-drop-count', 'if(c>=0) {++dropped;work=w;continue;}', 'if(c>=0) {work=w;continue;}'),
    ('rows-drop-field', 'lean_ctor_set(sg,12,lean_nat_add(old,lean_uint64_to_nat(dropped)));',
     'lean_ctor_set(sg,11,lean_nat_add(old,lean_uint64_to_nat(dropped)));'),
    ('rows-bind-once', 'if(!bound) {', 'if(1) {'),
    ('rows-constant-quotient', 'if(qdeg==0) {product=g;lean_inc(g);}', 'if(qdeg==1) {product=g;lean_inc(g);}'),
    ('rows-young-miss', 'if(y) {', 'if(!y) {'),
    ('rows-old-miss', 'if(o) {', 'if(!o) {'),
    ('rows-young-base', """lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {""",
     """lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs)) {"""),
    ('rows-signature', 'lean_ctor_set(sig,0,lean_box(idx));lean_ctor_set(sig,1,lean_box(sc));',
     'lean_ctor_set(sig,0,lean_box(idx));lean_ctor_set(sig,1,lean_box(q));'),
    ('rows-multiplier', 'lean_ctor_set(row,2,lean_box((size_t)d));lean_ctor_set(row,3,lean_box(q));',
     'lean_ctor_set(row,2,lean_box((size_t)d));lean_ctor_set(row,3,lean_box(sc));'),
    ('rows-queue-push', '                        queue=lean_array_push(queue,lean_box(id));\n', ''),
    ('rows-bitmap-mark', '                        target[id/8]|=mask;\n', ''),
    ('rows-next', 'else {lean_dec(start_o);lean_ctor_set(out,0,lean_uint64_to_nat(j));}',
     'else {lean_dec(start_o);lean_ctor_set(out,0,lean_uint64_to_nat(j0));}'),
]
SUITES = [
    ('close_attempt.c', 'close_attempt_selftest.c', MUTATIONS),
    ('reducer_rows.c', 'reducer_rows_selftest.c', ROWS_MUTATIONS),
    ('monomial_hit.c', 'intern_packed_selftest.c', INDEX_MUTATIONS),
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
    records = []
    for target, selftest, mutations in SUITES:
        source = (FFI/target).read_text()
        for name, old, new in [('control', '', ''), *mutations]:
            text = source
            if name != 'control':
                if source.count(old) != 1 or new == old:
                    raise ValueError('mutation must change one exact fragment: '+name)
                text = source.replace(old, new)
            label = name if name != 'control' else 'control-'+Path(target).stem
            directory = args.output/label
            shutil.copytree(FFI, directory, ignore=shutil.ignore_patterns('*.o'))
            (directory/target).write_text(text)
            binary = directory/'test'
            command = [args.cc, '-O1', '-std=c11', '-Wall', '-Wextra', '-I', prefix+'/include',
                       str(directory/selftest), '-o', str(binary),
                       '-L', prefix+'/lib/lean', '-lleanshared', '-Wl,-rpath,'+prefix+'/lib/lean']
            with (directory/'compile.log').open('w') as log:
                if subprocess.run(command, stdout=log, stderr=subprocess.STDOUT).returncode:
                    raise RuntimeError('mutant did not compile: '+label)
            with (directory/'stdout').open('w') as out, (directory/'stderr').open('w') as err:
                try:
                    code = subprocess.run([str(binary)], stdout=out, stderr=err, preexec_fn=no_core,
                                          timeout=120).returncode
                except subprocess.TimeoutExpired:
                    code = 'timeout'
            records.append(dict(name=label, file=target, old=old, new=new, code=code))
            (args.output/'status.json').write_text(json.dumps(records, indent=2)+'\n')
            if name == 'control' and code != 0:
                raise RuntimeError('control failed: '+label+' '+str(code))
            if name != 'control' and code == 0:
                raise RuntimeError('mutant survived: '+label)
            print(label, code, flush=True)


if __name__ == '__main__':
    main()
