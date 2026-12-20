/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the decoded-row column remap (`decode_remap.c`) against a
   bytewise model of `Native.Decode.remapPortable`: empty and partial trailing
   columns, columns beyond the identifier array, identifiers with high bits
   above 32, and non-scalar identifiers, which must reach the portable
   definition (stubbed here) with both arguments and new references to them. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "decode_remap.c"

static unsigned portable_calls;
static lean_object *portable_args[2];

lean_object *lean_hex_groebner_remap_rows_portable(lean_obj_arg columns, lean_obj_arg row) {
    /* The caller keeps its borrowed references: the native side took new ones. */
    assert(!lean_is_exclusive(columns) && !lean_is_exclusive(row));
    ++portable_calls; portable_args[0]=columns; portable_args[1]=row;
    lean_dec(columns); lean_dec(row);
    return lean_box(7);
}

static uint64_t state=0x2545f4914f6cdd1dULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned checks=0;
    for(unsigned round=0;round<20000;++round) {
        size_t size=next_random()%8==0?256+next_random()%700:next_random()%40,bytes=next_random()%8==0?next_random()%7:4*(next_random()%30)+
            (next_random()%6==0?next_random()%4:0);
        static uint64_t values[1024];
        lean_object *columns=lean_alloc_array(size,size);
        for(size_t k=0;k<size;++k) {
            uint64_t v=next_random()%3==0?next_random()&LEAN_MAX_SMALL_NAT:next_random()%100000;
            values[k]=v; lean_array_set_core(columns,k,lean_box(v));
        }
        lean_object *row=lean_alloc_sarray(1,bytes,bytes);
        uint8_t *r=lean_sarray_cptr(row);
        for(size_t k=0;k<bytes;++k) r[k]=(uint8_t)next_random();
        for(size_t k=0;k+4<=bytes;k+=4) if(next_random()%4) {
            uint32_t c=(uint32_t)(next_random()%(size+3));
            /* High bytes alone place a column beyond the array. */
            if(next_random()%5==0) c|=(uint32_t)1<<(8+8*(next_random()%3));
            r[k]=(uint8_t)c; r[k+1]=(uint8_t)(c>>8); r[k+2]=(uint8_t)(c>>16); r[k+3]=(uint8_t)(c>>24);
        }
        unsigned before=portable_calls;
        lean_object *out=lean_hex_groebner_remap_rows(columns,row);
        assert(portable_calls==before);
        assert(lean_sarray_size(out)==bytes/4*4);
        const uint8_t *o=lean_sarray_cptr(out);
        for(size_t i=0;i<bytes/4;++i) {
            uint64_t c=(uint64_t)r[4*i]|(uint64_t)r[4*i+1]<<8|(uint64_t)r[4*i+2]<<16|(uint64_t)r[4*i+3]<<24;
            uint64_t v=c<size?values[c]:0;
            for(unsigned b=0;b<4;++b) assert(o[4*i+b]==(uint8_t)(v>>(8*b)));
        }
        lean_dec(out); lean_dec(columns); lean_dec(row); ++checks;
    }
    /* A non-scalar identifier that is selected reaches the portable definition;
       one that is never selected does not. */
    for(unsigned selected=0;selected<2;++selected) {
        lean_object *columns=lean_alloc_array(3,3);
        lean_array_set_core(columns,0,lean_box(5));
        lean_array_set_core(columns,1,lean_cstr_to_nat("100000000000000000000000"));
        lean_array_set_core(columns,2,lean_box(9));
        lean_object *row=lean_alloc_sarray(1,8,8);
        uint8_t *r=lean_sarray_cptr(row); memset(r,0,8); r[4]=selected?1:2;
        unsigned before=portable_calls;
        lean_object *out=lean_hex_groebner_remap_rows(columns,row);
        if(selected) assert(portable_calls==before+1 && out==lean_box(7) &&
            portable_args[0]==columns && portable_args[1]==row);
        else {
            assert(portable_calls==before && lean_sarray_size(out)==8);
            assert(lean_sarray_cptr(out)[0]==5 && lean_sarray_cptr(out)[4]==9);
            lean_dec(out);
        }
        lean_dec(columns); lean_dec(row); ++checks;
    }
    printf("decoded-row remap: %u checks\n",checks);
    return 0;
}
