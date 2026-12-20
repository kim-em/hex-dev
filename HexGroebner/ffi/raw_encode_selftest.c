/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the packed interchange writer (`lean_hex_groebner_encode_packed`
   in `raw_decode.c`) against an independent `snprintf` rendering of
   `Native.Raw.encodeTerms` over `Native.Raw.decode`: every exponent and
   coefficient width, arity zero, the digit-count boundaries 9/10, 99/100, …,
   10^9 and 2^32-1, repeated and out-of-order support identifiers, a nonempty
   prefix, and each `fits` failure, which must return `none`. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "raw_decode.c"

static uint64_t state=0x9e3779b97f4a7c15ULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

static const uint32_t boundaries[]={0,1,9,10,11,99,100,101,999,1000,9999,10000,99999,100000,
    999999,1000000,9999999,10000000,99999999,100000000,999999999,1000000000,4294967295u};

/* A value that fits `width` bytes, often at a digit-count boundary. */
static uint32_t sample(size_t width) {
    uint64_t limit=width==4?UINT64_C(1)<<32:UINT64_C(1)<<(8*width);
    if(next_random()%3==0) {
        uint32_t b=boundaries[next_random()%(sizeof boundaries/sizeof boundaries[0])];
        if(b<limit) return b;
    }
    return (uint32_t)(next_random()%(next_random()%4==0?limit:(limit<200?limit:200)));
}

static void put(uint8_t *p,size_t width,uint32_t x) {
    for(size_t k=0;k<width;++k) p[k]=(uint8_t)(x>>(8*k));
}

static lean_object *bytes(const uint8_t *data,size_t size) {
    lean_object *r=lean_alloc_sarray(1,size,size);
    if(size) memcpy(lean_sarray_cptr(r),data,size);
    return r;
}

/* `MonomialTable`: eight object fields, then its Width byte. */
static lean_object *table(size_t arity,uint8_t tag,lean_object *exponents) {
    lean_object *t=lean_alloc_ctor(0,8,1);
    lean_ctor_set(t,0,lean_box(arity));
    lean_ctor_set(t,1,exponents);
    for(unsigned k=2;k<8;++k) lean_ctor_set(t,k,lean_box(0));
    lean_ctor_set_uint8(t,8*sizeof(void*),tag);
    return t;
}

static size_t model(char *out,const char *prefix,size_t arity,size_t ew,size_t cw,size_t n,
        const uint8_t *ids,const uint8_t *packed,const uint8_t *values) {
    size_t at=(size_t)sprintf(out,"%s[",prefix);
    for(size_t i=0;i<n;++i) {
        uint32_t id=(uint32_t)raw_read(ids+4*i,4);
        at+=(size_t)sprintf(out+at,"%s[[",i?",":"");
        for(size_t j=0;j<arity;++j)
            at+=(size_t)sprintf(out+at,"%s%u",j?",":"",(unsigned)raw_read(packed+(id*arity+j)*ew,ew));
        at+=(size_t)sprintf(out+at,"],%u]",(unsigned)raw_read(values+i*cw,cw));
    }
    at+=(size_t)sprintf(out+at,"]");
    return at;
}

int main(void) {
    lean_initialize_runtime_module();
    static const uint64_t fields[3]={251,65521,2147483647};
    static uint8_t packed[64*40*4],ids[4*64],values[4*64];
    static char expected[1<<17];
    unsigned checks=0;
    for(unsigned round=0;round<30000;++round) {
        uint8_t tag=(uint8_t)(next_random()%3);
        size_t ew=tag==0?1:tag==1?2:4,arity=next_random()%8==0?0:next_random()%40;
        uint64_t field=fields[next_random()%3];
        size_t cw=field<=256?1:field<=65536?2:4;
        size_t count=1+next_random()%64,n=next_random()%65;
        for(size_t k=0;k<count*arity;++k) put(packed+k*ew,ew,sample(ew));
        for(size_t i=0;i<n;++i) put(ids+4*i,4,(uint32_t)(next_random()%count));
        for(size_t i=0;i<n;++i) put(values+i*cw,cw,sample(cw));
        const char *prefix=next_random()%2?",":"";
        /* Failures: too few coefficients, an identifier past the table. */
        unsigned failure=next_random()%10==0&&n>0?1+(unsigned)(next_random()%2):0;
        size_t vsize=failure==1?(n-1)*cw+next_random()%cw:n*cw;
        if(failure==2) put(ids+4*(next_random()%n),4,arity?(uint32_t)count+(uint32_t)(next_random()%3):0);
        if(failure==2&&arity==0) failure=0;
        lean_object *t=table(arity,tag,bytes(packed,count*arity*ew));
        lean_object *support=bytes(ids,4*n),*coefficients=bytes(values,vsize);
        lean_object *r=lean_hex_groebner_encode_packed(bytes((const uint8_t *)prefix,strlen(prefix)),
            field,t,support,coefficients);
        if(failure) {
            assert(lean_is_scalar(r) && lean_unbox(r)==0);
        } else {
            assert(!lean_is_scalar(r) && lean_ptr_tag(r)==1);
            lean_object *text=lean_ctor_get(r,0);
            size_t size=model(expected,prefix,arity,ew,cw,n,ids,packed,values);
            assert(lean_sarray_size(text)==size);
            assert(memcmp(lean_sarray_cptr(text),expected,size)==0);
            assert(lean_sarray_size(text)<=lean_to_sarray(text)->m_capacity);
            lean_dec(r);
        }
        lean_dec(t);lean_dec(support);lean_dec(coefficients);
        ++checks;
    }
    printf("raw encode selftest: %u checks\n",checks);
    return 0;
}
