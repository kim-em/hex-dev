/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the native packed intern (`lean_hex_groebner_intern_packed`
   in `monomial_hit.c`) against an independent model of
   `MonomialTable.internOwned` on the decoded vector: hits along chains of equal
   hashes, appends, every count, byte and work allowance around its boundary,
   widening values, index growth, mismatched arities, vectors past the end of
   the packed buffer, malformed tables and shared tables. Every input the model
   does not compute natively must reach the portable definition (stubbed here)
   with all of its arguments; a shared table must be left unchanged. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
void lean_initialize_runtime_module(void);
#include "monomial_hit.c"

#define MAX_COUNT 12
#define MAX_ARITY 6

static uint64_t state=0x2545f4914f6cdd1dULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}

static unsigned portable_calls;
static lean_object *last_table,*last_exps,*last_arity,*last_k,*last_count,*last_bytes,*last_work;

lean_object *lean_hex_groebner_intern_packed_portable(lean_obj_arg table,lean_obj_arg exps,
        lean_obj_arg arity,lean_obj_arg k,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work) {
    assert(!lean_is_exclusive(exps));
    ++portable_calls; last_table=table; last_exps=exps; last_arity=arity; last_k=k;
    last_count=max_count; last_bytes=max_bytes; last_work=max_work;
    lean_dec(table); lean_dec(exps); lean_dec(arity); lean_dec(k);
    lean_dec(max_count); lean_dec(max_bytes); lean_dec(max_work);
    return lean_box(11);
}

typedef struct {
    unsigned width;
    uint64_t arity,count,capacity,bits,work;
    uint64_t exponent[MAX_COUNT+1][MAX_ARITY];
    size_t workspace;
} model_table;

static void put(uint8_t *p,unsigned width,uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}

/* `Native.Monomial.hashWeight`, transcribed from `Native.lean`. */
static uint64_t weight(uint64_t i) {
    uint64_t z=UINT64_C(0x243f6a8885a308d3)+(i+1)*UINT64_C(0x9e3779b97f4a7c15);
    z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);
    return z^(z>>31);
}
static uint64_t mix(uint64_t h) {
    h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
    return h^(h>>31);
}

static void summary(const model_table *t,const uint64_t *v,uint64_t *degree,uint64_t *mask,
        uint64_t *hash) {
    *degree=0; *mask=0; *hash=0;
    for(uint64_t i=0;i<t->arity;++i) {
        *degree+=v[i];
        if(v[i]) *mask|=UINT64_C(1)<<(i%64);
        *hash+=v[i]*weight(i);
    }
    if(t->bits<64) *hash&=(UINT64_C(1)<<t->bits)-1;
}

/* Heads and links after inserting the identifiers in increasing order. */
static void model_index(const model_table *t,uint64_t count,uint32_t *heads,uint32_t *links) {
    memset(heads,0,t->capacity*4);
    for(uint64_t id=0;id<count;++id) {
        uint64_t d,m,h;
        summary(t,t->exponent[id],&d,&m,&h);
        size_t slot=(size_t)(mix(h)&(t->capacity-1));
        links[id]=heads[slot]; heads[slot]=(uint32_t)(id+1);
    }
}

static lean_object *bytes_of(const uint8_t *data,size_t n) {
    lean_object *out=lean_alloc_sarray(1,n,n);
    if(n) memcpy(lean_sarray_cptr(out),data,n);
    return out;
}

static lean_object *build(const model_table *t) {
    uint8_t exps[(MAX_COUNT+1)*MAX_ARITY*4],meta[(MAX_COUNT+1)*24];
    uint32_t heads[64],links[MAX_COUNT+1];
    for(uint64_t id=0;id<t->count;++id) {
        for(uint64_t i=0;i<t->arity;++i)
            put(exps+(id*t->arity+i)*t->width,t->width,t->exponent[id][i]);
        uint64_t d,m,h;
        summary(t,t->exponent[id],&d,&m,&h);
        put(meta+id*24,8,d); put(meta+id*24+8,8,m); put(meta+id*24+16,8,h);
    }
    model_index(t,t->count,heads,links);
    uint8_t zeros[64]={0};
    lean_object *index=lean_alloc_ctor(0,2,0);
    lean_ctor_set(index,0,bytes_of((const uint8_t *)heads,t->capacity*4));
    lean_ctor_set(index,1,bytes_of((const uint8_t *)links,t->count*4));
    lean_object *table=lean_alloc_ctor(0,8,1);
    lean_ctor_set(table,0,lean_box(t->arity));
    lean_ctor_set(table,1,bytes_of(exps,t->count*t->arity*t->width));
    lean_ctor_set(table,2,bytes_of(meta,t->count*24));
    lean_ctor_set(table,3,lean_box(t->count));
    lean_ctor_set(table,4,bytes_of(zeros,t->workspace));
    lean_ctor_set(table,5,index);
    lean_ctor_set(table,6,lean_box(t->bits));
    lean_ctor_set(table,7,lean_box(t->work));
    lean_ctor_set_uint8(table,8*sizeof(void*),(uint8_t)(t->width==1?0:t->width==2?1:2));
    return table;
}

static int same_bytes(lean_object *a,const uint8_t *b,size_t n) {
    return lean_sarray_size(a)==n && (n==0 || memcmp(lean_sarray_cptr(a),b,n)==0);
}

/* The table's bytes equal the model's `count` monomials and the given work. */
static void check_table(lean_object *table,const model_table *t,uint64_t count,uint64_t work) {
    model_table m=*t; m.count=count; m.work=work;
    lean_object *expected=build(&m);
    assert(lean_ctor_get(table,0)==lean_ctor_get(expected,0));
    for(unsigned f=1;f<=2;++f) {
        lean_object *e=lean_ctor_get(expected,f);
        assert(same_bytes(lean_ctor_get(table,f),lean_sarray_cptr(e),lean_sarray_size(e)));
    }
    assert(lean_ctor_get(table,3)==lean_box(count));
    assert(lean_sarray_size(lean_ctor_get(table,4))==t->workspace);
    for(unsigned f=0;f<2;++f) {
        lean_object *e=lean_ctor_get(lean_ctor_get(expected,5),f);
        assert(same_bytes(lean_ctor_get(lean_ctor_get(table,5),f),lean_sarray_cptr(e),lean_sarray_size(e)));
    }
    assert(lean_ctor_get(table,6)==lean_box(t->bits));
    assert(lean_ctor_get(table,7)==lean_box(work));
    assert(lean_ctor_get_uint8(table,8*sizeof(void*))==lean_ctor_get_uint8(expected,8*sizeof(void*)));
    lean_dec(expected);
}

/* Outcome of `internOwned` on `v`: 0 hit, 1 append, 2 anything else (an error
   or a widening or growing append, all left to the portable definition). */
static unsigned model_intern(const model_table *t,const uint64_t *v,uint64_t max_count,
        uint64_t max_bytes,uint64_t max_work,uint64_t *id,uint64_t *work) {
    uint64_t w=t->work+t->arity;
    if(w>max_work) return 2;
    uint64_t reserve=t->arity*4+28,ws=t->workspace>reserve?t->workspace:reserve;
    uint64_t bytes=t->count*t->arity*t->width+t->count*24+ws+t->capacity*4+t->count*4;
    if(bytes>max_bytes) return 2;
    uint64_t d,m,h,largest=0;
    summary(t,v,&d,&m,&h);
    for(uint64_t i=0;i<t->arity;++i) if(v[i]>largest) largest=v[i];
    uint32_t heads[64],links[MAX_COUNT+1];
    model_index(t,t->count,heads,links);
    uint64_t link=heads[mix(h)&(t->capacity-1)];
    for(uint64_t visit=0;visit<t->count && link;++visit) {
        uint64_t c=link-1;
        if(++w>max_work) return 2;
        link=links[c];
        uint64_t cd,cm,ch;
        summary(t,t->exponent[c],&cd,&cm,&ch);
        if(ch!=h) continue;
        w+=t->arity;
        if(w>max_work) return 2;
        if(!memcmp(t->exponent[c],v,t->arity*sizeof(uint64_t))) {*id=c; *work=w; return 0;}
    }
    if(link || t->count>=max_count) return 2;
    if((t->width==1 && largest>255) || (t->width==2 && largest>65535)) return 2;
    if(t->count+1>t->capacity/2) return 2;
    uint64_t peak=(t->count+1)*(t->arity*t->width+24)+ws+4*t->capacity+4*(t->count+1);
    if(peak>max_bytes) return 2;
    w+=t->arity+2;
    if(w>max_work) return 2;
    *id=t->count; *work=w;
    return 1;
}

static void random_table(model_table *t) {
    unsigned widths[3]={1,2,4};
    t->width=widths[next_random()%3];
    t->arity=1+next_random()%MAX_ARITY;
    t->count=1+next_random()%MAX_COUNT;
    uint64_t cap=16;
    while(cap<2*t->count) cap*=2;
    t->capacity=next_random()%3==0?2*cap:cap;
    unsigned bits[4]={0,1,3,64};
    t->bits=bits[next_random()%4];
    t->work=next_random()%5;
    t->workspace=next_random()%3==0?t->arity*4+40:next_random()%2?t->arity*4+28:0;
    uint64_t top=t->width==4?0xffffffffULL:t->width==2?0xffffULL:0xffULL;
    /* Distinct monomials; small coordinates make equal hashes under 0 or 1 bits. */
    for(uint64_t id=0;id<t->count;++id) {
        int fresh;
        do {
            for(uint64_t i=0;i<t->arity;++i)
                t->exponent[id][i]=next_random()%5==0?top-next_random()%2:
                    next_random()%(t->arity<3?16:3);
            fresh=1;
            for(uint64_t j=0;j<id && fresh;++j)
                if(!memcmp(t->exponent[j],t->exponent[id],t->arity*sizeof(uint64_t))) fresh=0;
        } while(!fresh);
    }
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned checks=0,hits=0,appends=0,deferred=0;
    model_table t;
    for(unsigned round=0;round<200000;++round) {
        random_table(&t);
        uint64_t v[MAX_ARITY];
        unsigned kind=next_random()%4;
        if(kind==0) memcpy(v,t.exponent[next_random()%t.count],sizeof v);
        else for(uint64_t i=0;i<t.arity;++i) {
            uint64_t r=next_random()%9;
            v[i]=r<6?r%3:r==6?256:r==7?65536:0xffffffffULL;
        }
        /* The vector is copy `k` of a packed buffer, sometimes cut short. */
        uint64_t k=next_random()%3,copies=k+1;
        size_t size=copies*t.arity*4;
        if(next_random()%16==0) size-=1+next_random()%4;
        uint8_t buffer[3*MAX_ARITY*4];
        for(size_t b=0;b<sizeof buffer;++b) buffer[b]=(uint8_t)next_random();
        for(uint64_t i=0;i<t.arity;++i) put(buffer+(k*t.arity+i)*4,4,v[i]);
        lean_object *exps=bytes_of(buffer,size);
        uint64_t arity=next_random()%16==0?t.arity+1:t.arity;
        uint64_t reserve=t.arity*4+28,ws=t.workspace>reserve?t.workspace:reserve;
        uint64_t bytes=t.count*t.arity*t.width+t.count*24+ws+t.capacity*4+t.count*4;
        uint64_t peak=(t.count+1)*(t.arity*t.width+24)+ws+4*t.capacity+4*(t.count+1);
        uint64_t limits[4]={bytes-1,bytes,peak-1,peak};
        uint64_t max_bytes=next_random()%3==0?limits[next_random()%4]:1000000;
        uint64_t max_count=next_random()%4==0?t.count+next_random()%2:100;
        uint64_t span=(t.count+1)*(t.arity+1)+t.arity+4;
        uint64_t max_work=next_random()%2?t.work+next_random()%(span+t.arity):1000000;
        uint64_t id=0,work=0;
        unsigned outcome=model_intern(&t,v,max_count,max_bytes,max_work,&id,&work);
        if(arity!=t.arity || size<copies*t.arity*4) outcome=2;
        lean_object *table=build(&t);
        int shared=next_random()%2;
        if(shared) lean_inc(table);
        unsigned calls=portable_calls;
        lean_object *result=lean_hex_groebner_intern_packed(table,exps,lean_box(arity),lean_box(k),
            lean_box(max_count),lean_box(max_bytes),lean_box(max_work));
        if(outcome==2) {
            assert(result==lean_box(11) && portable_calls==calls+1 && last_table==table &&
                last_exps==exps && last_arity==lean_box(arity) && last_k==lean_box(k) &&
                last_count==lean_box(max_count) && last_bytes==lean_box(max_bytes) &&
                last_work==lean_box(max_work));
            ++deferred;
        } else {
            assert(portable_calls==calls);
            lean_object *r=lean_ctor_get(result,0),*out=lean_ctor_get(result,1);
            assert(lean_obj_tag(r)==1 && lean_ctor_get(r,0)==lean_box(id));
            if(outcome==1) {
                memcpy(t.exponent[t.count],v,sizeof v);
                check_table(out,&t,t.count+1,work);
                ++appends;
            } else {check_table(out,&t,t.count,work); ++hits;}
            lean_dec(result);
        }
        if(shared) {check_table(table,&t,t.count,t.work); lean_dec(table);}
        lean_dec(exps);
        ++checks;
    }
    /* Malformed tables and non-scalar arguments reach the portable definition. */
    random_table(&t);
    while(t.count<9) random_table(&t);
    for(unsigned bad=0;bad<11;++bad) {
        lean_object *table=build(&t);
        lean_object *arg[7]={NULL,lean_box(t.arity),lean_box(0),lean_box(100),lean_box(1000000),
            lean_box(1000000),NULL};
        switch(bad) {
        case 0: lean_dec(lean_ctor_get(table,2)); lean_ctor_set(table,2,lean_alloc_sarray(1,0,0)); break;
        case 1: lean_dec(lean_ctor_get(table,1)); lean_ctor_set(table,1,lean_alloc_sarray(1,1,1)); break;
        case 2: {
            lean_object *index=lean_ctor_get(table,5);
            lean_dec(lean_ctor_get(index,1)); lean_ctor_set(index,1,lean_alloc_sarray(1,0,0)); break;
        }
        case 3: {
            lean_object *index=lean_ctor_get(table,5);
            lean_dec(lean_ctor_get(index,0)); lean_ctor_set(index,0,lean_alloc_sarray(1,12,12)); break;
        }
        case 4: lean_ctor_set(table,7,lean_cstr_to_nat("100000000000000000000000")); break;
        case 5: arg[2]=lean_cstr_to_nat("100000000000000000000000"); break;
        case 6: arg[5]=lean_cstr_to_nat("100000000000000000000000"); break;
        case 7: lean_ctor_set(table,6,lean_box(65)); break;
        case 8: arg[1]=lean_box(0); break;
        case 9: {
            /* A power-of-two capacity below twice the count. */
            model_table small=t; small.capacity=16;
            lean_dec(table); table=build(&small); break;
        }
        case 10: {
            /* Equal hashes put every monomial on one chain; the oldest links
               back to the newest, so the walk ends after `count` visits on a
               nonzero link, a storage error. */
            model_table cycle=t; cycle.bits=0;
            lean_dec(table); table=build(&cycle);
            lean_object *index=lean_ctor_get(table,5);
            put(lean_sarray_cptr(lean_ctor_get(index,1)),4,t.count);
            break;
        }
        }
        uint8_t fresh[24];
        for(unsigned i=0;i<6;++i) put(fresh+4*i,4,bad==10?200:0);
        lean_object *exps=bytes_of(fresh,24);
        unsigned calls=portable_calls;
        lean_object *result=lean_hex_groebner_intern_packed(table,exps,arg[1],arg[2],arg[3],arg[4],arg[5]);
        assert(result==lean_box(11) && portable_calls==calls+1 && last_table==table);
        lean_dec(exps); ++checks;
    }
    assert(hits>1000 && appends>1000 && deferred>1000);
    printf("intern-packed self-test: %u checks (%u hits, %u appends, %u deferred)\n",
        checks,hits,appends,deferred);
    return 0;
}
