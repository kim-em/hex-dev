/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#define HEX_GROEBNER_HIT_EXPORT static __attribute__((unused))
#include "monomial_hit.c"

/* Native iterations of `SymbolicMatrix.step`, exactly `SymbolicMatrix.attemptPortable`:
   each iteration is admitted by the conditions of `SymbolicMatrix.admits`, decided
   before it changes any state, and then performed completely. Native product and
   quotient attempts that defer run the exported Lean references, so an admitted
   iteration is never partly native. The closed set, reducer choices and cache are
   read and updated through exported Lean functions. */
#include <stdio.h>
#undef HEX_GROEBNER_TRIE_LOOKUP_H
#define HEX_GROEBNER_TRIE_SELFTEST
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#include "trie_lookup.h"
#pragma GCC diagnostic pop

extern uint8_t lean_hex_groebner_closed_contains(lean_obj_arg closed,lean_obj_arg m);
extern uint8_t lean_hex_groebner_choices_empty(lean_obj_arg choices);
extern lean_object *lean_hex_groebner_choice_find(lean_obj_arg choices,lean_obj_arg m);
extern lean_object *lean_hex_groebner_cache_bind(lean_obj_arg cache,lean_obj_arg context);
extern lean_object *lean_hex_groebner_cache_hit(lean_obj_arg cache,lean_obj_arg bytes);
extern lean_object *lean_hex_groebner_cache_keep(lean_obj_arg cache,uint64_t key,lean_obj_arg base,lean_obj_arg product);
extern lean_object *lean_hex_groebner_combine_reference(lean_obj_arg table,lean_obj_arg a,
    lean_obj_arg b,lean_obj_arg mc,lean_obj_arg mb,lean_obj_arg mw);
extern lean_object *lean_hex_groebner_products_reference(lean_obj_arg table,lean_obj_arg support,
    lean_obj_arg monomial,lean_obj_arg start,lean_obj_arg count,lean_obj_arg mc,lean_obj_arg mb,lean_obj_arg mw);

/* An admitted iteration cannot fail; a failure is an internal invariant violation. */
static void cl_fail(const char *what) {
    char message[96];
    snprintf(message,sizeof(message),"lean_hex_groebner_close_attempt: unexpected %s",what);
    lean_internal_panic(message);
}
/* Shape checks. This object is built without `lean.h` assertions (see
   `groebnerCompiler` in the lakefile), so every constructor field, scalar,
   array or byte-array access below follows one of these checks: at entry for
   the arguments, and at use for basis elements, cache entries and results of
   the exported Lean references. A failed check before any state changes
   defers to the portable attempt or panics; inside an admitted iteration it is
   an invariant violation (`cl_fail`). */
static int cl_ctor(b_lean_obj_arg o,unsigned objs,unsigned scalars) {
    if(lean_is_scalar(o) || !lean_is_ctor(o)) return 0;
    unsigned n=lean_ctor_num_objs(o);
    return n>=objs && lean_object_byte_size(o)>=sizeof(lean_ctor_object)+n*sizeof(void*)+scalars;
}
static int cl_bytes(b_lean_obj_arg o) {
    return !lean_is_scalar(o) && lean_is_sarray(o) && lean_sarray_elem_size(o)==1;
}
static int cl_array(b_lean_obj_arg o) {return !lean_is_scalar(o) && lean_is_array(o);}
/* `ReducerCache` objects: context, rows, old, bytes, budget, hits, leads. Keep
   synchronized with the structure. */
#define CL_LEADS 6
/* A cache `Generation`: its entry array and its slot bytes. */
static int cl_generation(b_lean_obj_arg g) {
    return cl_ctor(g,2,0) && cl_array(lean_ctor_get(g,0)) && cl_bytes(lean_ctor_get(g,1));
}
/* A `ReducerCache`, its generations second and third and its leads bytes last. */
static int cl_cache(b_lean_obj_arg c) {
    return cl_ctor(c,CL_LEADS+1,0) && cl_generation(lean_ctor_get(c,1)) &&
        cl_generation(lean_ctor_get(c,2)) && cl_bytes(lean_ctor_get(c,CL_LEADS));
}
/* Add the pending hit bytes to the cache (`ReducerCache.hit`). */
static lean_object *cl_hits(lean_obj_arg cache,uint64_t *hits) {
    if(!*hits) return cache;
    cache=lean_hex_groebner_cache_hit(cache,lean_uint64_to_nat(*hits));*hits=0;
    if(!cl_cache(cache)) cl_fail("counted cache");
    return cache;
}
/* A `Polynomial`: support and coefficient bytes. */
static int cl_poly(b_lean_obj_arg p) {
    return cl_ctor(p,2,0) && cl_bytes(lean_ctor_get(p,0)) && cl_bytes(lean_ctor_get(p,1));
}
/* A `BasisElement`: its polynomial, then its sugar. */
static int cl_element(b_lean_obj_arg e) {return cl_ctor(e,2,0) && cl_poly(lean_ctor_get(e,0));}
/* A `ReducerProduct`: base and product polynomials, then its key. */
static int cl_entry(b_lean_obj_arg e) {
    return cl_ctor(e,2,8) && cl_poly(lean_ctor_get(e,0)) && cl_poly(lean_ctor_get(e,1));
}
/* `ReducerCache.cacheProbePortable`: 8-byte slots of a key fingerprint and an
   entry position plus one. */
static uint64_t cl_probe(b_lean_obj_arg slots,uint64_t key) {
    size_t count=lean_sarray_size(slots)/8;
    if(!count) return 0;
    uint64_t mask=(uint64_t)count-1,h=key*11400714819323198485ull,i=(h^(h>>32))&mask,tag=h>>32;
    const uint8_t *s=lean_sarray_cptr(slots);
    for(size_t n=0;n<count;++n) {
        uint64_t v=hit_read32(s+8*i+4);
        if(!v) return 0;
        if(hit_read32(s+8*i)==tag) return v;
        i=(i+1)&mask;
    }
    return 0;
}
uint64_t lean_hex_groebner_cache_probe(b_lean_obj_arg slots,uint64_t key) {return cl_probe(slots,key);}
/* `ReducerCache.cachePlacePortable`. */
lean_obj_res lean_hex_groebner_cache_place(lean_obj_arg slots,uint64_t key,uint64_t value) {
    size_t count=lean_sarray_size(slots)/8;
    if(!count) return slots;
    uint64_t mask=(uint64_t)count-1,h=key*11400714819323198485ull,i=(h^(h>>32))&mask;
    for(size_t n=0;n<count;++n) {
        const uint8_t *at=lean_sarray_cptr(slots)+8*i;
        if(!hit_read32(at+4) || hit_read32(at)==h>>32) {
            slots=lean_sarray_ensure_exclusive(slots);
            uint8_t *slot=lean_sarray_cptr(slots)+8*i;
            hit_write32(slot,h>>32);hit_write32(slot+4,value&0xffffffffu);
            return slots;
        }
        i=(i+1)&mask;
    }
    return slots;
}
/* `Generation.find?` over a checked generation: the borrowed entry stored under
   `key`, or NULL. */
static lean_object *cl_find(b_lean_obj_arg g,uint64_t key) {
    lean_object *entries=lean_ctor_get(g,0);
    uint64_t v=cl_probe(lean_ctor_get(g,1),key);
    if(!v || v-1>=lean_array_size(entries)) return NULL;
    lean_object *e=lean_array_get_core(entries,(size_t)(v-1));
    if(!cl_entry(e)) cl_fail("cache entry");
    return lean_ctor_get_uint64(e,2*sizeof(void*))==key?e:NULL;
}
/* The generation lookup of the attempt; the selftest substitutes a model. */
#ifndef CL_FIND
#define CL_FIND cl_find
#endif

/* Owned field `i` of `o`, consuming `o`. */
static lean_object *cl_field(lean_object *o,unsigned i) {
    lean_object *x=lean_ctor_get(o,i);lean_inc(x);return x;
}
/* An exclusive copy of a constructor object with its scalar area. */
static lean_object *cl_exclusive(lean_object *o) {
    if(lean_is_exclusive(o)) return o;
    unsigned n=lean_ctor_num_objs(o);
    size_t bytes=lean_object_byte_size(o),scalars=bytes-sizeof(lean_ctor_object)-n*sizeof(void*);
    lean_object *c=lean_alloc_ctor(lean_ptr_tag(o),n,scalars);
    for(unsigned i=0;i<n;++i) {lean_object *x=lean_ctor_get(o,i);lean_inc(x);lean_ctor_set(c,i,x);}
    memcpy((uint8_t *)lean_ctor_obj_cptr(c)+n*sizeof(void*),(uint8_t *)lean_ctor_obj_cptr(o)+n*sizeof(void*),scalars);
    lean_dec(o);return c;
}
static void cl_set_nat(lean_object *o,unsigned i,uint64_t v) {
    lean_dec(lean_ctor_get(o,i));lean_ctor_set(o,i,lean_uint64_to_nat(v));
}
static uint64_t cl_table_bytes(b_lean_obj_arg t) {
    uint64_t arity=lean_unbox(lean_ctor_get(t,0)),count=lean_unbox(lean_ctor_get(t,3));
    uint64_t ws=lean_sarray_size(lean_ctor_get(t,4));
    uint64_t res=(count && arity>0 && arity<=4096)?arity*4+28:0;
    return lean_sarray_size(lean_ctor_get(t,1))+lean_sarray_size(lean_ctor_get(t,2))+(ws>res?ws:res)+
        lean_sarray_size(lean_ctor_get(t,5));
}
static int cl_same_bytes(b_lean_obj_arg a,b_lean_obj_arg b) {
    size_t n=lean_sarray_size(a);
    return n==lean_sarray_size(b) && (a==b || !memcmp(lean_sarray_cptr(a),lean_sarray_cptr(b),n));
}
/* InternResult of the reference: the table and the identifier of a successful operation. */
static lean_object *cl_intern(lean_object *r,uint64_t *id) {
    if(!cl_ctor(r,2,0)) cl_fail("quotient result");
    lean_object *ex=lean_ctor_get(r,0);
    if(!cl_ctor(ex,1,0) || lean_obj_tag(ex)!=1) cl_fail("quotient failure");
    lean_object *v=lean_ctor_get(ex,0);
    if(!lean_is_scalar(v)) cl_fail("quotient identifier");
    *id=lean_unbox(v);
    lean_object *t=cl_field(r,1);lean_dec(r);return t;
}
/* `Computation.combine limits .quotient a b` on an exclusive table. */
static lean_object *cl_quotient(lean_object *table,uint64_t a,uint64_t b,
        uint64_t mc,uint64_t mb,uint64_t mw,uint64_t *id) {
    lean_object *t=hit_combine(table,2,lean_box(a),lean_box(b),
        lean_uint64_to_nat(mc),lean_uint64_to_nat(mb),lean_uint64_to_nat(mw),1,id);
    if(*id!=UINT64_MAX) return t;
    return cl_intern(lean_hex_groebner_combine_reference(t,lean_box(a),lean_box(b),
        lean_uint64_to_nat(mc),lean_uint64_to_nat(mb),lean_uint64_to_nat(mw)),id);
}
/* `Polynomial.multiply` by a nonconstant multiplier, in the batches of
   `Computation.products`, writing the identifiers into the new support. */
static lean_object *cl_multiply(lean_object **table_io,b_lean_obj_arg g,uint64_t q,uint64_t *work,
        uint64_t *allocated,uint64_t packed,uint64_t mc,uint64_t mw) {
    lean_object *table=*table_io,*gs=lean_ctor_get(g,0),*gc=lean_ctor_get(g,1);
    uint64_t arity=lean_unbox(lean_ctor_get(table,0));
    size_t gbytes=lean_sarray_size(gs),terms=gbytes/4;
    uint64_t batch=PRODUCT_QUANTUM/(3*arity+4);if(batch>PRODUCT_TERMS) batch=PRODUCT_TERMS;
    *allocated+=gbytes;
    lean_object *out=lean_alloc_sarray(1,0,gbytes);
    size_t filled=0;
    lean_object *mco=lean_uint64_to_nat(mc),*mwo=lean_uint64_to_nat(mw),*qo=lean_box(q),*co=lean_box(batch);
    for(size_t start=0;start<terms;start+=batch) {
        cl_set_nat(table,7,*work);
        lean_object *mbo=lean_uint64_to_nat(packed-*allocated),*so=lean_box(start);
        uint64_t visited=0;
        size_t n=terms-start<batch?terms-start:batch;
        lean_object *direct=products_into(table,gs,qo,so,co,mco,mbo,mwo,1,&visited,lean_sarray_cptr(out)+filled);
        if(direct) {table=direct;filled+=n*4;}
        else {
            lean_inc(gs);
            lean_object *res=lean_hex_groebner_products_reference(table,gs,qo,so,co,mco,mbo,mwo);
            if(!cl_ctor(res,2,0)) cl_fail("product result");
            lean_object *ex=lean_ctor_get(res,0);
            if(!cl_ctor(ex,1,0) || lean_obj_tag(ex)!=1) cl_fail("product failure");
            lean_object *ids=lean_ctor_get(ex,0);
            if(!cl_bytes(ids) || lean_sarray_size(ids)!=n*4) cl_fail("product size");
            memcpy(lean_sarray_cptr(out)+filled,lean_sarray_cptr(ids),n*4);filled+=n*4;
            table=cl_field(res,1);lean_dec(res);
            if(!hit_layout(table)) cl_fail("product table");
            table=cl_exclusive(table);
            mbo=NULL;
        }
        if(mbo) lean_dec(mbo);
        *work=lean_unbox(lean_ctor_get(table,7));
    }
    lean_sarray_set_size(out,filled);
    *table_io=table;
    lean_object *p=lean_alloc_ctor(0,2,0);
    lean_inc(gc);lean_ctor_set(p,0,out);lean_ctor_set(p,1,gc);
    return p;
}
/* `table.divides a m` for identifiers below the count. */
static __attribute__((noinline)) int hit_divides(const uint8_t *md,const uint8_t *arena,uint64_t arity,unsigned width,uint64_t a,uint64_t m) {
    uint64_t da=hit_read64(md+a*24),dm=hit_read64(md+m*24);
    uint64_t ka=hit_read64(md+a*24+8),km=hit_read64(md+m*24+8);
    if(da>dm || (ka&km)!=ka) return 0;
    for(uint64_t i=0;i<arity;++i)
        if(read_le(arena+(a*arity+i)*width,width)>read_le(arena+(m*arity+i)*width,width)) return 0;
    return 1;
}
/* `ReducerCache.hint`: one word per monomial. */
static uint64_t cl_hint(b_lean_obj_arg cache,uint64_t m) {
    lean_object *leads=lean_ctor_get(cache,CL_LEADS);
    if(4*m+4>lean_sarray_size(leads)) return 0;
    return hit_read32(lean_sarray_cptr(leads)+4*m);
}
static inline void cl_store(uint8_t *p,uint64_t value) {
    p[0]=(uint8_t)value;p[1]=(uint8_t)(value>>8);p[2]=(uint8_t)(value>>16);p[3]=(uint8_t)(value>>24);
}
/* `ReducerCache.remember` for a value below 2^32, consuming the cache. */
static __attribute__((noinline)) lean_object *cl_remember(lean_object *cache,uint64_t m,uint64_t value) {
    lean_object *leads=lean_ctor_get(cache,CL_LEADS);
    size_t size=lean_sarray_size(leads);
    if(4*m+4>size && !value) return cache;
    if(4*m+4<=size && lean_is_exclusive(cache) && lean_is_exclusive(leads)) {
        cl_store(lean_sarray_cptr(leads)+4*m,value);
        return cache;
    }
    cache=cl_exclusive(cache);
    leads=lean_ctor_get(cache,CL_LEADS);
    size_t grown=size;
    if(4*m+4>size) {grown=2*size;if(grown<4*m+4) grown=4*m+4;}
    if(!lean_is_exclusive(leads) || grown>lean_sarray_capacity(leads)) {
        lean_object *copy=lean_alloc_sarray(1,size,grown);
        memcpy(lean_sarray_cptr(copy),lean_sarray_cptr(leads),size);
        lean_dec(leads);leads=copy;
    }
    memset(lean_sarray_cptr(leads)+size,0,grown-size);
    lean_sarray_set_size(leads,grown);
    cl_store(lean_sarray_cptr(leads)+4*m,value);
    lean_ctor_set(cache,CL_LEADS,leads);
    return cache;
}
static inline int cl_small(b_lean_obj_arg x) {return lean_is_scalar(x);}

LEAN_EXPORT lean_obj_res lean_hex_groebner_close_attempt(b_lean_obj_arg context,b_lean_obj_arg limits,
        b_lean_obj_arg index,b_lean_obj_arg basis,b_lean_obj_arg choices,uint8_t seeded,
        b_lean_obj_arg closed,b_lean_obj_arg fuel_arg,lean_obj_arg st,lean_obj_arg ws) {
    /* Closure = (cache, cursor, reducers); Workspace = table, statistics, support.
       `Statistics` starts with work and allocatedBytes; `Limits` has at least
       its three leading objects and seven scalar bytes; `Context` its two
       objects; `ReducerIndex` its three, the leaves bytes last; `ReducerCache`
       its six, the leads bytes last. */
    if(!cl_ctor(st,2,0) || !cl_cache(lean_ctor_get(st,0)) || !cl_ctor(lean_ctor_get(st,1),2,0) ||
       !cl_array(lean_ctor_get(lean_ctor_get(st,1),1)) || !cl_ctor(ws,3,0) ||
       !cl_ctor(lean_ctor_get(ws,1),2,0) || !cl_ctor(lean_ctor_get(ws,2),2,0) ||
       !cl_bytes(lean_ctor_get(lean_ctor_get(ws,2),0)) || !cl_array(lean_ctor_get(lean_ctor_get(ws,2),1)) ||
       !cl_ctor(limits,3,7) || !cl_ctor(context,2,0) || !cl_ctor(index,3,0) ||
       !cl_bytes(lean_ctor_get(index,2)) || !cl_array(basis)) cl_fail("argument shape");
    lean_object *cache=cl_field(st,0),*rest=cl_field(st,1);lean_dec(st);
    lean_object *cursor_o=cl_field(rest,0),*reducers=cl_field(rest,1);lean_dec(rest);
    lean_object *table=cl_field(ws,0),*statistics=cl_field(ws,1),*support=cl_field(ws,2);lean_dec(ws);
    lean_object *bits=cl_field(support,0),*queue=cl_field(support,1);lean_dec(support);
    uint64_t steps=0,work=0,allocated=0,cursor=0;
    lean_object *work_o=lean_ctor_get(statistics,0),*alloc_o=lean_ctor_get(statistics,1);
    /* Limits: work, packedBytes and monomials are its first fields; nativeMonomials
       is the seventh one-byte scalar. Keep synchronized with `Limits`. */
    unsigned limit_objs=lean_ctor_num_objs(limits);
    uint8_t native=lean_ctor_get_uint8(limits,limit_objs*sizeof(void*)+6);
    lean_object *mw_o=lean_ctor_get(limits,0),*mb_o=lean_ctor_get(limits,1),*mc_o=lean_ctor_get(limits,2);
    /* Context: the field is a single-UInt64 structure, stored as a scalar, so
       `variables` and `order` are its two object fields. */
    lean_object *order=lean_ctor_get(context,1),*vars_o=lean_ctor_get(context,0);
    if(!native || !lean_is_scalar(order) || (lean_unbox(order)!=1 && lean_unbox(order)!=2) ||
       !cl_small(mw_o) || !cl_small(mb_o) || !cl_small(mc_o) || !cl_small(vars_o) || !cl_small(cursor_o) ||
       !cl_small(work_o) || !cl_small(alloc_o) || !hit_layout(table)) goto finish;
    unsigned positions[4]={0,3,6,7};
    for(unsigned i=0;i<4;++i) if(!lean_is_scalar(lean_ctor_get(table,positions[i]))) goto finish;
    uint64_t max_work=lean_unbox(mw_o),packed=lean_unbox(mb_o),max_count=lean_unbox(mc_o);
    uint64_t vars=lean_unbox(vars_o),fuel=lean_is_scalar(fuel_arg)?lean_unbox(fuel_arg):UINT64_MAX;
    work=lean_unbox(work_o);allocated=lean_unbox(alloc_o);cursor=lean_unbox(cursor_o);
    lean_object *packed_view=lean_ctor_get(index,1);
    lean_inc(choices);
    int no_choices=lean_hex_groebner_choices_empty(choices);
    size_t nbasis=lean_array_size(basis);
    int bound=0;
    /* Base payload bytes of cache hits not yet counted in the cache
       (`ReducerCache.hit`). The count only matters when an insertion ages the
       young generation, so it is added before each insertion and at the end. */
    uint64_t hits=0;
    table=cl_exclusive(table);
    while(steps<fuel && cursor<lean_array_size(queue)) {
        lean_object *mo=lean_array_get_core(queue,cursor);
        if(!lean_is_scalar(mo)) break;
        uint64_t m=lean_unbox(mo);
        if(seeded) {
            lean_inc(closed);
            if(lean_hex_groebner_closed_contains(closed,mo)) {++cursor;++steps;continue;}
        }
        uint64_t w=work;
        uint64_t arity=lean_unbox(lean_ctor_get(table,0)),count=lean_unbox(lean_ctor_get(table,3));
        uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
        unsigned width=tag==0?1:tag==1?2:4;
        lean_object *exps=lean_ctor_get(table,1),*meta=lean_ctor_get(table,2);
        const uint8_t *arena=lean_sarray_cptr(exps),*md=lean_sarray_cptr(meta);
        if(count>UINT32_MAX || m>=count || arity!=vars) break;
        int64_t reducer=-1;int search=1;
        if(!no_choices) {
            lean_inc(choices);
            lean_object *r=lean_hex_groebner_choice_find(choices,mo);
            if(!lean_is_scalar(r)) {lean_dec(r);break;}
            uint64_t rv=lean_unbox(r);
            if(rv) {
                --rv;
                if(work>max_work || vars+1>max_work-work) break;
                w=work+vars+1;
                if(rv<nbasis) {
                    if(!cl_element(lean_array_get_core(basis,rv))) break;
                    lean_object *gs=lean_ctor_get(lean_ctor_get(lean_array_get_core(basis,rv),0),0);
                    if(lean_sarray_size(gs)>=4) {
                        uint64_t a=hit_read32(lean_sarray_cptr(gs));
                        int divides=a<count;
                        if(divides) {
                            uint64_t da=hit_read64(md+a*24),dm=hit_read64(md+m*24);
                            uint64_t ka=hit_read64(md+a*24+8),km=hit_read64(md+m*24+8);
                            divides=da<=dm && (ka&km)==ka;
                            for(uint64_t i=0;divides && i<arity;++i)
                                divides=read_le(arena+(a*arity+i)*width,width)<=read_le(arena+(m*arity+i)*width,width);
                        }
                        if(divides) {reducer=(int64_t)rv;search=0;}
                    }
                }
            }
        }
        if(search) {
            if(!cl_ctor(packed_view,1,0)) break;
            lean_object *view=lean_ctor_get(packed_view,0);
            /* The packed trie: arity, node and edge bytes, then a UInt64. */
            if(!cl_ctor(view,3,8) || !lean_is_scalar(lean_ctor_get(view,0)) ||
               !cl_bytes(lean_ctor_get(view,1)) || !cl_bytes(lean_ctor_get(view,2))) break;
            const uint8_t *vn=lean_sarray_cptr(lean_ctor_get(view,1)),*ve=lean_sarray_cptr(lean_ctor_get(view,2));
            size_t vnb=lean_sarray_size(lean_ctor_get(view,1)),veb=lean_sarray_size(lean_ctor_get(view,2));
            uint64_t varity=lean_unbox(lean_ctor_get(view,0));
            lean_object *leaves=lean_ctor_get(index,2);
            /* `ReducerIndex.seed` from the remembered reducer. */
            uint32_t seed=0;
            uint64_t hint=cl_hint(cache,m);
            if(hint && 4*hint<=lean_sarray_size(leaves)) {
                uint64_t node=hit_read32(lean_sarray_cptr(leaves)+4*(hint-1));
                if(w>max_work || max_work-w<1) break;
                if(node<vnb/24 && trie_read(vn+node*24+12,4)==hint) {
                    if(vars+2>max_work-w) break;
                    w+=vars+2;
                    uint64_t a=trie_read(vn+node*24+20,4);
                    if(a<count && hit_divides(md,arena,arity,width,a,m)) {
                        seed=(uint32_t)hint;
                    }
                } else w+=1;
            }
            /* `find` keeps a seeded reducer without a walk. */
            if(seed) reducer=(int64_t)seed-1;
            else {
                uint64_t remaining=max_work>=w?max_work-w:0;
                if(remaining>32768) remaining=32768;
                struct trie_result tr=trie_lookup_from(varity,
                    lean_ctor_get_uint64(view,3*sizeof(void*)),width,count,m,arena,lean_sarray_size(exps),
                    md,lean_sarray_size(meta),vn,vnb,ve,veb,remaining,0,0,0);
                if(tr.status!=1) break;
                w+=tr.work;
                if(tr.key) reducer=(int64_t)tr.key-1;
            }
        }
        if(reducer<0) {cache=cl_remember(cache,m,0);work=w;++cursor;++steps;continue;}
        if((size_t)reducer>=nbasis) break;
        lean_object *elem=lean_array_get_core(basis,(size_t)reducer);
        if(!cl_element(elem)) break;
        lean_object *g=lean_ctor_get(elem,0),*gs=lean_ctor_get(g,0),*gc=lean_ctor_get(g,1);
        size_t gbytes=lean_sarray_size(gs),terms=gbytes/4;
        if(!terms || gbytes%4) break;
        uint64_t degree=hit_read64(md+m*24);
        if((width==1 && degree>255) || (width==2 && degree>65535)) break;
        if(count+terms+1>=max_count) break;
        uint64_t batch=PRODUCT_QUANTUM/(3*arity+4);if(batch>PRODUCT_TERMS) batch=PRODUCT_TERMS;
        if(batch<=1) break;
        uint64_t capacity=lean_sarray_size(lean_ctor_get(table,5))/8;
        uint64_t per=(count+terms+2)*(arity+1)+4096,bit_bytes=(count+terms+1+7)/8;
        uint64_t need_work=(terms+2)*per+1+gbytes+lean_sarray_size(gc)+terms+bit_bytes+
            4*capacity+28*(count+terms+1);
        if(w>max_work || need_work>max_work-w) break;
        uint64_t tb=cl_table_bytes(table);
        uint64_t need_bytes=gbytes+8+bit_bytes+(terms+1)*(arity*width+28)+arity*4+28+64+
            24*capacity+96*(count+terms+1);
        if(allocated+tb>packed || need_bytes>packed-allocated-tb) break;
        /* Admitted: the remembered reducer, the quotient, the cached product,
           the reducer and its support. */
        uint64_t lead=hit_read32(lean_sarray_cptr(gs)),q;
        cache=cl_remember(cache,m,(uint64_t)reducer+1);
        cl_set_nat(table,7,w);
        table=cl_quotient(table,m,lead,max_count,packed-allocated,max_work,&q);
        if(!hit_layout(table)) cl_fail("quotient table");
        table=cl_exclusive(table);
        w=lean_unbox(lean_ctor_get(table,7));
        if(!bound) {
            lean_inc(context);cache=lean_hex_groebner_cache_bind(cache,context);bound=1;
            if(!cl_cache(cache)) cl_fail("bound cache");
        }
        uint64_t qdeg=hit_read64(lean_sarray_cptr(lean_ctor_get(table,2))+q*24);
        lean_object *product=NULL;
        if(qdeg==0) {product=g;lean_inc(g);}
        else {
            w+=1;
            int cacheable=q<=UINT32_MAX && lead<=UINT32_MAX,store=0;
            uint64_t key=lead<<32|q;
            if(cacheable) {
                lean_object *y=CL_FIND(lean_ctor_get(cache,1),key);
                if(y) {
                    lean_object *eb=lean_ctor_get(y,0),*ep=lean_ctor_get(y,1);
                    w+=gbytes+lean_sarray_size(gc);
                    if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {
                        product=ep;lean_inc(ep);
                        hits+=gbytes+lean_sarray_size(gc);
                    }
                } else {
                    lean_object *o=CL_FIND(lean_ctor_get(cache,2),key);
                    if(o) {
                        lean_object *eb=lean_ctor_get(o,0),*ep=lean_ctor_get(o,1);
                        w+=gbytes+lean_sarray_size(gc);
                        if(cl_same_bytes(lean_ctor_get(eb,0),gs) && cl_same_bytes(lean_ctor_get(eb,1),gc)) {
                            product=ep;lean_inc(ep);
                            hits+=gbytes+lean_sarray_size(gc);
                            if(allocated+cl_table_bytes(table)+8<=packed) {
                                /* `eb` and `ep` are borrowed from the cache: own them
                                   before the cache is updated. */
                                allocated+=8;lean_inc(eb);lean_inc(ep);
                                cache=cl_hits(cache,&hits);
                                cache=lean_hex_groebner_cache_keep(cache,key,eb,ep);
                                if(!cl_cache(cache)) cl_fail("kept cache");
                            }
                        }
                    }
                }
                store=product==NULL;
            }
            if(!product) {
                product=cl_multiply(&table,g,q,&w,&allocated,packed,max_count,max_work);
                if(store && allocated+cl_table_bytes(table)+8<=packed) {
                    cache=cl_hits(cache,&hits);
                    allocated+=8;lean_inc(g);lean_inc(product);
                    cache=lean_hex_groebner_cache_keep(cache,key,g,product);
                    if(!cl_cache(cache)) cl_fail("kept cache");
                }
            }
        }
        lean_object *sugar=lean_nat_add(lean_ctor_get(elem,1),lean_box(qdeg));
        lean_object *row=lean_alloc_ctor(0,4,0);
        lean_ctor_set(row,0,lean_box((size_t)reducer));lean_ctor_set(row,1,lean_box(q));
        lean_ctor_set(row,2,product);lean_ctor_set(row,3,sugar);
        reducers=lean_array_push(reducers,row);
        lean_object *ps=lean_ctor_get(product,0);
        size_t pbytes=lean_sarray_size(ps);
        if(pbytes%4) cl_fail("support size");
        w+=pbytes/4;
        if(pbytes) {
            uint64_t now=lean_unbox(lean_ctor_get(table,3)),size=(now+7)/8,old=lean_sarray_size(bits);
            if(old<size) {
                w+=size-old;allocated+=size-old;
                bits=hit_extend(bits,size);
                memset(lean_sarray_cptr(bits)+old,0,size-old);
            } else bits=lean_sarray_ensure_exclusive(bits);
            uint8_t *target=lean_sarray_cptr(bits);
            const uint8_t *ids=lean_sarray_cptr(ps);
            /* Identifiers before the one `support_scan` returns are in range
               and marked; at most one vector step per sixteen identifiers. */
            size_t words=lean_sarray_capacity(bits)/4,terms=pbytes/4;
            for(size_t i=0;(i=support_scan(target,words,ids,i,terms,now))<terms;) {
                for(size_t end=terms-i<16?terms:i+16;i<end;++i) {
                    uint64_t id=hit_read32(ids+i*4);
                    if(id>=now) cl_fail("support identifier");
                    uint8_t mask=(uint8_t)(1u<<(id%8));
                    if(!(target[id/8]&mask)) {
                        target[id/8]|=mask;
                        queue=lean_array_push(queue,lean_box(id));
                    }
                }
            }
        }
        if(w>max_work || allocated>packed) cl_fail("allowance");
        work=w;++cursor;++steps;
    }
    cache=cl_hits(cache,&hits);
    if(steps) {
        statistics=cl_exclusive(statistics);
        cl_set_nat(statistics,0,work);cl_set_nat(statistics,1,allocated);
        lean_dec(cursor_o);cursor_o=lean_uint64_to_nat(cursor);
    }
finish:;
    lean_object *sp=lean_alloc_ctor(0,2,0);lean_ctor_set(sp,0,bits);lean_ctor_set(sp,1,queue);
    lean_object *w_out=lean_alloc_ctor(0,3,0);
    lean_ctor_set(w_out,0,table);lean_ctor_set(w_out,1,statistics);lean_ctor_set(w_out,2,sp);
    lean_object *r2=lean_alloc_ctor(0,2,0);lean_ctor_set(r2,0,cursor_o);lean_ctor_set(r2,1,reducers);
    lean_object *c_out=lean_alloc_ctor(0,2,0);lean_ctor_set(c_out,0,cache);lean_ctor_set(c_out,1,r2);
    lean_object *out=lean_alloc_ctor(0,3,0);
    lean_ctor_set(out,0,lean_uint64_to_nat(steps));lean_ctor_set(out,1,c_out);lean_ctor_set(out,2,w_out);
    return out;
}
