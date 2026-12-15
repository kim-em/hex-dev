/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Rewriter scan of signature F4's rewrite criterion (HexGroebner/NativeRewrite.lean).

   `lean_hex_groebner_rewriter` computes `Native.Rewrite.scanPortable`. On its
   fast range it scans directly; everywhere else, including the first member
   outside it, it passes all of its arguments to the exported portable
   definition, which is the reference. The scan is pure, so abandoning it
   part-way is unobservable.

   MonomialTable has eight object fields (arity, exponents, metadata, count,
   workspace, index, hashBits, work) and one trailing Width byte (u8=0, u16=1,
   u32=2); `ffi/monomial_hit.c` binds the same layout. The fast range is an
   unchanged layout, scalar arity and count, exponents of exactly
   count*arity*width bytes, metadata of exactly count*24 bytes (degree, mask
   and hash as little-endian u64 words), one of the orders lex, grlex and
   grevlex (the scalars 0, 1 and 2), a scalar target below count, and members
   that are scalars with a scalar rank and a packed u32 Schreyer identifier
   below count.

   A member is a candidate when its Schreyer monomial divides the target: the
   cached degree no larger, the support mask a subset, then every exponent no
   larger. A candidate replaces the current choice when its rank is larger, or
   equal with a larger Schreyer monomial in the order: distinct monomials
   compare by cached degree first for grlex and grevlex, then by the first
   differing exponent (lex, grlex) or the last one with the comparison reversed
   (grevlex). No pointer is retained and nothing is mutated. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

extern lean_object *lean_hex_groebner_rewriter_portable(lean_obj_arg table, lean_obj_arg order,
    lean_obj_arg members, lean_obj_arg schreyer, lean_obj_arg rank, lean_obj_arg target);

typedef struct {
    const uint8_t *exponents,*metadata;
    uint64_t arity,count;
    size_t row;
    unsigned width;
} rewrite_table;

static inline uint64_t rewrite_read(const uint8_t *p, unsigned width) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    switch(width) {
    case 1: return p[0];
    case 2: {uint16_t v; memcpy(&v,p,2); return v;}
    case 4: {uint32_t v; memcpy(&v,p,4); return v;}
    default: {uint64_t v; memcpy(&v,p,8); return v;}
    }
#else
    uint64_t out=0;
    for(unsigned k=0;k<width;++k) out|=(uint64_t)p[k]<<(8*k);
    return out;
#endif
}

/* The table layout bound by `ffi/monomial_hit.c`, with its geometry; see the
   header comment. */
static int rewrite_layout(b_lean_obj_arg table, rewrite_table *t) {
    if(lean_is_scalar(table) || !lean_is_ctor(table) || lean_ctor_num_objs(table)!=8) return 0;
    for(unsigned k=1;k<=2;++k) {
        lean_object *bytes=lean_ctor_get(table,k);
        if(lean_is_scalar(bytes) || !lean_is_sarray(bytes) || lean_sarray_elem_size(bytes)!=1)
            return 0;
    }
    lean_object *arity=lean_ctor_get(table,0),*count=lean_ctor_get(table,3);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    if(!lean_is_scalar(arity) || !lean_is_scalar(count) || tag>2) return 0;
    t->arity=lean_unbox(arity); t->count=lean_unbox(count);
    t->width=tag==0?1:tag==1?2:4;
    size_t exponent_bytes,metadata_bytes;
    if(__builtin_mul_overflow((size_t)t->count,(size_t)t->arity,&exponent_bytes) ||
       __builtin_mul_overflow(exponent_bytes,(size_t)t->width,&exponent_bytes) ||
       __builtin_mul_overflow((size_t)t->count,(size_t)24,&metadata_bytes) ||
       exponent_bytes!=lean_sarray_size(lean_ctor_get(table,1)) ||
       metadata_bytes!=lean_sarray_size(lean_ctor_get(table,2)) ||
       t->arity>SIZE_MAX/t->width) return 0;
    t->exponents=lean_sarray_cptr(lean_ctor_get(table,1));
    t->metadata=lean_sarray_cptr(lean_ctor_get(table,2));
    t->row=(size_t)t->arity*t->width;
    return 1;
}

static int rewrite_divides(const rewrite_table *t, uint64_t a, uint64_t b) {
    const uint8_t *ma=t->metadata+a*24,*mb=t->metadata+b*24;
    uint64_t mask=rewrite_read(ma+8,8);
    if(rewrite_read(ma,8)>rewrite_read(mb,8) || (mask&rewrite_read(mb+8,8))!=mask) return 0;
    const uint8_t *x=t->exponents+a*t->row,*y=t->exponents+b*t->row;
    for(size_t k=0;k<t->row;k+=t->width)
        if(rewrite_read(x+k,t->width)>rewrite_read(y+k,t->width)) return 0;
    return 1;
}

/* Whether `a` is greater than `b` in the order. */
static int rewrite_greater(const rewrite_table *t, unsigned order, uint64_t a, uint64_t b) {
    if(a==b) return 0;
    if(order!=0) {
        uint64_t da=rewrite_read(t->metadata+a*24,8),db=rewrite_read(t->metadata+b*24,8);
        if(da!=db) return da>db;
    }
    const uint8_t *x=t->exponents+a*t->row,*y=t->exponents+b*t->row;
    for(size_t k=0;k<t->arity;++k) {
        size_t i=order==2?t->arity-1-k:k;
        uint64_t u=rewrite_read(x+i*t->width,t->width),v=rewrite_read(y+i*t->width,t->width);
        if(u!=v) return order==2?u<v:u>v;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_rewriter(b_lean_obj_arg table, b_lean_obj_arg order,
        b_lean_obj_arg members, b_lean_obj_arg schreyer, b_lean_obj_arg rank, lean_obj_arg target) {
    rewrite_table t;
    if(!rewrite_layout(table,&t) || !lean_is_scalar(order) || lean_unbox(order)>2 ||
       !lean_is_scalar(target) || lean_unbox(target)>=t.count) goto portable;
    unsigned o=(unsigned)lean_unbox(order);
    uint64_t goal=lean_unbox(target);
    const uint8_t *labels=lean_sarray_cptr(schreyer);
    size_t labels_size=lean_sarray_size(schreyer),ranks=lean_array_size(rank);
    lean_object **ids=lean_array_cptr(members),**rank_ids=lean_array_cptr(rank);
    size_t n=lean_array_size(members);
    int found=0;
    uint64_t best=0,best_rank=0,best_sc=0;
    for(size_t j=0;j<n;++j) {
        lean_object *id=ids[j];
        if(!lean_is_scalar(id)) goto portable;
        uint64_t k=lean_unbox(id);
        if(labels_size<4 || k>=ranks || k>(labels_size-4)/4 || !lean_is_scalar(rank_ids[k]))
            goto portable;
        uint64_t sc=rewrite_read(labels+4*k,4);
        if(sc>=t.count) goto portable;
        if(!rewrite_divides(&t,sc,goal)) continue;
        uint64_t rk=lean_unbox(rank_ids[k]);
        if(!found || rk>best_rank || (rk==best_rank && rewrite_greater(&t,o,sc,best_sc))) {
            found=1; best=k; best_rank=rk; best_sc=sc;
        }
    }
    if(!found) return lean_box(0);
    lean_object *some=lean_alloc_ctor(1,1,0);
    lean_ctor_set(some,0,lean_box(best));
    return some;
portable:
    lean_inc(table); lean_inc(order); lean_inc(members); lean_inc(schreyer); lean_inc(rank);
    return lean_hex_groebner_rewriter_portable(table,order,members,schreyer,rank,target);
}
