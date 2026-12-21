/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#include <lean/lean.h>
#include <stdlib.h>
#ifndef HEX_GROEBNER_HIT_HELPERS
#define HEX_GROEBNER_NO_LEAN
#include "row_update.c"
#endif

/* `close_attempt.c` includes this file for its static helpers, with the
   exports made private so that only this object defines them. */
#ifndef HEX_GROEBNER_HIT_EXPORT
#define HEX_GROEBNER_HIT_EXPORT LEAN_EXPORT
#endif

#ifndef HEX_GROEBNER_HIT_FOUND
#define HEX_GROEBNER_HIT_FOUND() ((void)0)
#endif

#ifndef HEX_GROEBNER_DEFERRED
#define HEX_GROEBNER_DEFERRED() ((void)0)
#endif
#ifndef HEX_GROEBNER_UNIQUE_ALIAS
#define HEX_GROEBNER_UNIQUE_ALIAS(mask) ((void)(mask))
#endif

#ifndef HEX_GROEBNER_INSERT_FOUND
#define HEX_GROEBNER_INSERT_FOUND() ((void)0)
#endif

#ifndef HEX_GROEBNER_TABLE_UNIQUE
#define HEX_GROEBNER_TABLE_UNIQUE() ((void)0)
#endif

static uint64_t hit_mix(uint64_t h) {
    h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
    return h^(h>>31);
}

/* An explicitly borrowed alias may force a copy without violating the owned
   arena's linear contract. Other sharing retains the runtime's diagnostics. */
static lean_obj_res hit_extend_alias(lean_obj_arg bytes,size_t size,int alias) {
    size_t old=lean_sarray_size(bytes);
    if(lean_is_exclusive(bytes) && lean_sarray_capacity(bytes)>=size) {
        lean_sarray_set_size(bytes,size);return bytes;
    }
    size_t capacity=old<=SIZE_MAX/2?old*2:size;
    if(capacity<size) capacity=size;
    if(alias || lean_is_exclusive(bytes)) {
        int linear=lean_sarray_is_marked_linear(bytes);
        bytes=lean_copy_sarray(bytes,capacity);
        if(linear) lean_sarray_mark_linear_core(bytes);
    } else bytes=lean_copy_sarray_nonlinear(bytes,capacity);
    lean_sarray_set_size(bytes,size);return bytes;
}
static lean_obj_res hit_extend(lean_obj_arg bytes,size_t size) {
    return hit_extend_alias(bytes,size,0);
}
static lean_obj_res hit_exclusive_alias(lean_obj_arg bytes,int alias) {
    if(!alias) return lean_sarray_ensure_exclusive(bytes);
    int linear=lean_sarray_is_marked_linear(bytes);
    bytes=lean_copy_sarray(bytes,lean_sarray_capacity(bytes));
    if(linear) lean_sarray_mark_linear_core(bytes);
    return bytes;
}
/* Little-endian words of the packed arenas, as one load or store on
   little-endian hosts. */
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
enum {hit_little_endian=1};
#else
enum {hit_little_endian=0};
#endif
static inline uint64_t hit_read32(const uint8_t *p) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint32_t value;memcpy(&value,p,4);return value;
#else
    return read_le(p,4);
#endif
}
static inline void hit_write32(uint8_t *p,uint64_t value) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint32_t word=(uint32_t)value;memcpy(p,&word,4);
#else
    write_le(p,4,value);
#endif
}
static inline uint64_t hit_read64(const uint8_t *p) {
    return hit_read32(p)|(hit_read32(p+4)<<32);
}
static void hit_write64(uint8_t *p,uint64_t value) {
    hit_write32(p,value);hit_write32(p+4,value>>32);
}

/* `MonomialIndex.zeroBytes`: one zero-filled allocation. */
HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_zero_bytes(b_lean_obj_arg count) {
    if(!lean_is_scalar(count)) lean_internal_panic_out_of_memory();
    size_t n=lean_unbox(count);
    lean_object *bytes=lean_alloc_sarray(1,n,n);
    memset(lean_sarray_cptr(bytes),0,n);
    return bytes;
}

/* The table with its fields owned: the table itself when exclusive, otherwise
   a fresh constructor holding references to the shared table's fields. Fields
   are then replaced in place, so a lookup moves no field it leaves unchanged. */
static lean_object *hit_own(lean_obj_arg table) {
    if(lean_is_exclusive(table)) return table;
    lean_object *updated=lean_alloc_ctor(0,8,1);
    for(unsigned i=0;i<8;++i) {
        lean_object *field=lean_ctor_get(table,i);lean_inc(field);lean_ctor_set(updated,i,field);
    }
    lean_ctor_set_uint8(updated,8*sizeof(void*),lean_ctor_get_uint8(table,8*sizeof(void*)));
    lean_dec(table);
    return updated;
}
/* Only a complete, bounded lookup or same-width, same-capacity insertion is handled here. All unsupported
   inputs and every error or growth boundary return deferred input unchanged.
   The stack workspace plus candidate comparisons visit at most 4096 coordinates;
   occupied probed slots are limited to 4096 as well.
   Returns the updated table with the identifier in `*id`, or the unchanged
   table with `*id` set to UINT64_MAX; identifiers are below 2^32. */
static lean_obj_res hit_compute(lean_obj_arg table,uint8_t operation,
        lean_obj_arg a,lean_obj_arg b,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work,lean_obj_arg initial_work,uint64_t *id) {
    lean_object *arity_arg=lean_ctor_get(table,0),*count_arg=lean_ctor_get(table,3);
    lean_object *bits_arg=lean_ctor_get(table,6);
    if(!lean_is_scalar(arity_arg) || !lean_is_scalar(count_arg) || !lean_is_scalar(bits_arg) ||
       !lean_is_scalar(a) || !lean_is_scalar(b) || !lean_is_scalar(max_work) ||
       !lean_is_scalar(initial_work)) goto fallback;
    uint64_t arity=lean_unbox(arity_arg),count=lean_unbox(count_arg),bits=lean_unbox(bits_arg);
    uint64_t left=lean_unbox(a),right=lean_unbox(b),work=lean_unbox(initial_work);
    uint64_t allowance=lean_unbox(max_work);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    lean_object *exponents=lean_ctor_get(table,1),*metadata=lean_ctor_get(table,2);
    lean_object *slots=lean_ctor_get(table,5),*workspace=lean_ctor_get(table,4);
    size_t slot_bytes=lean_sarray_size(slots),capacity=slot_bytes/8,size;
    if(!arity || arity>2047 || count>UINT32_MAX || bits>64 || operation>2 ||
       left>=count || right>=count || work>allowance || arity>allowance-work ||
       slot_bytes%8 || !capacity || (capacity&(capacity-1)) || capacity<count*4 ||
       lean_sarray_size(metadata)!=count*24)
        goto fallback;
    size=(size_t)arity*4+28;
    uint8_t prepared[2047*4+28];
    if(width==1 && operation!=0 && arity<=64 &&
       monomial_shape(operation,width,arity,count,left,right,lean_sarray_size(exponents),size)) {
        /* `prepare_monomial` for byte coordinates of a product or quotient,
           with the operation and width fixed. */
        const uint8_t *x=lean_sarray_cptr(exponents)+(size_t)left*arity,
            *y=lean_sarray_cptr(exponents)+(size_t)right*arity;
        uint64_t degree=0,mask=0,sum=0,largest=0;
        for(size_t i=0;i<(size_t)arity;++i) {
            uint64_t a=x[i],b=y[i];
            if(operation==2 && b>a) goto fallback;
            uint64_t z=operation==1?a+b:a-b;
            hit_write32(prepared+4*i,z);
            degree+=z;mask|=(uint64_t)(z!=0)<<i;sum+=z*monomial_weight(i);
            if(z>largest) largest=z;
        }
        hit_write64(prepared+arity*4,degree);hit_write64(prepared+arity*4+8,mask);
        hit_write64(prepared+arity*4+16,sum);hit_write32(prepared+arity*4+24,largest);
    } else if(!prepare_monomial(operation,width,arity,count,left,right,
        lean_sarray_cptr(exponents),lean_sarray_size(exponents),prepared,size)) goto fallback;
    if(operation==1) {
        const uint8_t *meta=lean_sarray_cptr(metadata),*ma=meta+left*24,*mb=meta+right*24;
        hit_write64(prepared+arity*4,hit_read64(ma)+hit_read64(mb));
        hit_write64(prepared+arity*4+8,hit_read64(ma+8)|hit_read64(mb+8));
        if(bits==64) hit_write64(prepared+arity*4+16,hit_read64(ma+16)+hit_read64(mb+16));
    }
    work+=arity;
    uint64_t hash=read_le(prepared+arity*4+16,4) |
        (read_le(prepared+arity*4+20,4)<<32);
    if(bits<64) hash&=(UINT64_C(1)<<bits)-1;
    uint64_t mixed=hit_mix(hash),key=mixed>>32;
    size_t pos=(size_t)(mixed&(capacity-1));
    const uint8_t *slot_data=lean_sarray_cptr(slots);
    uint64_t link=hit_read32(slot_data+pos*8);
    uint64_t visits=0,coordinates=arity,found=UINT64_MAX;
    /* `combinePacked` reads at most count+1 slots: a hit may be the last of
       them, but a miss must reach an empty slot within them. */
    while(link && visits<=count && visits<4096) {
        if(work>=allowance) goto fallback;
        ++work;++visits;
        uint64_t id=link-1;
        if(id>=count) goto fallback;
        uint64_t stored=hit_read32(slot_data+pos*8+4);
        pos=(pos+1)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(coordinates+arity>4096 || arity>allowance-work) goto fallback;
        coordinates+=arity;work+=arity;
        if(width==1 && arity<=64) {
            /* `equal_monomial` on byte coordinates. */
            const uint8_t *row=lean_sarray_cptr(exponents)+(size_t)id*arity;
            uint32_t differ=0;
            for(size_t i=0;i<(size_t)arity;++i) differ|=row[i]^(uint32_t)hit_read32(prepared+4*i);
            if(!differ) {found=id;break;}
        } else if(equal_monomial(width,arity,id,lean_sarray_cptr(exponents),
            lean_sarray_size(exponents),prepared,size)) {found=id;break;}
    }
    int append=found==UINT64_MAX;
    if(append) {
        if(link || visits>count || count>=UINT32_MAX || !lean_is_scalar(max_count) || !lean_is_scalar(max_bytes) ||
           count>=lean_unbox(max_count) || (count+1)*8>capacity) goto fallback;
        uint64_t largest=read_le(prepared+arity*4+24,4);
        if((width==1 && largest>255) || (width==2 && largest>65535)) goto fallback;
        uint64_t needed=(count+1)*(arity*width+24)+size+slot_bytes;
        if(needed>lean_unbox(max_bytes) || needed>=SIZE_MAX || work>allowance ||
           arity+2>allowance-work) goto fallback;
        work+=arity+2;found=count;
    }
    if(work-lean_unbox(initial_work)>4096) goto fallback;
    if(append) HEX_GROEBNER_INSERT_FOUND();
    HEX_GROEBNER_HIT_FOUND();
    /* Consume the table before mutating the moved workspace. Shared tables and
       caller aliases retain their own references and force a copy. */
    int exclusive=lean_is_exclusive(table);
    if(exclusive && append && lean_sarray_size(workspace)==size) {
        unsigned aliases=(workspace==exponents?1:0)|(workspace==metadata?2:0)|
            (workspace==slots?4:0);
        if(aliases) HEX_GROEBNER_UNIQUE_ALIAS(aliases);
    }
    if(exclusive) HEX_GROEBNER_TABLE_UNIQUE();
    lean_object *updated=hit_own(table);
    lean_object *w=lean_ctor_get(updated,4);
    if(lean_sarray_size(w)!=size) {lean_dec(w);w=lean_alloc_sarray(1,size,size);}
    else w=lean_sarray_ensure_exclusive(w);
    lean_ctor_set(updated,4,w);
    memcpy(lean_sarray_cptr(w),prepared,size);
    if(append) {
        size_t exponent_bytes=(size_t)count*(size_t)arity*width;
        lean_object *e=hit_extend(lean_ctor_get(updated,1),exponent_bytes+(size_t)arity*width);
        lean_ctor_set(updated,1,e);
        for(size_t i=0;i<(size_t)arity;++i)
            write_le(lean_sarray_cptr(e)+exponent_bytes+i*width,width,read_le(prepared+i*4,4));
        lean_object *md=hit_extend(lean_ctor_get(updated,2),(size_t)(count+1)*24);
        lean_ctor_set(updated,2,md);
        uint8_t *m=lean_sarray_cptr(md)+(size_t)count*24;
        memcpy(m,prepared+(size_t)arity*4,16);hit_write64(m+16,hash);
        lean_object *sl=lean_sarray_ensure_exclusive(lean_ctor_get(updated,5));
        lean_ctor_set(updated,5,sl);
        hit_write32(lean_sarray_cptr(sl)+pos*8,count+1);
        hit_write32(lean_sarray_cptr(sl)+pos*8+4,key);
        lean_dec(lean_ctor_get(updated,3));lean_ctor_set(updated,3,lean_uint64_to_nat(count+1));
    }
    lean_dec(lean_ctor_get(updated,7));lean_ctor_set(updated,7,lean_uint64_to_nat(work));
    lean_dec(a);lean_dec(b);lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);lean_dec(initial_work);
    *id=found;return updated;
fallback:
    HEX_GROEBNER_DEFERRED();
    lean_dec(a);lean_dec(b);lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);lean_dec(initial_work);
    *id=UINT64_MAX;return table;
}

/* MonomialTable has eight object fields and one trailing Width byte;
   MonomialIndex is a single-field structure, represented by its slot array.
   Attempt tags are accepted=0/deferred=1, InternResult is a two-field
   constructor and Except.ok has tag1.
   Object counts do not detect reordered fields or changes to the scalar area.
   Keep the complete ABI synchronized with Monomial.lean and MonomialIndex.lean.
   Every kernel below checks it before it reads a table field, which is what
   lets this object drop the `lean.h` assertions (see `groebnerCompiler` in the
   lakefile). It stays out of line: inlined into the product batch it raises
   register pressure in the probe loop, which then spills. */
static __attribute__((noinline)) int hit_layout(b_lean_obj_arg table) {
    if(lean_is_scalar(table) || !lean_is_ctor(table) ||
       lean_ctor_num_objs(table)!=8) return 0;
    unsigned positions[4]={1,2,4,5};
    for(unsigned i=0;i<4;++i) {
        lean_object *bytes=lean_ctor_get(table,positions[i]);
        if(lean_is_scalar(bytes) || !lean_is_sarray(bytes) ||
           lean_sarray_elem_size(bytes)!=1) return 0;
    }
    return lean_ctor_get_uint8(table,8*sizeof(void*))<=2;
}

/* `MonomialTable.attempt` without its result objects: the updated table and
the identifier, or the unchanged table and UINT64_MAX (see `hit_compute`).
Native callers in C use it directly. */
static __attribute__((noinline,unused)) lean_obj_res hit_combine(lean_obj_arg table,uint8_t operation,
        lean_obj_arg a,lean_obj_arg b,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work,uint8_t native,uint64_t *id) {
    if(!hit_layout(table)) goto fallback_owned;
    lean_object *arity_arg=lean_ctor_get(table,0),*count_arg=lean_ctor_get(table,3);
    lean_object *work_arg=lean_ctor_get(table,7);
    if(!native || !lean_is_scalar(arity_arg) || !lean_is_scalar(count_arg) ||
       !lean_is_scalar(work_arg) || !lean_is_scalar(a) || !lean_is_scalar(b) ||
       !lean_is_scalar(max_work) || !lean_is_scalar(max_bytes)) goto fallback_owned;
    uint64_t arity=lean_unbox(arity_arg),count=lean_unbox(count_arg),work=lean_unbox(work_arg);
    uint64_t left=lean_unbox(a),right=lean_unbox(b),allowed=lean_unbox(max_work);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    lean_object *exponents=lean_ctor_get(table,1),*metadata=lean_ctor_get(table,2);
    lean_object *workspace=lean_ctor_get(table,4),*slots=lean_ctor_get(table,5);
    size_t slot_bytes=lean_sarray_size(slots),capacity=slot_bytes/8;
    if(!arity || arity>2047 || !count || count>UINT32_MAX || left>=count || right>=count ||
       lean_sarray_size(exponents)!=count*arity*width || lean_sarray_size(metadata)!=count*24 ||
       slot_bytes%8 || capacity<count*4 ||
       (capacity&(capacity-1)) || work>allowed || arity>allowed-work) goto fallback_owned;
    uint64_t reserved=arity*4+28,ws=lean_sarray_size(workspace);
    if(ws>reserved) reserved=ws;
    uint64_t bytes=lean_sarray_size(exponents)+lean_sarray_size(metadata);
    if(slot_bytes>UINT64_MAX-bytes) goto fallback_owned;
    bytes+=slot_bytes;
    if(reserved>UINT64_MAX-bytes) goto fallback_owned;
    bytes+=reserved;
    if(bytes>lean_unbox(max_bytes) || bytes>=SIZE_MAX) goto fallback_owned;
    return hit_compute(table,operation,a,b,max_count,max_bytes,max_work,
        lean_uint64_to_nat(work+arity),id);
fallback_owned:
    HEX_GROEBNER_DEFERRED();
    lean_dec(a);lean_dec(b);lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);
    *id=UINT64_MAX;return table;
}

/* `MonomialTable.attempt`: Attempt.accepted (InternResult (Except.ok id) table)
   or Attempt.deferred table. */
__attribute__((noinline)) HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_combine_owned(lean_obj_arg table,uint8_t operation,
        lean_obj_arg a,lean_obj_arg b,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work,uint8_t native) {
    uint64_t found;
    lean_object *t=hit_combine(table,operation,a,b,max_count,max_bytes,max_work,native,&found);
    if(found==UINT64_MAX) {
        lean_object *deferred=lean_alloc_ctor(1,1,0);lean_ctor_set(deferred,0,t);return deferred;
    }
    lean_object *ok=lean_alloc_ctor(1,1,0);lean_ctor_set(ok,0,lean_uint64_to_nat(found));
    lean_object *result=lean_alloc_ctor(0,2,0);
    lean_ctor_set(result,0,ok);lean_ctor_set(result,1,t);
    lean_object *accepted=lean_alloc_ctor(0,1,0);lean_ctor_set(accepted,0,result);
    return accepted;
}

/* `MonomialTable.hit`: Hit (table, code), where code is the identifier plus
   one, and a deferred attempt returns the unchanged table with code 0. Hit has
   two object fields and no scalars. */
__attribute__((noinline)) HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_combine_hit(lean_obj_arg table,uint8_t operation,
        lean_obj_arg a,lean_obj_arg b,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work,uint8_t native) {
    uint64_t found;
    lean_object *t=hit_combine(table,operation,a,b,max_count,max_bytes,max_work,native,&found);
    lean_object *result=lean_alloc_ctor(0,2,0);
    lean_ctor_set(result,0,t);
    lean_ctor_set(result,1,found==UINT64_MAX?lean_box(0):lean_uint64_to_nat(found+1));
    return result;
}

/* `MonomialTable.Hit.next`: `hit` on the table of an earlier result with first
   operand its code minus one, written into that result's cell when it is
   exclusive. */
__attribute__((noinline)) HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_combine_next(lean_obj_arg h,uint8_t operation,
        lean_obj_arg b,lean_obj_arg max_count,lean_obj_arg max_bytes,lean_obj_arg max_work,uint8_t native) {
    lean_object *table=lean_ctor_get(h,0),*code=lean_ctor_get(h,1);
    lean_object *a=lean_nat_sub(code,lean_box(1));
    if(lean_is_exclusive(h)) {
        lean_dec(code);
    } else {
        lean_inc(table);lean_dec_ref(h);
        h=lean_alloc_ctor(0,2,0);
    }
    uint64_t found;
    lean_object *t=hit_combine(table,operation,a,b,max_count,max_bytes,max_work,native,&found);
    lean_ctor_set(h,0,t);
    lean_ctor_set(h,1,found==UINT64_MAX?lean_box(0):lean_uint64_to_nat(found+1));
    return h;
}

/* Bounded multi-product lookup/insertion with the exact scalar result. Input
   ids refer to the initial table. At most PRODUCT_TERMS results and
   PRODUCT_QUANTUM charged coordinate, probe and insertion units are admitted,
   without exponent widening or rehashing.
   Read-only planning preserves the complete table on every refusal. Success
   takes table/arena ownership once and appends in term order. Shared buffers
   copy at most the current table payload, as with scalar owned insertion.
   The support is borrowed and remains immutable, including arena aliases. */
#ifndef HEX_GROEBNER_PRODUCTS_FOUND
#define HEX_GROEBNER_PRODUCTS_FOUND(n) ((void)(n))
#endif
#ifndef HEX_GROEBNER_PRODUCTS_DEFERRED
#define HEX_GROEBNER_PRODUCTS_DEFERRED(work) ((void)(work))
#endif
#ifndef HEX_GROEBNER_PRODUCTS_BORROWED
#define HEX_GROEBNER_PRODUCTS_BORROWED(support) ((void)(support))
#endif
#ifndef HEX_GROEBNER_PRODUCTS_INSERTED
#define HEX_GROEBNER_PRODUCTS_INSERTED(n) ((void)(n))
#endif

/* `MonomialTable.productTerms` and `MonomialTable.productQuantum`: the most
   identifiers and charged units of one batch. A multiplied polynomial support
   is normally one batch. */
#define PRODUCT_TERMS 65536
#define PRODUCT_QUANTUM 4194304
/* Coordinate-array preparation runs over blocks of this many terms. */
#define PRODUCT_BLOCK 64

/* Read-only planning keeps deferral atomic. New rows and their index slots are
   virtual until the complete reference computation succeeds. One allocation,
   sized by the batch, holds every per-term array. A planned insertion only
   fills a slot that is empty in the index; such slots are found through an
   open-addressed overlay keyed by slot position, at least twice the batch
   size, consulted only when a probe reaches an empty slot after an insertion.
   Narrow batches keep one coordinate-array slot, used for insertions and the
   published workspace. */
typedef struct {
    void *base;
    uint64_t *mixed,*degree,*mask,*hash,*keys;
    size_t *slots,overlay_mask;
    uint32_t *overlay;
    uint8_t *output,*metadata,*exponents,*rows,*prepared;
} product_scratch;

/* Batches whose scratch fits in this many bytes use the caller's stack buffer
   instead of an allocation. */
#define PRODUCT_LOCAL 16384
__attribute__((noinline))
static int product_scratch_open(product_scratch *s,size_t terms,size_t stride,size_t size,int narrow,
        uint8_t *local) {
    size_t overlay=1;
    while(overlay<2*terms) overlay*=2;
    size_t words=5*terms*sizeof(uint64_t)+terms*sizeof(size_t);
    size_t halves=overlay*sizeof(uint32_t);
    size_t bytes=terms*4+terms*24+terms*stride+(narrow?terms*stride+size:terms*size);
    uint8_t *base=words+halves+bytes<=PRODUCT_LOCAL?local:malloc(words+halves+bytes);
    if(!base) return 0;
    s->base=base;
    s->mixed=(uint64_t *)base;s->degree=s->mixed+terms;s->mask=s->degree+terms;s->hash=s->mask+terms;
    s->keys=s->hash+terms;s->slots=(size_t *)(s->keys+terms);
    s->overlay=(uint32_t *)(s->slots+terms);
    s->overlay_mask=overlay-1;
    memset(s->overlay,0,overlay*sizeof(uint32_t));
    s->output=(uint8_t *)(s->overlay+overlay);s->metadata=s->output+terms*4;
    s->exponents=s->metadata+terms*24;
    s->rows=narrow?s->exponents+terms*stride:NULL;
    s->prepared=narrow?s->rows+terms*stride:s->exponents+terms*stride;
    return 1;
}

/* Read hints for a batch's independent arena accesses. Each term touches
   scattered metadata, exponent rows and index slots that are
   rarely in the first-level cache; issuing those loads ahead of their use
   overlaps the misses. A hint has no architectural effect, so results, work
   charges and failures are unchanged. */
#if defined(__GNUC__) || defined(__clang__)
#define HIT_PREFETCH(address) __builtin_prefetch((const void *)(address),0,3)
#else
#define HIT_PREFETCH(address) ((void)(address))
#endif

/* Product degrees add, masks unite, and full-width additive hashes add.
   Reduced-width hash tests retain their full prepared workspace hash. All input
   identifiers belong to the initial arena. Only private planning bytes change.
   The full preparation reservation is charged before the coordinate traversal. */
/* The private preparation buffer is disjoint from every borrowed arena.
   Native little-endian stores preserve the packed UInt32 interchange bytes. */
static inline void products_write32(uint8_t *p,uint64_t value) {
    hit_write32(p,value);
}
static int products_prepare(unsigned width,uint64_t arity,uint64_t count,uint64_t right,
        const uint8_t *source,const uint8_t *metadata,uint64_t bits,
        const uint8_t *support,size_t start,size_t terms,
        uint8_t *restrict prepared,size_t stride) {
    const uint8_t *left[PRODUCT_BLOCK];
    uint64_t degree[PRODUCT_BLOCK],mask[PRODUCT_BLOCK],hash[PRODUCT_BLOCK],largest[PRODUCT_BLOCK];
    for(size_t t=0;t<terms;++t) {
        uint64_t id=hit_read32(support+(start+t)*4);
        if(id>=count) return 0;
        left[t]=source+(size_t)id*(size_t)arity*width;
        const uint8_t *ma=metadata+(size_t)id*24,*mb=metadata+(size_t)right*24;
        degree[t]=hit_read64(ma)+hit_read64(mb);
        mask[t]=hit_read64(ma+8)|hit_read64(mb+8);largest[t]=0;
        hash[t]=bits==64?hit_read64(ma+16)+hit_read64(mb+16):0;
    }
    const uint8_t *right_row=source+(size_t)right*(size_t)arity*width;
    unsigned overflow=0;
    for(size_t i=0;i<(size_t)arity;++i) {
        size_t offset=i*width;
        uint64_t y=read_le(right_row+offset,width);
        uint64_t weight=bits<64?monomial_weight(i):0;
        for(size_t t=0;t<terms;++t) {
            uint64_t x=read_le(left[t]+offset,width),z=x+y;
            overflow|=z>UINT32_MAX;
            products_write32(prepared+t*stride+4*i,z);
            if(bits<64) hash[t]+=z*weight;
            if(z>largest[t]) largest[t]=z;
        }
    }
    if(overflow) return 0;
    for(size_t t=0;t<terms;++t) {
        uint8_t *meta=prepared+t*stride+(size_t)arity*4;
        hit_write64(meta,degree[t]);hit_write64(meta+8,mask[t]);
        hit_write64(meta+16,hash[t]);hit_write32(meta+24,largest[t]);
    }
    return 1;
}

/* Narrow arenas (u8/u16 exponents, full 64-bit hashes) form each product row
   directly in the arena's packed width, so an exact comparison is one row
   comparison.
   A coordinate exceeding the width cannot equal a stored monomial and would
   need widening on insertion, so the whole batch then defers, as the
   coordinate-array route does at that insertion. Degrees, masks and hashes
   combine the cached rows as in `products_prepare`. Returns 0 for an invalid
   identifier, 2 for a width overflow and 1 on success. */
/* Rows of at most sixteen one-byte coordinates with AVX-512BW/VL: masked
   loads and stores touch exactly the row's bytes, and a lane overflows
   exactly when its wrapping sum is below its left operand. The helpers are
   inlined only into products_hits_avx512, the copy of products_hits compiled
   for AVX-512 and called when the CPU supports it; the rest of this file
   keeps its baseline target. */
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
#include <immintrin.h>
__attribute__((target("avx512f,avx512bw,avx512vl")))
static inline unsigned products_add16(const uint8_t *l,const uint8_t *r,uint8_t *o,unsigned arity) {
    __mmask16 k=(__mmask16)((1u<<arity)-1);
    __m128i x=_mm_maskz_loadu_epi8(k,l),z=_mm_add_epi8(x,_mm_maskz_loadu_epi8(k,r));
    _mm_mask_storeu_epi8(o,k,z);
    return _mm_mask_cmplt_epu8_mask(k,z,x)?0x10000u:0u;
}
__attribute__((target("avx512f,avx512bw,avx512vl")))
static inline int products_equal16(const uint8_t *a,const uint8_t *b,unsigned n) {
    __mmask16 k=(__mmask16)((1u<<n)-1);
    return !_mm_mask_cmpneq_epi8_mask(k,_mm_maskz_loadu_epi8(k,a),_mm_maskz_loadu_epi8(k,b));
}
static int products_simd(void) {
    return __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
        __builtin_cpu_supports("avx512vl");
}
#else
static unsigned products_add16(const uint8_t *l,const uint8_t *r,uint8_t *o,unsigned arity) {
    (void)l;(void)r;(void)o;(void)arity;return 0;
}
static int products_equal16(const uint8_t *a,const uint8_t *b,unsigned n) {(void)a;(void)b;(void)n;return 0;}
static int products_simd(void) {return 0;}
#endif
__attribute__((always_inline))
static inline int products_prepare_narrow(unsigned width,uint64_t arity,uint64_t count,uint64_t right,
        const uint8_t *source,const uint8_t *metadata,const uint8_t *support,size_t start,
        size_t terms,uint8_t *restrict rows,uint64_t *restrict degree,uint64_t *restrict mask,
        uint64_t *restrict hash,const int simd) {
    size_t stride=(size_t)arity*width;
    const uint8_t *mb=metadata+(size_t)right*24,*r=source+(size_t)right*stride;
    uint64_t db=hit_read64(mb),kb=hit_read64(mb+8),hb=hit_read64(mb+16);
    unsigned over=0;
    for(size_t t=0;t<terms;++t) {
        uint64_t id=hit_read32(support+(start+t)*4);
        if(id>=count) return 0;
        const uint8_t *ma=metadata+(size_t)id*24,*l=source+(size_t)id*stride;
        degree[t]=hit_read64(ma)+db;mask[t]=hit_read64(ma+8)|kb;hash[t]=hit_read64(ma+16)+hb;
        uint8_t *o=rows+t*stride;
        if(simd && width==1 && arity<=16) {over|=products_add16(l,r,o,(unsigned)arity);continue;}
        if(stride>=8 && (width==1 || hit_little_endian)) {
            /* Eight byte lanes (or four UInt16 lanes) per word: the sum of the
               low bits, the top bit restored by XOR, and a lane overflows
               exactly when it carries out of its top bit. A row of at least
               eight bytes ends with the word at stride-8, which may overlap
               the previous one; overlapping lanes recompute the same sums
               from the unchanged inputs. */
            const uint64_t high=width==1?UINT64_C(0x8080808080808080):UINT64_C(0x8000800080008000);
            for(size_t i=0;;i+=8) {
                if(i+8>stride) i=stride-8;
                uint64_t x,y;memcpy(&x,l+i,8);memcpy(&y,r+i,8);
                uint64_t z=((x&~high)+(y&~high))^((x^y)&high);
                over|=(unsigned)(((x&y)|((x|y)&~z))&high?0x10000:0);
                memcpy(o+i,&z,8);
                if(i+8==stride) break;
            }
        } else if(width==1) {
            for(size_t i=0;i<(size_t)arity;++i) {
                unsigned z=(unsigned)l[i]+r[i];over|=z;o[i]=(uint8_t)z;
            }
        } else {
            for(size_t i=0;i<(size_t)arity;++i) {
                unsigned z=(unsigned)read_le(l+2*i,2)+(unsigned)read_le(r+2*i,2);
                over|=z;write_le(o+2*i,2,z);
            }
        }
    }
    return over>>(8*width)?2:1;
}

#define PRODUCTS_PREPARE_PARAMS unsigned width,uint64_t arity,uint64_t count,uint64_t right, \
        const uint8_t *source,const uint8_t *metadata,const uint8_t *support,size_t start, \
        size_t terms,uint8_t *restrict rows,uint64_t *restrict degree,uint64_t *restrict mask, \
        uint64_t *restrict hash
#define PRODUCTS_PREPARE_ARGS width,arity,count,right,source,metadata,support,start,terms,rows, \
        degree,mask,hash
/* Out-of-line copies, as for the walk below. */
__attribute__((noinline))
static int products_prepare_base(PRODUCTS_PREPARE_PARAMS) {
    return products_prepare_narrow(PRODUCTS_PREPARE_ARGS,0);
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
/* `products_prepare_narrow` for rows of at most sixteen one-byte
   coordinates, alone in its loop. */
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static int products_prepare16(PRODUCTS_PREPARE_PARAMS) {
    (void)width;
    const uint8_t *mb=metadata+(size_t)right*24,*ids=support+start*4;
    uint64_t db=hit_read64(mb),kb=hit_read64(mb+8),hb=hit_read64(mb+16);
    __mmask16 k=(__mmask16)((1u<<arity)-1);
    __m128i r=_mm_maskz_loadu_epi8(k,source+(size_t)right*arity);
    __mmask16 over=0;
    for(size_t t=0;t<terms;++t) {
        uint64_t id=hit_read32(ids+t*4);
        if(id>=count) return 0;
        const uint8_t *ma=metadata+(size_t)id*24;
        degree[t]=hit_read64(ma)+db;mask[t]=hit_read64(ma+8)|kb;hash[t]=hit_read64(ma+16)+hb;
        __m128i x=_mm_maskz_loadu_epi8(k,source+(size_t)id*arity),z=_mm_add_epi8(x,r);
        _mm_mask_storeu_epi8(rows+t*arity,k,z);
        over|=_mm_mask_cmplt_epu8_mask(k,z,x);
    }
    return over?2:1;
}
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static int products_prepare_avx512(PRODUCTS_PREPARE_PARAMS) {
    if(width==1 && arity<=16) return products_prepare16(PRODUCTS_PREPARE_ARGS);
    return products_prepare_narrow(PRODUCTS_PREPARE_ARGS,1);
}
#else
#define products_prepare_avx512 products_prepare_base
#endif
#undef PRODUCTS_PREPARE_PARAMS
#undef PRODUCTS_PREPARE_ARGS

/* Exact comparison of two packed exponent rows, as `memcmp(left,right,n)==0`.
   Rows are a few words long, so an inline word loop avoids a library call. */
__attribute__((always_inline))
static inline int products_rows_equal(const uint8_t *left,const uint8_t *right,size_t n,int simd) {
    if(simd && n<=16) return products_equal16(left,right,(unsigned)n);
    uint64_t differ=0;
    if(n>=8) {
        /* Words at 0, 8, ... and a final word ending at n, which may overlap. */
        for(size_t i=0;;i+=8) {
            if(i+8>n) i=n-8;
            uint64_t x,y;memcpy(&x,left+i,8);memcpy(&y,right+i,8);differ|=x^y;
            if(i+8==n) return differ==0;
        }
    }
    for(;n;--n) differ|=(uint64_t)(*left++^*right++);
    return differ==0;
}

/* The coordinate-array layout that `products_prepare` writes for one term. */
static void products_expand_narrow(unsigned width,uint64_t arity,const uint8_t *row,
        uint64_t degree,uint64_t mask,uint64_t hash,uint8_t *prepared) {
    uint64_t largest=0;
    for(size_t i=0;i<(size_t)arity;++i) {
        uint64_t z=read_le(row+i*width,width);
        products_write32(prepared+4*i,z);
        if(z>largest) largest=z;
    }
    uint8_t *meta=prepared+(size_t)arity*4;
    hit_write64(meta,degree);hit_write64(meta+8,mask);
    hit_write64(meta+16,hash);hit_write32(meta+24,largest);
}

/* The lookup walk of a narrow batch: `products_hits_with`'s walk with the
   arena row compared in packed width. Charges only grow, so the walk can
   sum the charges of every term and refuse once, when the total passes
   `limit`: a refusal at an earlier charge reaches the same deferral, and an
   accepted batch charges the same total. */
typedef struct {
    const uint8_t *arena,*slot_data;
    size_t capacity,stride,size,slot_bytes;
    uint64_t count,arity,limit,max_count,max_bytes;
    unsigned width;
} products_walk;

/* The complete walk of one term, from its home slot: the identifier, or
   UINT64_MAX to refuse. Adds the term's probe, comparison and insertion
   charges to `*work`. */
__attribute__((always_inline))
static inline uint64_t products_term(const products_walk *w,product_scratch *restrict s,size_t term,
        uint64_t *work,size_t *inserted_io,const int simd) {
    const uint8_t *arena=w->arena,*slot_data=w->slot_data;
    const size_t cmask=w->capacity-1,stride=w->stride,omask=s->overlay_mask;
    const uint64_t count=w->count,arity=w->arity;
    size_t inserted=*inserted_io,probe=0;
    const uint8_t *row=s->rows+term*stride;
    uint64_t mixed=s->mixed[term],key=mixed>>32;
    size_t pos=(size_t)(mixed&cmask);
    uint64_t link,visited=0,matched=0,found=UINT64_MAX,current=count+inserted;
    for(;;) {
        uint64_t word=hit_read64(slot_data+pos*8);
        link=(uint32_t)word;
        if(!link && inserted) {
            /* An empty slot may hold a planned insertion. */
            probe=pos&omask;
            while(s->overlay[probe] && s->slots[s->overlay[probe]-1]!=pos) probe=(probe+1)&omask;
            if(s->overlay[probe]) {
                uint64_t planned=s->overlay[probe]-1;
                link=count+planned+1;word=(s->keys[planned]<<32)|link;
            }
        }
        /* As `combinePacked`, at most current+1 slot reads: a hit may be
           the last of them, but a miss must reach an empty slot within them. */
        if(!link || visited>current) break;
        ++visited;
        uint64_t id=link-1;
        if(id>=current) return UINT64_MAX;
        pos=(pos+1)&cmask;
        if((word>>32)==key) {
            ++matched;
            if(products_rows_equal(id<count?arena+(size_t)id*stride:
                    s->exponents+(size_t)(id-count)*stride,row,stride,simd)) {found=id;break;}
        }
    }
    *work+=visited+matched*arity;
    if(found!=UINT64_MAX) return found;
    if(link || visited>current || current>=UINT32_MAX || current>=w->max_count ||
       (current+1)*8>w->capacity) return UINT64_MAX;
    uint8_t *prepared=s->prepared;
    products_expand_narrow(w->width,arity,row,s->degree[term],s->mask[term],s->hash[term],prepared);
    uint64_t largest=hit_read32(prepared+arity*4+24);
    if((w->width==1 && largest>255) || (w->width==2 && largest>65535)) return UINT64_MAX;
    uint64_t needed=(current+1)*(arity*w->width+24)+w->size+w->slot_bytes;
    if(needed>w->max_bytes || needed>=SIZE_MAX) return UINT64_MAX;
    *work+=arity+2;
    memcpy(s->exponents+inserted*stride,row,stride);
    uint8_t *m=s->metadata+inserted*24;
    memcpy(m,prepared+arity*4,16);hit_write64(m+16,s->hash[term]);
    /* The probe stopped at `pos`, empty in the index and in the plan. */
    if(!inserted) probe=pos&omask;
    while(s->overlay[probe]) probe=(probe+1)&omask;
    s->slots[inserted]=pos;s->keys[inserted]=key;
    s->overlay[probe]=(uint32_t)(inserted+1);
    *inserted_io=inserted+1;
    return current;
}

/* The complete walk stays out of line, keeping the first-slot loop's
   registers free. */
__attribute__((noinline))
static uint64_t products_term_base(const products_walk *w,product_scratch *restrict s,size_t term,
        uint64_t *work,size_t *inserted_io) {
    return products_term(w,s,term,work,inserted_io,0);
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static uint64_t products_term_avx512(const products_walk *w,product_scratch *restrict s,size_t term,
        uint64_t *work,size_t *inserted_io) {
    return products_term(w,s,term,work,inserted_io,1);
}
#else
#define products_term_avx512 products_term_base
#endif

/* Most terms are already interned at their home slot, so the walk first
   checks that slot alone: an arena row with the term's key and equal
   coordinates is the walk's result after one probe and one comparison.
   Every other term takes the complete walk. Returns 0 to refuse; `*work_io`
   and `*inserted_io` then hold the charges and insertions so far. */
__attribute__((always_inline))
static inline int products_walk_narrow(const products_walk *w,product_scratch *restrict s,size_t terms,
        uint64_t *work_io,size_t *inserted_io,const int simd) {
    const uint8_t *arena=w->arena,*slot_data=w->slot_data,*rows=s->rows;
    const uint64_t *mixed=s->mixed;
    uint8_t *output=s->output;
    const size_t cmask=w->capacity-1,stride=w->stride;
    const uint64_t count=w->count;
    uint64_t work=*work_io,direct=0;
    size_t inserted=0;
    enum {slot_distance=16,entry_distance=6};
    for(size_t term=0;term<terms && term<slot_distance;++term)
        HIT_PREFETCH(slot_data+(size_t)(mixed[term]&cmask)*8);
    for(size_t term=0;term<terms && term<entry_distance;++term) {
        uint64_t link=hit_read32(slot_data+(size_t)(mixed[term]&cmask)*8);
        if(link && link<=count) HIT_PREFETCH(arena+(size_t)(link-1)*stride);
    }
    for(size_t term=0;term<terms;++term) {
        if(term+slot_distance<terms) HIT_PREFETCH(slot_data+(size_t)(mixed[term+slot_distance]&cmask)*8);
        if(term+entry_distance<terms) {
            uint64_t ahead=hit_read32(slot_data+(size_t)(mixed[term+entry_distance]&cmask)*8);
            if(ahead && ahead<=count) HIT_PREFETCH(arena+(size_t)(ahead-1)*stride);
        }
        uint64_t x=mixed[term],word=hit_read64(slot_data+(size_t)(x&cmask)*8),id=(uint32_t)word-1;
        if(id<count && (word>>32)==(x>>32) &&
           products_rows_equal(arena+(size_t)id*stride,rows+term*stride,stride,simd)) {
            ++direct;hit_write32(output+term*4,id);continue;
        }
        id=simd?products_term_avx512(w,s,term,&work,&inserted):products_term_base(w,s,term,&work,&inserted);
        if(id==UINT64_MAX) {*work_io=work+direct*(1+w->arity);*inserted_io=inserted;return 0;}
        hit_write32(output+term*4,id);
    }
    work+=direct*(1+w->arity);
    *work_io=work;*inserted_io=inserted;
    return work<=w->limit;
}

/* Separate copies keep the walk's registers apart from the frame around it. */
__attribute__((noinline))
static int products_walk_base(const products_walk *w,product_scratch *restrict s,size_t terms,
        uint64_t *work_io,size_t *inserted_io) {
    return products_walk_narrow(w,s,terms,work_io,inserted_io,0);
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static int products_walk_avx512(const products_walk *w,product_scratch *restrict s,size_t terms,
        uint64_t *work_io,size_t *inserted_io) {
    return products_walk_narrow(w,s,terms,work_io,inserted_io,1);
}
#else
#define products_walk_avx512 products_walk_base
#endif

/* Consumes table on success only; NULL leaves its ownership with the caller.
   `vector` selects the masked AVX-512 rows; it is a constant in each of the
   two copies below. */
__attribute__((always_inline))
static inline lean_object *products_hits_with(lean_obj_arg table,b_lean_obj_arg support,
        b_lean_obj_arg monomial,b_lean_obj_arg start_arg,b_lean_obj_arg count_arg,
        b_lean_obj_arg max_count,b_lean_obj_arg max_bytes,b_lean_obj_arg max_work,
        uint8_t native,uint64_t *visited_work,const int vector,uint8_t *direct) {
    *visited_work=0;
    if(!native || !hit_layout(table) || !lean_is_scalar(monomial) ||
       !lean_is_scalar(start_arg) || !lean_is_scalar(count_arg) ||
       !lean_is_scalar(max_bytes) || !lean_is_scalar(max_work)) return NULL;
    unsigned positions[4]={0,3,6,7};
    for(unsigned i=0;i<4;++i)
        if(!lean_is_scalar(lean_ctor_get(table,positions[i]))) return NULL;
    uint64_t arity=lean_unbox(lean_ctor_get(table,0));
    uint64_t count=lean_unbox(lean_ctor_get(table,3));
    uint64_t bits=lean_unbox(lean_ctor_get(table,6));
    uint64_t work=lean_unbox(lean_ctor_get(table,7)),initial=work;
    uint64_t allowed=lean_unbox(max_work),right=lean_unbox(monomial);
    if(!arity || arity>2047 || !count || count>UINT32_MAX || bits>64 ||
       right>=count || work>allowed) return NULL;
    size_t start=lean_unbox(start_arg),terms=lean_unbox(count_arg);
    size_t available=lean_sarray_size(support)/4;
    if(start>=available || !terms) return NULL;
    if(terms>available-start) terms=available-start;
    if(terms>PRODUCT_TERMS || terms>PRODUCT_QUANTUM/(3*arity+1)) return NULL;
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    lean_object *exponents=lean_ctor_get(table,1),*metadata=lean_ctor_get(table,2);
    lean_object *workspace=lean_ctor_get(table,4),*slots=lean_ctor_get(table,5);
    size_t slot_bytes=lean_sarray_size(slots),capacity=slot_bytes/8;
    if(lean_sarray_size(exponents)!=count*arity*width ||
       lean_sarray_size(metadata)!=count*24 ||
       slot_bytes%8 || capacity<count*4 || (capacity&(capacity-1))) return NULL;
    size_t size=(size_t)arity*4+28;
    uint64_t reserved=lean_sarray_size(workspace);
    if(reserved<size) reserved=size;
    uint64_t bytes=count*(arity*width+24);
    if(slot_bytes>UINT64_MAX-bytes) return NULL;
    bytes+=slot_bytes;
    if(reserved>UINT64_MAX-bytes) return NULL;
    bytes+=reserved;
    if(bytes>lean_unbox(max_bytes) || bytes>=SIZE_MAX) return NULL;
    /* Every charge below stays within both the caller's allowance and the
       batch quantum, so one bound replaces the two. */
    uint64_t limit=allowed-work<PRODUCT_QUANTUM?allowed:work+PRODUCT_QUANTUM;
    uint64_t preparation=2*arity*terms;
    if(preparation>limit-work) return NULL;
    work+=preparation;
    size_t stride=(size_t)arity*width;
    int narrow=width<=2 && bits==64;
    int simd=narrow && vector;
    product_scratch s;
    _Alignas(64) uint8_t local[PRODUCT_LOCAL];
    if(!product_scratch_open(&s,terms,stride,size,narrow,local)) {*visited_work=work-initial;return NULL;}
#define PRODUCT_SCRATCH_CLOSE() do {if(s.base!=local) free(s.base);} while(0)
#define PRODUCTS_REFUSE() do {*visited_work=work-initial;PRODUCT_SCRATCH_CLOSE();return NULL;} while(0)
    {
        /* Each term's metadata and exponent row. Identifiers are validated by
           the preparation below; an out-of-range hint is never dereferenced.
           The AVX-512 preparation's independent loads overlap without hints. */
        const uint8_t *meta=lean_sarray_cptr(metadata),*source=lean_sarray_cptr(exponents);
        const uint8_t *ids=lean_sarray_cptr(support)+start*4;
        for(size_t t=0;!simd && t<terms;++t) {
            uint64_t id=hit_read32(ids+t*4);
            if(id<count) {HIT_PREFETCH(meta+(size_t)id*24);HIT_PREFETCH(source+(size_t)id*stride);}
        }
    }
    if(narrow) {
        if((simd?products_prepare_avx512:products_prepare_base)(width,arity,count,right,
            lean_sarray_cptr(exponents),lean_sarray_cptr(metadata),lean_sarray_cptr(support),start,
            terms,s.rows,s.degree,s.mask,s.hash)!=1) PRODUCTS_REFUSE();
    } else {
        for(size_t block=0;block<terms;block+=PRODUCT_BLOCK) {
            size_t n=terms-block<PRODUCT_BLOCK?terms-block:PRODUCT_BLOCK;
            if(!products_prepare(width,arity,count,right,lean_sarray_cptr(exponents),
                lean_sarray_cptr(metadata),bits,lean_sarray_cptr(support),start+block,n,
                s.prepared+block*size,size)) PRODUCTS_REFUSE();
        }
    }
    /* Borrowed payloads are fixed until publication, so their data pointers
       are read once rather than in every probe. */
    const uint8_t *arena=lean_sarray_cptr(exponents),*slot_data=lean_sarray_cptr(slots);
    /* Mixed hashes of every term. The walk below prefetches a later term's
       home slot, and the exponent row of its occupant for a nearer term, so
       their misses overlap the current term's work. Hints never change what
       is read. */
    for(size_t term=0;term<terms;++term) {
        uint64_t hash=narrow?s.hash[term]:hit_read32(s.prepared+term*size+arity*4+16) |
            (hit_read32(s.prepared+term*size+arity*4+20)<<32);
        if(bits<64) hash&=(UINT64_C(1)<<bits)-1;
        s.mixed[term]=hit_mix(hash);
    }
    size_t inserted=0;
    if(narrow) {
        products_walk walk={arena,slot_data,capacity,stride,size,slot_bytes,count,arity,limit,
            lean_is_scalar(max_count)?lean_unbox(max_count):0,lean_unbox(max_bytes),width};
        if(!(simd?products_walk_avx512(&walk,&s,terms,&work,&inserted):
             products_walk_base(&walk,&s,terms,&work,&inserted))) PRODUCTS_REFUSE();
    } else {
        enum {slot_distance=16,entry_distance=6};
        for(size_t term=0;term<terms && term<slot_distance;++term)
            HIT_PREFETCH(slot_data+(size_t)(s.mixed[term]&(capacity-1))*8);
        for(size_t term=0;term<terms && term<entry_distance;++term) {
            uint64_t link=hit_read32(slot_data+(size_t)(s.mixed[term]&(capacity-1))*8);
            if(link && link<=count) HIT_PREFETCH(arena+(size_t)(link-1)*stride);
        }
        for(size_t term=0;term<terms;++term) {
            if(term+slot_distance<terms) HIT_PREFETCH(slot_data+(size_t)(s.mixed[term+slot_distance]&(capacity-1))*8);
            if(term+entry_distance<terms) {
                uint64_t ahead=hit_read32(slot_data+(size_t)(s.mixed[term+entry_distance]&(capacity-1))*8);
                if(ahead && ahead<=count) HIT_PREFETCH(arena+(size_t)(ahead-1)*stride);
            }
            uint8_t *prepared=s.prepared+term*size;
            uint64_t mixed=s.mixed[term],key=mixed>>32;
            size_t pos=(size_t)(mixed&(capacity-1)),probe=0;
            uint64_t link,visited=0,found=UINT64_MAX,current=count+inserted;
            for(;;) {
                uint64_t word=hit_read64(slot_data+pos*8);
                link=(uint32_t)word;
                if(!link && inserted) {
                    /* An empty slot may hold a planned insertion. */
                    probe=pos&s.overlay_mask;
                    while(s.overlay[probe] && s.slots[s.overlay[probe]-1]!=pos) probe=(probe+1)&s.overlay_mask;
                    if(s.overlay[probe]) {
                        uint64_t planned=s.overlay[probe]-1;
                        link=count+planned+1;word=(s.keys[planned]<<32)|link;
                    }
                }
                /* As `combinePacked`, at most current+1 slot reads: a hit may be
                   the last of them, but a miss must reach an empty slot within them. */
                if(!link || visited>current) break;
                if(work==limit) PRODUCTS_REFUSE();
                ++work;++visited;
                uint64_t id=link-1;
                if(id>=current) PRODUCTS_REFUSE();
                pos=(pos+1)&(capacity-1);
                if((word>>32)==key) {
                    if(arity>limit-work) PRODUCTS_REFUSE();
                    work+=arity;
                    int equal=id<count?equal_monomial(width,arity,id,arena,
                            lean_sarray_size(exponents),prepared,size):
                        equal_monomial(width,arity,id-count,s.exponents,
                            inserted*stride,prepared,size);
                    if(equal) {found=id;break;}
                }
            }
            if(found==UINT64_MAX) {
                if(link || visited>current || current>=UINT32_MAX || !lean_is_scalar(max_count) ||
                   current>=lean_unbox(max_count) || (current+1)*8>capacity) PRODUCTS_REFUSE();
                uint64_t largest=hit_read32(prepared+arity*4+24);
                if((width==1 && largest>255) || (width==2 && largest>65535)) PRODUCTS_REFUSE();
                uint64_t needed=(current+1)*(arity*width+24)+size+slot_bytes;
                if(needed>lean_unbox(max_bytes) || needed>=SIZE_MAX || arity+2>limit-work) PRODUCTS_REFUSE();
                work+=arity+2;
                uint8_t *e=s.exponents+inserted*stride;
                for(size_t i=0;i<arity;++i) write_le(e+i*width,width,hit_read32(prepared+i*4));
                uint8_t *m=s.metadata+inserted*24;
                uint64_t hash=hit_read32(prepared+arity*4+16)|(hit_read32(prepared+arity*4+20)<<32);
                if(bits<64) hash&=(UINT64_C(1)<<bits)-1;
                memcpy(m,prepared+arity*4,16);hit_write64(m+16,hash);
                /* The probe stopped at `pos`, empty in the index and in the plan. */
                if(!inserted) probe=pos&s.overlay_mask;
                while(s.overlay[probe]) probe=(probe+1)&s.overlay_mask;
                s.slots[inserted]=pos;s.keys[inserted]=key;
                s.overlay[probe]=(uint32_t)(inserted+1);
                found=current;++inserted;
            }
            hit_write32(s.output+term*4,found);
        }
    }
    /* The published workspace is the final term's coordinate-array layout. */
    uint8_t *last=narrow?s.prepared:s.prepared+(terms-1)*size;
    if(narrow) products_expand_narrow(width,arity,s.rows+(terms-1)*stride,s.degree[terms-1],
        s.mask[terms-1],s.hash[terms-1],last);
#undef PRODUCTS_REFUSE
    *visited_work=work-initial;
    /* No input has changed. Acquire field ownership once, then publish the
       complete append. A borrowed support alias forces the same copy-on-write
       protection as an independently held snapshot. */
    lean_object *alias=NULL;
    if(support==exponents || support==metadata || support==workspace || support==slots) {
        alias=(lean_object *)support;lean_inc(alias);
    }
    lean_object *updated=hit_own(table);
    lean_object *w=lean_ctor_get(updated,4);
    if(lean_sarray_size(w)!=size) {lean_dec(w);w=lean_alloc_sarray(1,size,size);}
    else w=hit_exclusive_alias(w,support==workspace);
    lean_ctor_set(updated,4,w);
    memcpy(lean_sarray_cptr(w),last,size);
    if(inserted) {
        size_t old_bytes=(size_t)count*stride;
        lean_object *e=hit_extend_alias(lean_ctor_get(updated,1),(size_t)(count+inserted)*stride,
            support==exponents);
        lean_ctor_set(updated,1,e);
        memcpy(lean_sarray_cptr(e)+old_bytes,s.exponents,inserted*stride);
        lean_object *md=hit_extend_alias(lean_ctor_get(updated,2),(size_t)(count+inserted)*24,
            support==metadata);
        lean_ctor_set(updated,2,md);
        memcpy(lean_sarray_cptr(md)+(size_t)count*24,s.metadata,inserted*24);
        lean_object *sl=hit_exclusive_alias(lean_ctor_get(updated,5),support==slots);
        lean_ctor_set(updated,5,sl);
        uint8_t *published=lean_sarray_cptr(sl);
        for(size_t i=0;i<inserted;++i) {
            hit_write32(published+s.slots[i]*8,count+i+1);hit_write32(published+s.slots[i]*8+4,s.keys[i]);
        }
        lean_dec(lean_ctor_get(updated,3));lean_ctor_set(updated,3,lean_uint64_to_nat(count+inserted));
    }
    lean_dec(lean_ctor_get(updated,7));lean_ctor_set(updated,7,lean_uint64_to_nat(work));
    HEX_GROEBNER_PRODUCTS_BORROWED(support);
    if(alias) lean_dec(alias);
    if(direct) {
        memcpy(direct,s.output,terms*4);
        PRODUCT_SCRATCH_CLOSE();
        HEX_GROEBNER_PRODUCTS_INSERTED(inserted);
        HEX_GROEBNER_PRODUCTS_FOUND(terms);
        return updated;
    }
    lean_object *ids=lean_alloc_sarray(1,terms*4,terms*4);memcpy(lean_sarray_cptr(ids),s.output,terms*4);
    PRODUCT_SCRATCH_CLOSE();
#undef PRODUCT_SCRATCH_CLOSE
    /* ProductHit (table, output). */
    lean_object *result=lean_alloc_ctor(0,2,0);lean_ctor_set(result,0,updated);lean_ctor_set(result,1,ids);
    HEX_GROEBNER_PRODUCTS_INSERTED(inserted);
    HEX_GROEBNER_PRODUCTS_FOUND(terms);
    return result;
}
#define PRODUCTS_HITS_PARAMS lean_obj_arg table,b_lean_obj_arg support,b_lean_obj_arg monomial, \
    b_lean_obj_arg start_arg,b_lean_obj_arg count_arg,b_lean_obj_arg max_count,b_lean_obj_arg max_bytes, \
    b_lean_obj_arg max_work,uint8_t native,uint64_t *visited_work
#define PRODUCTS_HITS_ARGS table,support,monomial,start_arg,count_arg,max_count,max_bytes,max_work, \
    native,visited_work
__attribute__((noinline))
static lean_object *products_hits_base(PRODUCTS_HITS_PARAMS) {
    return products_hits_with(PRODUCTS_HITS_ARGS,0,NULL);
}
__attribute__((noinline))
static lean_object *products_into_base(PRODUCTS_HITS_PARAMS,uint8_t *direct) {
    return products_hits_with(PRODUCTS_HITS_ARGS,0,direct);
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(HEX_GROEBNER_NO_AVX512)
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static lean_object *products_hits_avx512(PRODUCTS_HITS_PARAMS) {
    return products_hits_with(PRODUCTS_HITS_ARGS,1,NULL);
}
__attribute__((target("avx512f,avx512bw,avx512vl"),noinline))
static lean_object *products_into_avx512(PRODUCTS_HITS_PARAMS,uint8_t *direct) {
    return products_hits_with(PRODUCTS_HITS_ARGS,1,direct);
}
#else
#define products_hits_avx512 products_hits_base
#define products_into_avx512 products_into_base
#endif
__attribute__((unused)) static lean_object *products_into(PRODUCTS_HITS_PARAMS,uint8_t *direct) {
    return products_simd()?products_into_avx512(PRODUCTS_HITS_ARGS,direct):products_into_base(PRODUCTS_HITS_ARGS,direct);
}
static lean_object *products_hits(PRODUCTS_HITS_PARAMS) {
    return products_simd()?products_hits_avx512(PRODUCTS_HITS_ARGS):products_hits_base(PRODUCTS_HITS_ARGS);
}
#undef PRODUCTS_HITS_PARAMS
#undef PRODUCTS_HITS_ARGS
HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_monomial_products_attempt(lean_obj_arg table,
        b_lean_obj_arg support,lean_obj_arg monomial,lean_obj_arg start,
        lean_obj_arg count,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work,uint8_t native) {
    uint64_t visited_work=0;
    lean_object *result=products_hits(table,support,monomial,start,count,max_count,max_bytes,max_work,native,&visited_work);
    if(result) {lean_dec(monomial);lean_dec(start);lean_dec(count);
        lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);
        /* The ProductHit cell becomes ProductResult (Except.ok output, table). */
        lean_object *updated=lean_ctor_get(result,0),*ok=lean_alloc_ctor(1,1,0);
        lean_ctor_set(ok,0,lean_ctor_get(result,1));
        lean_ctor_set(result,0,ok);lean_ctor_set(result,1,updated);
        lean_object *accepted=lean_alloc_ctor(0,1,0);lean_ctor_set(accepted,0,result);
        return accepted;
    }
    HEX_GROEBNER_PRODUCTS_DEFERRED(visited_work);
    lean_dec(monomial);lean_dec(start);lean_dec(count);
    lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);
    lean_object *deferred=lean_alloc_ctor(1,1,0);lean_ctor_set(deferred,0,table);
    return deferred;
}

/* `MonomialTable.productsHit`: ProductHit (table, output), where a deferred
   batch returns the unchanged table and an empty output. An accepted batch has
   at least one identifier. */
HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_monomial_products_hit(lean_obj_arg table,
        b_lean_obj_arg support,lean_obj_arg monomial,lean_obj_arg start,
        lean_obj_arg count,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work) {
    uint64_t visited_work=0;
    lean_object *result=products_hits(table,support,monomial,start,count,max_count,max_bytes,max_work,1,&visited_work);
    lean_dec(monomial);lean_dec(start);lean_dec(count);
    lean_dec(max_count);lean_dec(max_bytes);lean_dec(max_work);
    if(result) return result;
    HEX_GROEBNER_PRODUCTS_DEFERRED(visited_work);
    result=lean_alloc_ctor(0,2,0);
    lean_ctor_set(result,0,table);lean_ctor_set(result,1,lean_alloc_sarray(1,0,0));
    return result;
}

/* Stable decreasing sort of borrowed identifiers, `MonomialTable.sortAttempt`.
   Admission mirrors `sortAdmits`: a scalar lex/grlex/grevlex order, arity at
   most 4096, at most 2^32-1 monomials, exact arena and metadata sizes, at most
   2^22 identifiers, each below the count, with n*(arity+1) at most 2^27.
   Then `compare` is the cached
   degree (except for lex) followed by one packed comparison, and a stable sort
   by that comparator is unique. When the degree and exponents fit a 16-byte
   big-endian key, the keys are formed once so that ascending keys are
   decreasing monomials; otherwise, or when the key scratch cannot be
   allocated, each merge step compares the arena rows.
   Inputs are borrowed and never modified; the result is a fresh array. */
typedef struct {uint64_t hi,lo;uint32_t id;} sort_key;

/* Bottom-up stable merge of ascending keys; returns the buffer holding the result. */
static sort_key *sort_keys(sort_key *a,sort_key *t,size_t n) {
    for(size_t width=1;width<n;width*=2) {
        for(size_t start=0;start<n;start+=2*width) {
            size_t middle=start+width<n?start+width:n,stop=start+2*width<n?start+2*width:n;
            size_t l=start,r=middle,o=start;
            while(o<stop) {
                if(l<middle && (r>=stop || a[l].hi<a[r].hi ||
                    (a[l].hi==a[r].hi && a[l].lo<=a[r].lo))) t[o++]=a[l++];
                else t[o++]=a[r++];
            }
        }
        sort_key *s=a;a=t;t=s;
    }
    return a;
}

/* Stable least-significant-digit radix sort of ascending keys, one byte per
   pass, skipping bytes every key shares; returns the buffer holding the result.
   As a stable sort by the whole key it agrees with `sort_keys`. */
static sort_key *sort_radix(sort_key *a,sort_key *t,size_t n) {
    uint32_t count[16][256];
    memset(count,0,sizeof count);
    for(size_t i=0;i<n;++i) {
        uint64_t lo=a[i].lo,hi=a[i].hi;
        for(unsigned b=0;b<8;++b) {++count[b][(uint8_t)(lo>>(8*b))];++count[8+b][(uint8_t)(hi>>(8*b))];}
    }
    for(unsigned b=0;b<16;++b) {
        uint32_t *c=count[b];
        size_t first=b<8?(uint8_t)(a[0].lo>>(8*b)):(uint8_t)(a[0].hi>>(8*(b-8)));
        if(c[first]==n) continue;
        uint32_t sum=0;
        for(unsigned v=0;v<256;++v) {uint32_t k=c[v];c[v]=sum;sum+=k;}
        unsigned shift=8*(b&7);
        if(b<8) for(size_t i=0;i<n;++i) t[c[(uint8_t)(a[i].lo>>shift)]++]=a[i];
        else for(size_t i=0;i<n;++i) t[c[(uint8_t)(a[i].hi>>shift)]++]=a[i];
        sort_key *s=a;a=t;t=s;
    }
    return a;
}

/* `MonomialTable.compare order a b != .lt` for admitted identifiers. */
static inline int sort_keep_left(unsigned tag,unsigned width,uint64_t arity,uint32_t a,uint32_t b,
        const uint8_t *arena,size_t arena_bytes,const uint8_t *metadata) {
    if(a==b) return 1;
    if(tag!=0) {
        uint64_t da=hit_read64(metadata+(size_t)a*24),db=hit_read64(metadata+(size_t)b*24);
        if(da!=db) return da>db;
    }
    return compare_monomials(tag==2?1:0,width,arity,a,b,arena,arena_bytes)!=0;
}

HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_sort_ids(b_lean_obj_arg table,b_lean_obj_arg order,
        b_lean_obj_arg ids) {
    if(!lean_is_scalar(order) || !hit_layout(table)) return lean_box(0);
    unsigned tag=(unsigned)lean_unbox(order);
    lean_object *arity_arg=lean_ctor_get(table,0),*count_arg=lean_ctor_get(table,3);
    if(tag>2 || !lean_is_scalar(arity_arg) || !lean_is_scalar(count_arg)) return lean_box(0);
    uint64_t arity=lean_unbox(arity_arg),count=lean_unbox(count_arg);
    size_t n=lean_array_size(ids);
    if(arity>4096 || count>UINT32_MAX || n>4194304 || n*(arity+1)>134217728) return lean_box(0);
    uint8_t wtag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=wtag==0?1:wtag==1?2:4;
    lean_object *exponents=lean_ctor_get(table,1),*metadata=lean_ctor_get(table,2);
    size_t arena_bytes=lean_sarray_size(exponents);
    if(arena_bytes!=count*arity*width || lean_sarray_size(metadata)!=count*24) return lean_box(0);
    lean_object *const *source=lean_array_cptr(ids);
    for(size_t i=0;i<n;++i)
        if(!lean_is_scalar(source[i]) || lean_unbox(source[i])>=count) return lean_box(0);
    const uint8_t *arena=lean_sarray_cptr(exponents),*meta=lean_sarray_cptr(metadata);
    lean_object *out=lean_alloc_array(n,n);
    lean_object **target=lean_array_cptr(out);
    size_t key_bytes=(tag?4:0)+(size_t)arity*width;
    int keyed=n>1 && key_bytes<=16;
    for(size_t i=0;keyed && i<n;++i)
        if(tag && hit_read64(meta+(size_t)lean_unbox(source[i])*24)>UINT32_MAX) keyed=0;
    /* Keys are optional scratch: without them the packed-row merge below runs. */
    sort_key *keys=keyed?malloc(2*n*sizeof(sort_key)):NULL;
    if(n<=1) {
        for(size_t i=0;i<n;++i) target[i]=source[i];
    } else if(keys) {
        uint64_t top=width==4?UINT32_MAX:(UINT64_C(1)<<(8*width))-1;
        for(size_t i=0;i<n;++i) {
            uint32_t id=(uint32_t)lean_unbox(source[i]);
            uint8_t bytes[16]={0};size_t at=0;
            if(tag) {
                uint64_t d=UINT32_MAX-hit_read64(meta+(size_t)id*24);
                bytes[0]=(uint8_t)(d>>24);bytes[1]=(uint8_t)(d>>16);bytes[2]=(uint8_t)(d>>8);bytes[3]=(uint8_t)d;
                at=4;
            }
            const uint8_t *row=arena+(size_t)id*arity*width;
            for(uint64_t k=0;k<arity;++k) {
                uint64_t v=read_le(row+(tag==2?arity-1-k:k)*width,width);
                if(tag!=2) v=top-v;
                for(unsigned b=width;b-->0;) bytes[at++]=(uint8_t)(v>>(8*b));
            }
            uint64_t hi=0,lo=0;
            for(unsigned b=0;b<8;++b) {hi=hi<<8|bytes[b];lo=lo<<8|bytes[8+b];}
            keys[i]=(sort_key){hi,lo,id};
        }
        sort_key *sorted=n>=256?sort_radix(keys,keys+n,n):sort_keys(keys,keys+n,n);
        for(size_t i=0;i<n;++i) target[i]=lean_box(sorted[i].id);
        free(keys);
    } else {
        /* 8 bytes per identifier, as the boxed result array itself. */
        uint32_t *buffer=malloc(2*n*sizeof(uint32_t));
        if(!buffer) lean_internal_panic_out_of_memory();
        uint32_t *a=buffer,*t=buffer+n;
        for(size_t i=0;i<n;++i) a[i]=(uint32_t)lean_unbox(source[i]);
        for(size_t w=1;w<n;w*=2) {
            for(size_t start=0;start<n;start+=2*w) {
                size_t middle=start+w<n?start+w:n,stop=start+2*w<n?start+2*w:n;
                size_t l=start,r=middle,o=start;
                while(o<stop) {
                    if(l<middle && (r>=stop || sort_keep_left(tag,width,arity,a[l],a[r],arena,arena_bytes,meta)))
                        t[o++]=a[l++];
                    else t[o++]=a[r++];
                }
            }
            uint32_t *s=a;a=t;t=s;
        }
        for(size_t i=0;i<n;++i) target[i]=lean_box(a[i]);
        free(buffer);
    }
    lean_object *some=lean_alloc_ctor(1,1,0);lean_ctor_set(some,0,out);
    return some;
}

/* `MonomialTable.internPacked`: intern the `k`-th packed u32 vector of `arity`
   coordinates of the borrowed `exps`, as `internOwned` does. The fast range is
   a well-shaped table of arity 1..4096 equal to `arity`, scalar arguments, a
   complete vector in `exps`, every allowance check passing, and either a hit
   or an append that neither widens the exponents nor grows the index. Every
   other input, including each error, passes all arguments to the portable
   definition. A hit only sets the work; an append extends the arena, the
   metadata (degree, mask, hash) and the index, as `append` does. */
extern lean_object *lean_hex_groebner_intern_packed_portable(lean_obj_arg table,lean_obj_arg exps,
    lean_obj_arg arity,lean_obj_arg k,lean_obj_arg max_count,lean_obj_arg max_bytes,lean_obj_arg max_work);

HEX_GROEBNER_HIT_EXPORT lean_obj_res lean_hex_groebner_intern_packed(lean_obj_arg table,b_lean_obj_arg exps,
        lean_obj_arg arity_arg,lean_obj_arg k_arg,lean_obj_arg max_count,lean_obj_arg max_bytes,
        lean_obj_arg max_work) {
    if(!hit_layout(table)) goto portable;
    lean_object *tarity=lean_ctor_get(table,0),*count_arg=lean_ctor_get(table,3);
    lean_object *work_arg=lean_ctor_get(table,7),*bits_arg=lean_ctor_get(table,6);
    if(!lean_is_scalar(tarity) || !lean_is_scalar(count_arg) || !lean_is_scalar(work_arg) ||
       !lean_is_scalar(bits_arg) || !lean_is_scalar(arity_arg) || !lean_is_scalar(k_arg) ||
       !lean_is_scalar(max_count) || !lean_is_scalar(max_bytes) || !lean_is_scalar(max_work))
        goto portable;
    uint64_t arity=lean_unbox(tarity),count=lean_unbox(count_arg),work=lean_unbox(work_arg);
    uint64_t bits=lean_unbox(bits_arg),k=lean_unbox(k_arg),allowed=lean_unbox(max_work);
    uint64_t bytes_allowed=lean_unbox(max_bytes);
    if(arity!=lean_unbox(arity_arg) || !arity || arity>4096 || !count || count>=UINT32_MAX ||
       bits>64) goto portable;
    size_t vector_bytes=(size_t)arity*4,offset;
    if(__builtin_mul_overflow((size_t)k,vector_bytes,&offset) ||
       offset>lean_sarray_size(exps) || vector_bytes>lean_sarray_size(exps)-offset) goto portable;
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    lean_object *exponents=lean_ctor_get(table,1),*metadata=lean_ctor_get(table,2);
    lean_object *workspace=lean_ctor_get(table,4),*slots=lean_ctor_get(table,5);
    size_t slot_bytes=lean_sarray_size(slots),capacity=slot_bytes/8;
    /* `shape`. */
    if(lean_sarray_size(exponents)!=count*arity*width || lean_sarray_size(metadata)!=count*24 ||
       slot_bytes%8 || capacity<count*4 || (capacity&(capacity-1))) goto portable;
    /* The work of reading the values, then `bytes`. */
    if(work>allowed || arity>allowed-work) goto portable;
    work+=arity;
    uint64_t reserved=arity*4+28,ws=lean_sarray_size(workspace);
    if(ws>reserved) reserved=ws;
    uint64_t bytes=lean_sarray_size(exponents)+lean_sarray_size(metadata)+reserved+slot_bytes;
    if(bytes>bytes_allowed) goto portable;
    const uint8_t *row=lean_sarray_cptr(exps)+offset;
    uint64_t degree=0,mask=0,hash=0,largest=0;
    for(size_t i=0;i<arity;++i) {
        uint64_t x=read_le(row+4*i,4);
        degree+=x;
        if(x) mask|=UINT64_C(1)<<(i%64);
        hash+=x*monomial_weight(i);
        if(x>largest) largest=x;
    }
    if(bits<64) hash&=(UINT64_C(1)<<bits)-1;
    uint64_t mixed=hit_mix(hash),key=mixed>>32;
    size_t pos=(size_t)(mixed&(capacity-1));
    const uint8_t *arena=lean_sarray_cptr(exponents),*slot_data=lean_sarray_cptr(slots);
    uint64_t link=hit_read32(slot_data+pos*8),found=UINT64_MAX;
    for(uint64_t visit=0;visit<count && link;++visit) {
        uint64_t id=link-1;
        if(work>=allowed || id>=count) goto portable;
        ++work;
        uint64_t stored=hit_read32(slot_data+pos*8+4);
        pos=(pos+1)&(capacity-1);
        link=hit_read32(slot_data+pos*8);
        if(stored!=key) continue;
        if(arity>allowed-work) goto portable;
        work+=arity;
        const uint8_t *candidate=arena+(size_t)id*arity*width;
        size_t i=0;
        while(i<arity && read_le(candidate+i*width,width)==read_le(row+4*i,4)) ++i;
        if(i==arity) {found=id;break;}
    }
    int append=found==UINT64_MAX;
    if(append) {
        if(link || count>=lean_unbox(max_count) || (count+1)*8>capacity) goto portable;
        if((width==1 && largest>255) || (width==2 && largest>65535)) goto portable;
        uint64_t size=(count+1)*(arity*width+24);
        uint64_t peak=size+reserved+slot_bytes;
        if(peak>bytes_allowed || peak>=SIZE_MAX || arity+2>allowed-work) goto portable;
        work+=arity+2;
        found=count;
    }
    lean_object *updated=hit_own(table);
    if(append) {
        size_t exponent_bytes=(size_t)count*arity*width;
        lean_object *e=hit_extend(lean_ctor_get(updated,1),exponent_bytes+(size_t)arity*width);
        lean_ctor_set(updated,1,e);
        for(size_t i=0;i<arity;++i)
            write_le(lean_sarray_cptr(e)+exponent_bytes+i*width,width,read_le(row+4*i,4));
        lean_object *md=hit_extend(lean_ctor_get(updated,2),(size_t)(count+1)*24);
        lean_ctor_set(updated,2,md);
        uint8_t *m=lean_sarray_cptr(md)+(size_t)count*24;
        hit_write64(m,degree);hit_write64(m+8,mask);hit_write64(m+16,hash);
        lean_object *sl=lean_sarray_ensure_exclusive(lean_ctor_get(updated,5));
        lean_ctor_set(updated,5,sl);
        hit_write32(lean_sarray_cptr(sl)+pos*8,count+1);
        hit_write32(lean_sarray_cptr(sl)+pos*8+4,key);
        lean_dec(lean_ctor_get(updated,3));lean_ctor_set(updated,3,lean_uint64_to_nat(count+1));
    }
    lean_dec(lean_ctor_get(updated,7));lean_ctor_set(updated,7,lean_uint64_to_nat(work));
    lean_object *ok=lean_alloc_ctor(1,1,0);lean_ctor_set(ok,0,lean_uint64_to_nat(found));
    lean_object *result=lean_alloc_ctor(0,2,0);
    lean_ctor_set(result,0,ok);lean_ctor_set(result,1,updated);
    return result;
portable:
    lean_inc(exps);
    return lean_hex_groebner_intern_packed_portable(table,exps,arity_arg,k_arg,max_count,max_bytes,max_work);
}
