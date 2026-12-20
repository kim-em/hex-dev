/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Signature exponent-vector kernels (HexGroebner/NativeVectors.lean).

   `lean_hex_groebner_ratio`, `lean_hex_groebner_pack` and
   `lean_hex_groebner_query` compute `Native.Vectors.ratioPortable`,
   `packPortable` and `queryPortable`. On their fast range they compute
   directly; everywhere else they pass all of their arguments to the exported
   portable definition, which is the reference.

   MonomialTable has eight object fields (arity, exponents, metadata, count,
   workspace, index, hashBits, work) and one trailing Width byte (u8=0, u16=1,
   u32=2); `ffi/monomial_hit.c` binds the same layout. The fast range is an
   unchanged layout, scalar arity and count, exponents of exactly
   count*arity*width bytes, and identifiers that are scalar naturals below
   count. `pack` and `query` also take fewer than 2^31 identifiers, so every
   coordinate sum is below 2^63; `ratio` also takes one of the orders lex,
   grlex and grevlex, which erase to the scalars 0, 1 and 2.

   A coordinate of a product is the sum of the identifiers' exponents. `ratio`
   compares the coordinatewise sums of `x·y` and `z·w` as `compareOn` does:
   the total degrees first for grlex and grevlex, then the first differing
   coordinate (lex, grlex) or the last one with the comparison reversed
   (grevlex). `pack` returns `none` when a coordinate exceeds 2^32 - 1 and
   otherwise writes each coordinate as a little-endian u32 word; `query` writes
   little-endian u64 words.

   `lean_hex_groebner_sort_sigs` and `lean_hex_groebner_sort_positions`
   compute `Native.Vectors.sortSigsPortable` and `sortPositionsPortable`, the
   stable increasing sort of signatures by `compareSig` (see
   `vectors_sig_order`). No pointer is retained and nothing is mutated. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

extern uint8_t lean_hex_groebner_ratio_portable(lean_obj_arg table, lean_obj_arg order,
    lean_obj_arg x, lean_obj_arg y, lean_obj_arg z, lean_obj_arg w);
extern lean_object *lean_hex_groebner_pack_portable(lean_obj_arg table, lean_obj_arg ids);
extern lean_object *lean_hex_groebner_query_portable(lean_obj_arg table, lean_obj_arg ids);
extern lean_object *lean_hex_groebner_sort_sigs_portable(lean_obj_arg table, lean_obj_arg order,
    lean_obj_arg sigs);
extern lean_object *lean_hex_groebner_sort_positions_portable(lean_obj_arg table,
    lean_obj_arg order, lean_obj_arg sigs);
#include <stdlib.h>

typedef struct {
    const uint8_t *exponents;
    uint64_t arity, count;
    unsigned width;
} vectors_table;

static inline uint64_t vectors_read(const uint8_t *p, unsigned width) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    switch(width) {
    case 1: return p[0];
    case 2: {uint16_t v; memcpy(&v,p,2); return v;}
    default: {uint32_t v; memcpy(&v,p,4); return v;}
    }
#else
    uint64_t out=0;
    for(unsigned k=0;k<width;++k) out|=(uint64_t)p[k]<<(8*k);
    return out;
#endif
}

static inline void vectors_write(uint8_t *p, uint64_t value, unsigned width) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(value>>(8*k));
}

/* The table layout bound by `ffi/monomial_hit.c`, with its geometry; see the
   header comment. */
static int vectors_layout(b_lean_obj_arg table, vectors_table *out) {
    if(lean_is_scalar(table) || !lean_is_ctor(table) || lean_ctor_num_objs(table)!=8) return 0;
    lean_object *exponents=lean_ctor_get(table,1);
    if(lean_is_scalar(exponents) || !lean_is_sarray(exponents) ||
       lean_sarray_elem_size(exponents)!=1) return 0;
    lean_object *arity=lean_ctor_get(table,0),*count=lean_ctor_get(table,3);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    if(!lean_is_scalar(arity) || !lean_is_scalar(count) || tag>2) return 0;
    out->arity=lean_unbox(arity); out->count=lean_unbox(count);
    out->width=tag==0?1:tag==1?2:4;
    size_t bytes;
    if(__builtin_mul_overflow((size_t)out->count,(size_t)out->arity,&bytes) ||
       __builtin_mul_overflow(bytes,(size_t)out->width,&bytes) ||
       bytes!=lean_sarray_size(exponents)) return 0;
    out->exponents=lean_sarray_cptr(exponents);
    return 1;
}

static inline int vectors_id(b_lean_obj_arg id, const vectors_table *t) {
    return lean_is_scalar(id) && lean_unbox(id)<t->count;
}

static inline const uint8_t *vectors_row(const vectors_table *t, b_lean_obj_arg id) {
    return t->exponents+(size_t)lean_unbox(id)*(size_t)t->arity*t->width;
}

LEAN_EXPORT uint8_t lean_hex_groebner_ratio(b_lean_obj_arg table, b_lean_obj_arg order,
        lean_obj_arg x, lean_obj_arg y, lean_obj_arg z, lean_obj_arg w) {
    vectors_table t;
    if(!vectors_layout(table,&t) || !lean_is_scalar(order) || lean_unbox(order)>2 ||
       !vectors_id(x,&t) || !vectors_id(y,&t) || !vectors_id(z,&t) || !vectors_id(w,&t)) {
        lean_inc(table); lean_inc(order);
        return lean_hex_groebner_ratio_portable(table,order,x,y,z,w);
    }
    size_t o=lean_unbox(order);
    const uint8_t *px=vectors_row(&t,x),*py=vectors_row(&t,y);
    const uint8_t *pz=vectors_row(&t,z),*pw=vectors_row(&t,w);
    unsigned __int128 da=0,db=0;
    int differ=0;
    uint8_t first_cmp=1,last_cmp=1;
    for(size_t k=0;k<(size_t)t.arity*t.width;k+=t.width) {
        uint64_t a=vectors_read(px+k,t.width)+vectors_read(py+k,t.width);
        uint64_t b=vectors_read(pz+k,t.width)+vectors_read(pw+k,t.width);
        da+=a; db+=b;
        if(a!=b) {
            if(!differ) {differ=1; first_cmp=a<b?0:2;}
            last_cmp=a<b?2:0;
            if(o==0) return first_cmp;
        }
    }
    if(o!=0 && da!=db) return da<db?0:2;
    if(!differ) return 1;
    return o==2?last_cmp:first_cmp;
}

/* Coordinate sums of `ids` written as `width`-byte little-endian words, or
   `none` when a sum exceeds `limit`. */
static lean_object *vectors_product(b_lean_obj_arg table, b_lean_obj_arg ids, unsigned width,
        uint64_t limit, int *fallback) {
    vectors_table t;
    *fallback=1;
    if(!vectors_layout(table,&t)) return NULL;
    size_t n=lean_array_size(ids);
    if(n>=((size_t)1<<31)) return NULL;
    lean_object **data=lean_array_cptr(ids);
    for(size_t j=0;j<n;++j) if(!vectors_id(data[j],&t)) return NULL;
    size_t size;
    if(__builtin_mul_overflow((size_t)t.arity,(size_t)width,&size) ||
       size>(size_t)LEAN_MAX_SMALL_NAT) return NULL;
    *fallback=0;
    lean_object *out=lean_alloc_sarray(1,size,size);
    uint8_t *bytes=lean_sarray_cptr(out);
    for(size_t i=0;i<t.arity;++i) {
        uint64_t e=0;
        size_t k=i*t.width;
        for(size_t j=0;j<n;++j) e+=vectors_read(vectors_row(&t,data[j])+k,t.width);
        if(e>limit) {lean_dec_ref(out); return lean_box(0);}
        vectors_write(bytes+i*width,e,width);
    }
    lean_object *some=lean_alloc_ctor(1,1,0);
    lean_ctor_set(some,0,out);
    return some;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_pack(b_lean_obj_arg table, b_lean_obj_arg ids) {
    int fallback;
    lean_object *out=vectors_product(table,ids,4,UINT32_MAX,&fallback);
    if(!fallback) return out;
    lean_inc(table); lean_inc(ids);
    return lean_hex_groebner_pack_portable(table,ids);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_query(b_lean_obj_arg table, b_lean_obj_arg ids) {
    int fallback;
    lean_object *out=vectors_product(table,ids,8,UINT64_MAX,&fallback);
    if(!fallback) return out;
    lean_inc(table); lean_inc(ids);
    return lean_hex_groebner_query_portable(table,ids);
}

/* Stable increasing Schreyer sort of borrowed signatures. A signature is a
   constructor of two naturals, its index and its Schreyer monomial.
   `MonomialTable.compare` compares the cached total degrees (grlex, grevlex),
   then the first differing coordinate (lex, grlex) or the last one reversed
   (grevlex); `compareSig` then compares the indices. So each signature gets a
   big-endian key of `words` u64 words: the degree, the exponents in that
   coordinate order (grevlex: complemented) and the u32 index, and the keys
   compare as `compareSig` does. A stable sort by a total preorder is unique,
   so the bottom-up stable merge of positions by key is the portable
   `mergeSort`. Returns the malloc'd positions, or NULL outside the fast
   range: an unchanged table layout with 24 metadata bytes per monomial, at
   most 4096 variables, a scalar lex, grlex or grevlex order, fewer than 2^31
   signatures, indices below 2^32 and Schreyer identifiers below the count. */
static uint32_t *vectors_sig_order(b_lean_obj_arg table, b_lean_obj_arg order,
        b_lean_obj_arg sigs, size_t *size) {
    vectors_table t;
    if(!vectors_layout(table,&t) || !lean_is_scalar(order) || lean_unbox(order)>2) return NULL;
    lean_object *metadata=lean_ctor_get(table,2);
    size_t meta_bytes;
    if(lean_is_scalar(metadata) || !lean_is_sarray(metadata) ||
       lean_sarray_elem_size(metadata)!=1 ||
       __builtin_mul_overflow((size_t)t.count,(size_t)24,&meta_bytes) ||
       lean_sarray_size(metadata)!=meta_bytes) return NULL;
    const uint8_t *meta=lean_sarray_cptr(metadata);
    size_t n=lean_array_size(sigs);
    if(n>=((size_t)1<<31) || t.arity>4096) return NULL;
    lean_object **data=lean_array_cptr(sigs);
    for(size_t j=0;j<n;++j) {
        lean_object *s=data[j];
        if(lean_is_scalar(s) || lean_ctor_num_objs(s)!=2) return NULL;
        lean_object *index=lean_ctor_get(s,0),*schreyer=lean_ctor_get(s,1);
        if(!lean_is_scalar(index) || lean_unbox(index)>UINT32_MAX || !vectors_id(schreyer,&t))
            return NULL;
    }
    unsigned o=(unsigned)lean_unbox(order);
    size_t bytes=(o?8:0)+(size_t)t.arity*t.width+4,words=(bytes+7)/8;
    uint32_t *perm=malloc(2*n*sizeof(uint32_t)+1);
    uint64_t *keys=malloc(n*words*sizeof(uint64_t)+1);
    uint8_t *raw=malloc(words*8);
    if(!perm || !keys || !raw) lean_internal_panic_out_of_memory();
    uint64_t top=t.width==4?UINT32_MAX:(UINT64_C(1)<<(8*t.width))-1;
    for(size_t j=0;j<n;++j) {
        lean_object *s=data[j];
        size_t id=lean_unbox(lean_ctor_get(s,1)),at=0;
        uint64_t index=lean_unbox(lean_ctor_get(s,0));
        memset(raw,0,words*8);
        if(o) {
            uint64_t d=0;
            for(unsigned b=0;b<8;++b) d|=(uint64_t)meta[id*24+b]<<(8*b);
            for(unsigned b=8;b-->0;) raw[at++]=(uint8_t)(d>>(8*b));
        }
        const uint8_t *row=t.exponents+id*(size_t)t.arity*t.width;
        for(size_t k=0;k<t.arity;++k) {
            uint64_t v=vectors_read(row+(o==2?t.arity-1-k:k)*t.width,t.width);
            if(o==2) v=top-v;
            for(unsigned b=t.width;b-->0;) raw[at++]=(uint8_t)(v>>(8*b));
        }
        for(unsigned b=4;b-->0;) raw[at++]=(uint8_t)(index>>(8*b));
        for(size_t w=0;w<words;++w) {
            uint64_t x=0;
            for(unsigned b=0;b<8;++b) x=x<<8|raw[w*8+b];
            keys[j*words+w]=x;
        }
        perm[j]=(uint32_t)j;
    }
    free(raw);
    uint32_t *a=perm,*tmp=perm+n;
    for(size_t width=1;width<n;width*=2) {
        for(size_t start=0;start<n;start+=2*width) {
            size_t middle=start+width<n?start+width:n,stop=start+2*width<n?start+2*width:n;
            size_t l=start,r=middle,out=start;
            while(out<stop) {
                int left=l<middle;
                if(left && r<stop) {
                    const uint64_t *x=keys+(size_t)a[l]*words,*y=keys+(size_t)a[r]*words;
                    size_t w=0;
                    while(w<words && x[w]==y[w]) ++w;
                    left=w==words || x[w]<y[w];
                }
                tmp[out++]=left?a[l++]:a[r++];
            }
        }
        uint32_t *swap=a;a=tmp;tmp=swap;
    }
    free(keys);
    if(a!=perm) memcpy(perm,a,n*sizeof(uint32_t));
    *size=n;
    return perm;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_sort_sigs(b_lean_obj_arg table, b_lean_obj_arg order,
        b_lean_obj_arg sigs) {
    size_t n;
    uint32_t *perm=vectors_sig_order(table,order,sigs,&n);
    if(!perm) {
        lean_inc(table); lean_inc(order); lean_inc(sigs);
        return lean_hex_groebner_sort_sigs_portable(table,order,sigs);
    }
    lean_object *out=lean_alloc_array(n,n);
    lean_object **source=lean_array_cptr(sigs),**target=lean_array_cptr(out);
    for(size_t j=0;j<n;++j) {target[j]=source[perm[j]]; lean_inc(target[j]);}
    free(perm);
    return out;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_sort_positions(b_lean_obj_arg table,
        b_lean_obj_arg order, b_lean_obj_arg sigs) {
    size_t n;
    uint32_t *perm=vectors_sig_order(table,order,sigs,&n);
    if(!perm) {
        lean_inc(table); lean_inc(order); lean_inc(sigs);
        return lean_hex_groebner_sort_positions_portable(table,order,sigs);
    }
    lean_object *out=lean_alloc_array(n,n);
    lean_object **target=lean_array_cptr(out);
    for(size_t j=0;j<n;++j) target[j]=lean_box(perm[j]);
    free(perm);
    return out;
}
