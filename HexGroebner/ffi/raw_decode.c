/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Implements Native.Raw.decode (NativeRaw.lean). `field` is the erased
   PrimeField modulus; the MonomialTable (eight object fields, then its Width
   byte) and the support and coefficient buffers are borrowed. The result is
   `none` exactly when `Native.Raw.fits` fails. Otherwise each term is a RawTerm
   (one Array Nat field, one UInt64 scalar) holding its identifier's exponents
   in the table's little-endian Width encoding and its coefficient in the
   field's width. */
static uint64_t raw_read(const uint8_t *data,size_t width) {
    uint64_t x=data[0];
    if(width>1) x|=(uint64_t)data[1]<<8;
    if(width>2) x|=(uint64_t)data[2]<<16 | (uint64_t)data[3]<<24;
    return x;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_to_raw(uint64_t field,b_lean_obj_arg table,
        b_lean_obj_arg support,b_lean_obj_arg coefficients) {
    lean_object *arity_arg=lean_ctor_get(table,0),*exponents=lean_ctor_get(table,1);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    if(sizeof(void*)!=8 || !lean_is_scalar(arity_arg) || tag>2 ||
       lean_unbox(arity_arg)>(UINT64_C(1)<<20)) return lean_box(0);
    size_t arity=lean_unbox(arity_arg),ew=tag==0?1:tag==1?2:4;
    size_t cw=field<=256?1:field<=65536?2:4;
    size_t n=lean_sarray_size(support)/4,available=lean_sarray_size(exponents);
    const uint8_t *ids=lean_sarray_cptr(support),*values=lean_sarray_cptr(coefficients);
    const uint8_t *packed=lean_sarray_cptr(exponents);
    if(lean_sarray_size(coefficients)/cw<n) return lean_box(0);
    /* (id+1)*arity < 2^53: identifiers are u32 and arity is at most 2^20. */
    for(size_t i=0;i<n;++i)
        if((raw_read(ids+4*i,4)+1)*arity>available/ew) return lean_box(0);
    lean_object *out=lean_alloc_array(n,n);
    for(size_t i=0;i<n;++i) {
        const uint8_t *row=packed+(size_t)raw_read(ids+4*i,4)*arity*ew;
        lean_object *vector=lean_alloc_array(arity,arity);
        lean_object **slots=lean_array_cptr(vector);
        for(size_t j=0;j<arity;++j) slots[j]=lean_box(raw_read(row+j*ew,ew));
        lean_object *term=lean_alloc_ctor(0,1,8);
        lean_ctor_set(term,0,vector);
        lean_ctor_set_uint64(term,sizeof(void*),raw_read(values+i*cw,cw));
        lean_array_cptr(out)[i]=term;
    }
    lean_object *some=lean_alloc_ctor(1,1,0);
    lean_ctor_set(some,0,out);
    return some;
}

/* Implements Native.Raw.encode (NativeRaw.lean): `out` (owned) followed by the
   numeric interchange basis. `polynomials` is a borrowed Array of Arrays of
   RawTerm. One pass writes into a buffer that doubles when a term might not
   fit; the result is trimmed to the bytes written. */
static uint8_t *raw_put(uint8_t *p,uint64_t x) {
    uint8_t digits[20];
    size_t i=20;
    do {digits[--i]=(uint8_t)('0'+x%10);x/=10;} while(x);
    memcpy(p,digits+i,20-i);
    return p+20-i;
}

/* Decimal digits of a natural beyond the scalar range, written at `p` when it
   is nonnull: the quotient by 10^18, then the 18-digit zero-padded remainder.
   Returns the digit count. */
static size_t raw_big(b_lean_obj_arg n,uint8_t *p) {
    if(lean_is_scalar(n)) {
        uint8_t digits[20];
        size_t count=(size_t)(raw_put(digits,lean_unbox(n))-digits);
        if(p) memcpy(p,digits,count);
        return count;
    }
    lean_object *base=lean_box(UINT64_C(1000000000000000000));
    lean_object *q=lean_nat_div(n,base),*r=lean_nat_mod(n,base);
    size_t high=raw_big(q,p);
    lean_dec(q);
    uint64_t low=lean_unbox(r);
    if(p) for(size_t i=18;i-->0;) {p[high+i]=(uint8_t)('0'+low%10);low/=10;}
    return high+18;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_encode_raw(lean_obj_arg out,b_lean_obj_arg polynomials) {
    size_t np=lean_array_size(polynomials),used=lean_sarray_size(out);
    size_t capacity=used+64+16*np;
    lean_object *r=lean_alloc_sarray(1,0,capacity);
    memcpy(lean_sarray_cptr(r),lean_sarray_cptr(out),used);
    lean_dec(out);
    lean_object **ps=lean_array_cptr(polynomials);
    uint8_t *p=lean_sarray_cptr(r)+used;
    *p++='[';
    for(size_t i=0;i<np;++i) {
        size_t nt=lean_array_size(ps[i]);
        lean_object **ts=lean_array_cptr(ps[i]);
        for(size_t j=0;j<=nt;++j) {
            /* A term needs at most 26 bytes beyond its exponents, and each scalar
               exponent at most 20 digits and a comma; the polynomial's closing
               bytes and the basis's fit in the same reserve. */
            lean_object *e=j<nt?lean_ctor_get(ts[j],0):NULL;
            size_t ne=e?lean_array_size(e):0,need=32+21*ne;
            for(size_t k=0;k<ne;++k)
                if(!lean_is_scalar(lean_array_cptr(e)[k])) need+=raw_big(lean_array_cptr(e)[k],NULL);
            size_t at=(size_t)(p-lean_sarray_cptr(r));
            if(capacity-at<need) {
                size_t grown=2*capacity>at+need?2*capacity:at+need;
                lean_object *next=lean_alloc_sarray(1,0,grown);
                memcpy(lean_sarray_cptr(next),lean_sarray_cptr(r),at);
                lean_dec(r);
                r=next;capacity=grown;p=lean_sarray_cptr(r)+at;
            }
            if(j==0) {if(i) *p++=',';*p++='[';}
            if(j==nt) {*p++=']';break;}
            if(j) *p++=',';
            *p++='[';*p++='[';
            for(size_t k=0;k<ne;++k) {
                if(k) *p++=',';
                lean_object *x=lean_array_cptr(e)[k];
                p=lean_is_scalar(x)?raw_put(p,lean_unbox(x)):p+raw_big(x,p);
            }
            *p++=']';*p++=',';
            p=raw_put(p,lean_ctor_get_uint64(ts[j],sizeof(void*)));
            *p++=']';
        }
    }
    *p++=']';
    lean_to_sarray(r)->m_size=(size_t)(p-lean_sarray_cptr(r));
    return r;
}

/* Implements Native.Raw.encodePacked (NativeRaw.lean): `out` (owned) followed
   by the interchange encoding of the terms Native.Raw.decode reads from the
   borrowed table, support and coefficients, or `none` exactly when decode
   returns `none`. The digits are written straight from the packed buffers;
   every exponent of a Width encoding has at most 10 digits and every
   coefficient at most 20, so one bound sizes the result. */
LEAN_EXPORT lean_obj_res lean_hex_groebner_encode_packed(lean_obj_arg out,uint64_t field,
        b_lean_obj_arg table,b_lean_obj_arg support,b_lean_obj_arg coefficients) {
    lean_object *arity_arg=lean_ctor_get(table,0),*exponents=lean_ctor_get(table,1);
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    if(sizeof(void*)!=8 || !lean_is_scalar(arity_arg) || tag>2 ||
       lean_unbox(arity_arg)>(UINT64_C(1)<<20)) {lean_dec(out);return lean_box(0);}
    size_t arity=lean_unbox(arity_arg),ew=tag==0?1:tag==1?2:4;
    size_t cw=field<=256?1:field<=65536?2:4;
    size_t n=lean_sarray_size(support)/4,available=lean_sarray_size(exponents);
    const uint8_t *ids=lean_sarray_cptr(support),*values=lean_sarray_cptr(coefficients);
    const uint8_t *packed=lean_sarray_cptr(exponents);
    if(lean_sarray_size(coefficients)/cw<n) {lean_dec(out);return lean_box(0);}
    for(size_t i=0;i<n;++i)
        if((raw_read(ids+4*i,4)+1)*arity>available/ew) {lean_dec(out);return lean_box(0);}
    /* Each term is `[[e,…,e],c]` plus a separating comma: 6 bytes of
       punctuation, arity exponents of at most 10 digits and arity-1 commas,
       and at most 20 coefficient digits. */
    size_t used=lean_sarray_size(out),capacity=used+2+n*(26+11*arity);
    lean_object *r=lean_alloc_sarray(1,0,capacity);
    memcpy(lean_sarray_cptr(r),lean_sarray_cptr(out),used);
    lean_dec(out);
    uint8_t *p=lean_sarray_cptr(r)+used;
    *p++='[';
    for(size_t i=0;i<n;++i) {
        if(i) *p++=',';
        *p++='[';*p++='[';
        const uint8_t *row=packed+(size_t)raw_read(ids+4*i,4)*arity*ew;
        for(size_t j=0;j<arity;++j) {
            if(j) *p++=',';
            p=raw_put(p,raw_read(row+j*ew,ew));
        }
        *p++=']';*p++=',';
        p=raw_put(p,raw_read(values+i*cw,cw));
        *p++=']';
    }
    *p++=']';
    lean_to_sarray(r)->m_size=(size_t)(p-lean_sarray_cptr(r));
    lean_object *some=lean_alloc_ctor(1,1,0);
    lean_ctor_set(some,0,r);
    return some;
}
