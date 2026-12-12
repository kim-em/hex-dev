/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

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
