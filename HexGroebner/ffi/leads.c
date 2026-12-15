/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Leading-monomial divisor scan of interreduction (HexGroebner/NativeLeads.lean).

   `lean_hex_groebner_redundant` computes `Native.Leads.redundantPortable`. On
   its fast range it scans directly; everywhere else it passes all of its
   arguments to the exported portable definition, which is the reference.

   MonomialTable has eight object fields (arity, exponents, metadata, count,
   workspace, index, hashBits, work) and one trailing Width byte (u8=0, u16=1,
   u32=2); `ffi/monomial_hit.c` binds the same layout. The fast range is an
   unchanged layout, scalar arity and count, exponents of exactly
   count*arity*width bytes, metadata of exactly count*24 bytes (degree, mask
   and hash as little-endian u64 words), and scalar position, charge,
   allowance and counter. A leading identifier that is not scalar exceeds every
   scalar count, so `MonomialTable.divides` rejects it, as it does any
   identifier at or beyond count.

   Divisibility applies the same exact test as the reference: identifiers
   below count, cached degree no larger, support mask a subset, then every
   exponent no larger. A visit costs `charge` and exhausts exactly when the
   counter plus `charge` exceeds the allowance, returning the counter before
   that visit. Results are below the scalar allowance. No pointer is retained
   and nothing is mutated. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

extern lean_object *lean_hex_groebner_redundant_portable(lean_obj_arg table,
    lean_obj_arg leads, lean_obj_arg i, lean_obj_arg charge, lean_obj_arg max_work,
    lean_obj_arg j, lean_obj_arg work);

static inline uint64_t leads_read(const uint8_t *p, unsigned width) {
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

/* The table layout bound by `ffi/monomial_hit.c`; see the header comment. */
static int leads_layout(b_lean_obj_arg table) {
    if(lean_is_scalar(table) || !lean_is_ctor(table) || lean_ctor_num_objs(table)!=8) return 0;
    for(unsigned k=1;k<=2;++k) {
        lean_object *bytes=lean_ctor_get(table,k);
        if(lean_is_scalar(bytes) || !lean_is_sarray(bytes) || lean_sarray_elem_size(bytes)!=1)
            return 0;
    }
    return lean_is_scalar(lean_ctor_get(table,0)) && lean_is_scalar(lean_ctor_get(table,3)) &&
        lean_ctor_get_uint8(table,8*sizeof(void*))<=2;
}

static lean_object *leads_result(int status, uint64_t work) {
    lean_object *found=lean_box(0);
    if(status) {found=lean_alloc_ctor(1,1,0); lean_ctor_set(found,0,lean_box(status==1));}
    lean_object *out=lean_alloc_ctor(0,2,0);
    lean_ctor_set(out,0,found); lean_ctor_set(out,1,lean_uint64_to_nat(work));
    return out;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_redundant(b_lean_obj_arg table, b_lean_obj_arg leads,
        lean_obj_arg i_arg, lean_obj_arg charge_arg, lean_obj_arg max_arg, lean_obj_arg j_arg,
        lean_obj_arg work_arg) {
    if(!leads_layout(table) || !lean_is_scalar(i_arg) || !lean_is_scalar(charge_arg) ||
       !lean_is_scalar(max_arg) || !lean_is_scalar(j_arg) || !lean_is_scalar(work_arg))
        goto portable;
    uint64_t arity=lean_unbox(lean_ctor_get(table,0)),count=lean_unbox(lean_ctor_get(table,3));
    uint8_t tag=lean_ctor_get_uint8(table,8*sizeof(void*));
    unsigned width=tag==0?1:tag==1?2:4;
    const uint8_t *exponents=lean_sarray_cptr(lean_ctor_get(table,1));
    const uint8_t *metadata=lean_sarray_cptr(lean_ctor_get(table,2));
    size_t exponent_bytes,metadata_bytes;
    if(__builtin_mul_overflow((size_t)count,(size_t)arity,&exponent_bytes) ||
       __builtin_mul_overflow(exponent_bytes,(size_t)width,&exponent_bytes) ||
       __builtin_mul_overflow((size_t)count,(size_t)24,&metadata_bytes) ||
       exponent_bytes!=lean_sarray_size(lean_ctor_get(table,1)) ||
       metadata_bytes!=lean_sarray_size(lean_ctor_get(table,2)) ||
       arity>SIZE_MAX/width) goto portable;
    uint64_t i=lean_unbox(i_arg),charge=lean_unbox(charge_arg),max_work=lean_unbox(max_arg);
    uint64_t j=lean_unbox(j_arg),work=lean_unbox(work_arg);
    size_t n=lean_array_size(leads);
    /* `leads[i]!` reads the default identifier 0 past the end. */
    lean_object *leading_arg=i<n?lean_array_get_core(leads,i):lean_box(0);
    int valid=lean_is_scalar(leading_arg) && lean_unbox(leading_arg)<count;
    uint64_t leading=valid?lean_unbox(leading_arg):0,degree=0,mask=0;
    const uint8_t *row=exponents;
    size_t row_bytes=(size_t)arity*width;
    if(valid) {
        degree=leads_read(metadata+leading*24,8);
        mask=leads_read(metadata+leading*24+8,8);
        row=exponents+leading*row_bytes;
    }
    int over=work>max_work;
    uint64_t room=over?0:max_work-work;
    for(;j<n;++j) {
        if(over || charge>room) return leads_result(0,work);
        room-=charge; work+=charge;
        lean_object *other_arg=lean_array_get_core(leads,j);
        if(!valid || j==i || !lean_is_scalar(other_arg)) continue;
        uint64_t other=lean_unbox(other_arg);
        if(other>=count) continue;
        const uint8_t *m=metadata+other*24;
        uint64_t other_mask=leads_read(m+8,8);
        if(leads_read(m,8)>degree || (other_mask&mask)!=other_mask) continue;
        if(other==leading && j>i) continue;
        const uint8_t *x=exponents+other*row_bytes;
        int divides=1;
        for(size_t k=0;k<row_bytes;k+=width)
            if(leads_read(x+k,width)>leads_read(row+k,width)) {divides=0; break;}
        if(divides) return leads_result(1,work);
    }
    return leads_result(2,work);
portable:
    lean_inc(table); lean_inc(leads);
    return lean_hex_groebner_redundant_portable(table,leads,i_arg,charge_arg,max_arg,j_arg,work_arg);
}
