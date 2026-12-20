/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Column-to-monomial remap of decoded matrix rows (HexGroebner/NativeDecode.lean).

   `lean_hex_groebner_remap_rows` computes `Native.Decode.remapPortable`: each
   complete little-endian u32 column c of the row becomes the low 32 bits of
   `columns[c]!` (0 beyond the array), packed little endian; a trailing
   partial column is ignored. When every selected identifier is a scalar
   natural it writes the result directly; otherwise it passes both arguments
   to the exported portable definition, which is the reference. Arguments are
   borrowed, nothing is mutated and no pointer is retained. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

extern lean_object *lean_hex_groebner_remap_rows_portable(lean_obj_arg columns, lean_obj_arg row);

static inline uint32_t remap_read32(const uint8_t *p) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    uint32_t v; memcpy(&v,p,4); return v;
#else
    return (uint32_t)p[0]|(uint32_t)p[1]<<8|(uint32_t)p[2]<<16|(uint32_t)p[3]<<24;
#endif
}

static inline void remap_write32(uint8_t *p, uint32_t v) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
    memcpy(p,&v,4);
#else
    p[0]=(uint8_t)v; p[1]=(uint8_t)(v>>8); p[2]=(uint8_t)(v>>16); p[3]=(uint8_t)(v>>24);
#endif
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_remap_rows(b_lean_obj_arg columns, b_lean_obj_arg row) {
    size_t bytes=lean_sarray_size(row),count=bytes/4,size=lean_array_size(columns);
    const uint8_t *in=lean_sarray_cptr(row);
    lean_object *const *ids=lean_array_cptr(columns);
    lean_object *out=lean_alloc_sarray(1,count*4,bytes);
    uint8_t *dst=lean_sarray_cptr(out);
    for(size_t i=0;i<count;++i) {
        uint32_t c=remap_read32(in+4*i);
        lean_object *id=c<size?ids[c]:lean_box(0);
        if(!lean_is_scalar(id)) {
            lean_dec_ref(out);
            lean_inc(columns); lean_inc(row);
            return lean_hex_groebner_remap_rows_portable(columns,row);
        }
        remap_write32(dst+4*i,(uint32_t)lean_unbox(id));
    }
    return out;
}
