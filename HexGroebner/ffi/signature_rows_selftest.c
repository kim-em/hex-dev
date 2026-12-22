/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Row copies of the signature step (`sig_take`, `sig_view`, `sig_keep`,
   `sig_drop`), carved from the frame's chunks by `sig_words`. Over value
   widths 1, 2 and 4 and rows that are empty, short, fill chunks or need an
   allocation of their own, dropped rows must return their copies to the
   frame, every kept pivot is compared with its source row
   after all rows of the frame have been copied, so overlapping or reused
   copies are detected, and `sig_release` must leave no allocation of the
   frame alive. Linked to the Lean runtime for the packed rows. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);

static long live;
static void *test_malloc(size_t n) {void *p=malloc(n);if(p) ++live;return p;}
static void *test_realloc(void *p,size_t n) {void *q=realloc(p,n);if(q && !p) ++live;return q;}
static void test_free(void *p) {if(p) --live;free(p);}
#define malloc(n) test_malloc(n)
#define realloc(p,n) test_realloc(p,n)
#define free(p) test_free(p)
#include "signature.h"
#undef malloc
#undef realloc
#undef free

static void require(int condition,const char *message) {
    if(!condition) {fprintf(stderr,"signature_rows_selftest: %s\n",message);exit(1);}
}
static uint64_t state=0x9E3779B97F4A7C15ULL;
static uint64_t next(void) {state^=state<<13;state^=state>>7;state^=state<<17;return state;}
static uint64_t below(uint64_t n) {return next()%n;}

#define ROWS 300
#define COLUMNS 100000

static void put(uint8_t *d,unsigned w,uint64_t v) {for(unsigned i=0;i<w;++i) d[i]=(uint8_t)(v>>(8*i));}
static uint64_t get(const uint8_t *d,unsigned w) {
    uint64_t v=0;for(unsigned i=0;i<w;++i) v|=(uint64_t)d[i]<<(8*i);return v;
}

/* Lengths: mostly short, some empty, some filling much of a chunk, some above
   a quarter chunk (an allocation of their own). */
static size_t random_length(void) {
    uint64_t k=below(20);
    if(k==0) return 0;
    if(k<14) return 1+below(120);
    if(k<18) return 1000+below(3000);
    return 4097+below(20000);
}

static void frame_case(uint64_t p,unsigned w) {
    lean_object *rows=lean_alloc_array(ROWS,ROWS),*values=lean_alloc_array(ROWS,ROWS);
    for(size_t r=0;r<ROWS;++r) {
        size_t n=random_length();
        lean_object *cs=lean_alloc_sarray(1,4*n,4*n),*vs=lean_alloc_sarray(1,(size_t)w*n,(size_t)w*n);
        uint64_t c=below(8);
        for(size_t i=0;i<n;++i) {
            put(lean_sarray_cptr(cs)+4*i,4,c);put(lean_sarray_cptr(vs)+(size_t)w*i,w,1+below(p-1));
            c+=1+below(3);
        }
        lean_array_cptr(rows)[r]=cs;lean_array_cptr(values)[r]=vs;
    }
    long before=live;
    struct sig_frame f;memset(&f,0,sizeof f);
    f.p=p;f.big=(UINT64_C(1)<<63)/p*p;f.columns=COLUMNS;f.w=w;f.prime=sig_prime(p);
    uint64_t inv[ROWS],source[ROWS];size_t kept=0;
    const sig_u32 *vc[ROWS],*vv[ROWS];size_t vn[ROWS],views=0;uint64_t vr[ROWS];
    for(size_t r=0;r<ROWS;++r) {
        uint64_t kind=below(8);
        if(kind==0) {
            require(sig_view(&f,rows,values,r,&vc[views],&vv[views],&vn[views]),"view");
            vr[views++]=r;continue;
        }
        if(kind==1) {
            /* A band of up to three rows, dropped in reverse: the frame takes
               back their copies, keeping at most the chunks they opened, with
               the current one empty. */
            uint8_t *at=f.at;size_t owned=f.nowned;
            struct sig_row band[3];size_t nb=0;
            for(size_t t=1+below(3);t>0 && r<ROWS;--t,++r) {
                require(sig_take(&f,rows,values,r,&band[nb]),"take");
                require(band[nb].n==lean_sarray_size(lean_array_get_core(rows,r))/4,"length");
                ++nb;
            }
            --r;
            size_t opened=f.nowned-owned;
            while(nb>0) sig_drop(&f,&band[--nb]);
            require(f.at==at || (f.nowned>owned && f.at==(uint8_t *)f.owned[f.nowned-1]),
                    "dropped copies return");
            require(f.nowned-owned<=opened && f.nowned-owned<=2,"dropped allocations return");
            continue;
        }
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
        uint8_t *at=f.at;size_t owned=f.nowned;
#endif
        struct sig_row x;
        require(sig_take(&f,rows,values,r,&x),"take");
        require(x.n==lean_sarray_size(lean_array_get_core(rows,r))/4,"length");
        uint64_t s=kind==2?1:1+below(p-1);
        require(sig_keep(&f,&x,s),"keep");
        require(!x.oc && !x.ov,"kept copies move to the frame");
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__
        /* An unscaled pivot of 2-byte values reads them in place and returns
           its widened copy to the frame. */
        const struct sig_pivot *pv=&f.piv[f.npiv-1];
        if(w==2 && s==1) {
            require(pv->vw==2 && pv->val==(const void *)lean_sarray_cptr(lean_array_get_core(values,r)),
                    "unscaled 2-byte pivot in place");
            require(f.at==at || (f.nowned==owned+1 && f.at==(uint8_t *)f.owned[owned]),
                    "widened copy returns");
        } else require(pv->vw==4,"u32 pivot");
#endif
        inv[kept]=s;source[kept++]=r;
    }
    require(f.npiv==kept,"pivot count");
    for(size_t k=0;k<kept;++k) {
        lean_object *cs=lean_array_get_core(rows,source[k]),*vs=lean_array_get_core(values,source[k]);
        size_t n=lean_sarray_size(cs)/4;
        require(f.piv[k].n==n,"pivot length");
        for(size_t i=0;i<n;++i) {
            require(f.piv[k].col[i]==get(lean_sarray_cptr(cs)+4*i,4),"pivot column");
            uint64_t v=f.piv[k].vw==2?((const uint16_t *)f.piv[k].val)[i]:((const sig_u32 *)f.piv[k].val)[i];
            require(v==get(lean_sarray_cptr(vs)+(size_t)w*i,w)*inv[k]%p,"pivot value");
        }
    }
    for(size_t k=0;k<views;++k) {
        lean_object *cs=lean_array_get_core(rows,vr[k]),*vs=lean_array_get_core(values,vr[k]);
        size_t n=lean_sarray_size(cs)/4;
        require(vn[k]==n,"view length");
        for(size_t i=0;i<n;++i) {
            require(vc[k][i]==get(lean_sarray_cptr(cs)+4*i,4),"view column");
            require(vv[k][i]==get(lean_sarray_cptr(vs)+(size_t)w*i,w),"view value");
        }
    }
    sig_release(&f);
    require(live==before,"frame allocations released");
    lean_dec(rows);lean_dec(values);
}

int main(void) {
    lean_initialize_runtime_module();
    for(unsigned round=0;round<20;++round) {
        frame_case(251,1);frame_case(32003,2);frame_case(2147483647,4);
    }
    printf("signature_rows_selftest: ok\n");
    return 0;
}
