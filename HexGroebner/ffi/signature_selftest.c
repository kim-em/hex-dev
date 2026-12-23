/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#define HEX_GROEBNER_NO_LEAN
#define HEX_GROEBNER_SIGNATURE_SELFTEST
#include "signature.h"
#include <stdio.h>

/* Compares sig_band, with and without AVX-512, sig_band16 and sig_band32 with each
   of their kernels, and sig_single with row-by-row reduction of
   the band rows by the pivots and by the remainders of earlier band rows, and
   the masked syzygy sets with a linear model without masks; and sig_group16
   and sig_group32 with the rows one after the other, installs included. */

static void require(int condition,const char *message) {
    if(!condition) {fprintf(stderr,"signature_selftest: %s\n",message);exit(1);}
}
static uint64_t state=88172645463325252ULL;
static uint64_t next(void) {state^=state<<13;state^=state>>7;state^=state<<17;return state;}
static uint64_t below(uint64_t n) {return next()%n;}

/* A random row with entries at a subset of [from, columns) and its first entry at from. */
static uint32_t random_row(uint64_t p,uint32_t columns,uint32_t from,unsigned density,
        uint32_t *col,uint32_t *val) {
    uint32_t n=0;
    for(uint32_t c=from;c<columns;++c)
        if(c==from || below(100)<density) {col[n]=c;val[n]=(uint32_t)(1+below(p-1));++n;}
    return n;
}

/* Row-by-row remainder of a dense row by monic pivots given by slot/rows. */
static void reduce_dense(uint64_t p,uint32_t columns,uint64_t *d,const uint32_t *slot,
        uint32_t *const *pc,uint32_t *const *pv,const uint32_t *pn) {
    for(uint32_t k=0;k<columns;++k) {
        uint64_t a=d[k]%p;d[k]=a;
        if(!a || !slot[k]) continue;
        uint32_t s=slot[k]-1;
        for(uint32_t j=0;j<pn[s];++j) d[pc[s][j]]=(d[pc[s][j]]+p-a*pv[s][j]%p)%p;
    }
}

static unsigned long u16_pivots;
static void band_case(uint64_t p,uint32_t columns,unsigned npivots,unsigned nb,unsigned density) {
    struct sig_frame f;memset(&f,0,sizeof f);
    f.p=p;f.big=(UINT64_C(1)<<63)/p*p;f.columns=columns;f.w=p<=256?1:p<=65536?2:4;f.prime=sig_prime(p);
    f.slot=calloc(columns,4);
    uint32_t *pc[64+SIG_NARROW],*pv[64+SIG_NARROW],pn[64+SIG_NARROW];
    unsigned made=0;
    for(unsigned i=0;i<npivots;++i) {
        uint32_t lead=(uint32_t)below(columns);
        if(f.slot[lead]) continue;
        uint32_t *c=malloc(4*columns),*v=malloc(4*columns);
        uint32_t n=random_row(p,columns,lead,density,c,v);
        v[0]=1;
        if(f.w==2 && (i&1)) {
            /* u16 values, as a kept pivot of 2-byte coefficients reads them in place. */
            uint16_t *h=malloc(2*(n?n:1));
            for(uint32_t j=0;j<n;++j) h[j]=(uint16_t)v[j];
            require(sig_own(&f,c) && sig_own(&f,v) && sig_own(&f,h) && sig_pushw(&f,c,h,n,2),"allocation");
            ++u16_pivots;
        } else require(sig_own(&f,c) && sig_own(&f,v) && sig_push(&f,c,v,n),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[lead]=made;
    }
    /* Pivot tails may have entries at later pivots' leading columns; the
       remainder is unique either way, so the comparison holds for any pivots
       of distinct leading columns. */
    /* Results: 0 and 1 sig_band without and with AVX-512 (nb <= SIG_BAND),
       2, 3 and 4 sig_band16 with its scalar, AVX2 and AVX-512BW kernels
       (odd p < 2^16), 5, 6 and 7 sig_band32 with its scalar, AVX2 and
       AVX-512 kernels (other p). Index `ref` is the first computed. */
    uint32_t *bc[SIG_NARROW],*bv[SIG_NARROW],bn[SIG_NARROW],*oc[8][SIG_NARROW],*ov[8][SIG_NARROW],on[8][SIG_NARROW];
    for(unsigned b=0;b<nb;++b) {
        bc[b]=malloc(4*columns);bv[b]=malloc(4*columns);
        bn[b]=random_row(p,columns,(uint32_t)below(columns),density,bc[b],bv[b]);
        /* The packed row is canonical and unpacks to the same words. */
        uint8_t *cs=malloc(4*bn[b]),*vs=malloc(f.w*bn[b]);uint32_t *c2=malloc(4*bn[b]),*v2=malloc(4*bn[b]);
        for(uint32_t i=0;i<bn[b];++i) {sig_write(cs+4*i,4,bc[b][i]);sig_write(vs+f.w*i,f.w,bv[b][i]);}
        require(sig_canonical(&f,cs,4*bn[b],vs,f.w*bn[b],c2,v2),"canonical row rejected");
        require(!memcmp(c2,bc[b],4*bn[b]) && !memcmp(v2,bv[b],4*bn[b]),"canonical copy differs");
        if(bn[b]>1) {
            sig_write(cs,4,bc[b][1]);
            require(!sig_canonical(&f,cs,4*bn[b],vs,f.w*bn[b],NULL,NULL),"unsorted row accepted");
        }
        free(cs);free(vs);free(c2);free(v2);
        for(unsigned a=0;a<8;++a) {oc[a][b]=malloc(4*columns);ov[a][b]=malloc(4*columns);}
    }
    uint64_t work[8]={0},reductions[8]={0},subs[8]={0};
    int done[8]={0};
    int avx=sig_has_avx512(),simd=sig_narrow_simd(),wsimd=sig_wide_simd(),narrow=p<65536 && (p&1);
    if(nb<=SIG_BAND)
        for(int a=0;a<=avx;++a) {
            uint64_t *bd=sig_alloc_band((size_t)columns*SIG_BAND+SIG_BAND);
            require(bd!=NULL,"allocation");
            sig_band(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[a],ov[a],on[a],
                     &work[a],&reductions[a],&subs[a],a);
            for(size_t i=0;i<(size_t)columns*SIG_BAND+SIG_BAND;++i) require(!bd[i],"accumulator not cleared");
            free(bd);done[a]=1;
        }
    if(narrow) {
        uint32_t q=(uint32_t)p;
        for(unsigned k=0;k<4;++k) q=(uint32_t)(uint16_t)(q*(UINT32_C(0x10002)-(uint32_t)(uint16_t)(p*q)));
        require((uint16_t)(q*p)==1,"Montgomery inverse");
        uint32_t r2=(uint32_t)((UINT64_C(1)<<32)%p);
        for(int k=0;k<=simd;++k) {
            uint16_t *bd=(uint16_t *)sig_alloc_band((size_t)columns*SIG_NARROW/4+8);
            require(bd!=NULL,"allocation");
            sig_band16(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[2+k],ov[2+k],
                       on[2+k],&work[2+k],&reductions[2+k],&subs[2+k],k,q,r2);
            for(size_t i=0;i<(size_t)columns*SIG_NARROW+32;++i) require(!bd[i],"narrow accumulator not cleared");
            free(bd);done[2+k]=1;
        }
    }
    if(!narrow)
        for(int k=0;k<=wsimd;++k) {
            uint32_t *bd=(uint32_t *)sig_alloc_band((size_t)columns*SIG_WIDE/2+8);
            require(bd!=NULL,"allocation");
            sig_band32(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[5+k],ov[5+k],
                       on[5+k],&work[5+k],&reductions[5+k],&subs[5+k],k,UINT64_MAX/p);
            for(size_t i=0;i<(size_t)columns*SIG_WIDE+16;++i) require(!bd[i],"wide accumulator not cleared");
            free(bd);done[5+k]=1;
        }
    unsigned ref=0;
    while(!done[ref]) ++ref;
    for(unsigned a=ref+1;a<8;++a) {
        if(!done[a]) continue;
        require(work[a]==work[ref] && reductions[a]==reductions[ref] && subs[a]==subs[ref],"band counters differ");
        for(unsigned b=0;b<nb;++b) {
            require(on[a][b]==on[ref][b],"band row lengths differ");
            require(!memcmp(oc[a][b],oc[ref][b],4*on[a][b]) && !memcmp(ov[a][b],ov[ref][b],4*on[a][b]),
                    "band rows differ");
        }
    }
    if(nb==1) {
        /* sig_single: the same remainder and counters as a band of one row. */
        uint64_t *dr=calloc((size_t)columns+1,8),w1=0,r1=0,s1=0;uint32_t n1=0;
        uint32_t *c1=malloc(4*columns),*v1=malloc(4*columns);
        sig_single(&f,dr,bc[0],bv[0],bn[0],c1,v1,&n1,&w1,&r1,&s1);
        for(uint32_t k=0;k<=columns;++k) require(!dr[k],"single row not cleared");
        require(w1==work[ref] && r1==reductions[ref] && s1==subs[ref],"single row counters differ");
        require(n1==on[ref][0] && !memcmp(c1,oc[ref][0],4*n1) && !memcmp(v1,ov[ref][0],4*n1),
                "single row differs from band");
        free(dr);free(c1);free(v1);
    }
    /* Row-by-row model: each remainder becomes a monic pivot for the rows after
       it. Over a composite modulus a leading entry may not be a unit, where
       the band's and the model's normalizations differ; the kernels are still
       compared with each other above. */
    int prime=1;
    for(uint64_t q=2;q*q<=p;++q) if(p%q==0) prime=0;
    uint64_t *d=malloc(8*(size_t)columns);
    for(unsigned b=0;b<nb && prime;++b) {
        memset(d,0,8*(size_t)columns);
        for(uint32_t i=0;i<bn[b];++i) d[bc[b][i]]=bv[b][i];
        reduce_dense(p,columns,d,f.slot,pc,pv,pn);
        uint32_t n=0;
        for(uint32_t k=0;k<columns;++k) if(d[k]) {
            require(n<on[ref][b] && oc[ref][b][n]==k && ov[ref][b][n]==d[k],"band row differs from model");
            ++n;
        }
        require(n==on[ref][b],"band row length differs from model");
        if(!n) continue;
        uint64_t inv=sig_inverse(p,d[oc[ref][b][0]]);
        uint32_t *c=malloc(4*n),*v=malloc(4*n);
        for(uint32_t i=0;i<n;++i) {c[i]=oc[ref][b][i];v[i]=(uint32_t)(ov[ref][b][i]*inv%p);}
        require(!f.slot[c[0]],"band row leads at a pivot column");
        require(sig_own(&f,c) && sig_own(&f,v),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[c[0]]=made;
    }
    free(d);
    for(unsigned b=0;b<nb;++b) {
        free(bc[b]);free(bv[b]);
        for(unsigned a=0;a<8;++a) {free(oc[a][b]);free(ov[a][b]);}
    }
    sig_release(&f);
}

/* Whether the u32 vector a divides the u64 vector b. */
static int model_divides(uint64_t arity,const uint8_t *a,const uint8_t *b) {
    for(uint64_t i=0;i<arity;++i) if(sig_read(a+4*i,4)>sig_read(b+8*i,8)) return 0;
    return 1;
}

/* The member-by-member scan the masked scans must charge exactly: one unit
   per member visited, up to the first divisor, plus arity per mask hit. */
static uint64_t model_work(const struct sig_set *s,uint64_t arity,const uint8_t *q,unsigned w) {
    uint64_t mask=sig_divmask(arity,q,w),work=0;
    for(size_t i=0;i<s->n;++i) {
        ++work;
        uint64_t m=sig_ld64(s->m+8*i);
        if((m&mask)==m) {
            work+=arity;
            if(sig_divides(arity,s->e+4*arity*i,q,w)) break;
        }
    }
    return work;
}

/* sig_divmask against Native.Signature.divmask bit by bit: with n <= 64
   variables bit i*(64/n)+j is set when exponent i exceeds j, beyond 64 bit
   i mod 64 marks a nonzero exponent; exponents span 0, the run width and
   values near 2^32 and 2^64. */
static void divmask_case(uint64_t arity,unsigned w) {
    uint8_t *e=malloc((size_t)w*arity);
    for(unsigned t=0;t<50;++t) {
        for(uint64_t i=0;i<arity;++i) {
            unsigned kind=(unsigned)below(6);
            uint64_t x=kind<2?0:kind<4?below(70):kind==4?(w==4?UINT32_MAX-below(2):UINT64_MAX-below(2)):1;
            sig_write(e+(size_t)w*i,w,x);
        }
        uint64_t model=0;
        if(arity>64) {
            for(uint64_t i=0;i<arity;++i) if(sig_read(e+(size_t)w*i,w)) model|=(uint64_t)1<<(i%64);
        } else {
            uint64_t width=64/arity;
            for(uint64_t i=0;i<arity;++i) {
                uint64_t x=sig_read(e+(size_t)w*i,w);
                for(uint64_t j=0;j<width && j<x;++j) model|=(uint64_t)1<<(i*width+j);
            }
        }
        require(sig_divmask(arity,e,w)==model,"divmask differs from model");
    }
    free(e);
}

/* sig_lead, scalar and vector, against sig_widen and sig_divmask: words of
   width w at the end of an allocation of exactly the bytes the vector path may
   read, with random bytes after the words, so a lane that reads past them or
   past the allocation shows. */
static void lead_case(uint64_t arity,unsigned w) {
    size_t used=(size_t)w*arity,tail=4*((used+3)/4);
    uint8_t *e=malloc(tail),*want=malloc(4*arity),*got=malloc(4*arity);
    for(unsigned t=0;t<200;++t) {
        for(size_t i=0;i<tail;++i) e[i]=(uint8_t)below(256);
        for(uint64_t i=0;i<arity;++i) {
            unsigned kind=(unsigned)below(5);
            uint64_t top=w==4?UINT32_MAX:w==2?UINT16_MAX:UINT8_MAX;
            uint64_t x=kind<2?0:kind<4?below(70):top-below(2);
            sig_write(e+(size_t)w*i,w,x&top);
        }
        sig_widen(want,e,arity,w);
        uint64_t model=sig_divmask(arity,want,4);
        for(unsigned c=0;c<4;++c) {
            memset(got,0xA5,4*arity);
            uint64_t m=sig_lead(arity,arity<=64?64/arity:0,e,w,c&1,got,(c>>1)?sig_has_avx512():0);
            require(m==model && !memcmp(got,want,4*arity),"sig_lead differs from model");
        }
    }
    free(e);free(want);free(got);
}

/* The pair query of signature_install, scalar and vector, against a direct
   model: words, coprimality, the 2^32 overflow and the divisor mask. */
static void query_case(uint64_t arity) {
    uint8_t *a=malloc(4*arity),*b=malloc(4*arity),*s=malloc(4*arity),*q1=malloc(8*arity),*q2=malloc(8*arity);
    for(unsigned t=0;t<200;++t) {
        for(uint64_t v=0;v<arity;++v) {
            unsigned kind=(unsigned)below(8);
            sig_write(a+4*v,4,kind<3?0:below(kind==7?UINT32_MAX:80));
            sig_write(b+4*v,4,kind==1||kind==4?0:below(kind==6?UINT32_MAX:80));
            sig_write(s+4*v,4,kind==5?UINT32_MAX-below(3):below(90));
        }
        int coprime=1,wide=0;
        uint8_t *m=malloc(8*arity);
        for(uint64_t v=0;v<arity;++v) {
            uint64_t x=sig_read(a+4*v,4),y=sig_read(b+4*v,4),e=sig_read(s+4*v,4)+(x>y?x:y)-x;
            if(x && y) coprime=0;
            if(e>UINT32_MAX) wide=1;
            sig_write(m+8*v,8,e);
        }
        uint64_t mask=sig_divmask(arity,m,8);
        struct sig_query r1=sig_query(arity,64/arity,a,b,s,q1,0),r2=sig_query(arity,64/arity,a,b,s,q2,sig_has_avx512());
        require(r1.coprime==coprime && r2.coprime==coprime && r1.wide==wide && r2.wide==wide &&
                r1.mask==mask && r2.mask==mask && !memcmp(q1,m,8*arity) && !memcmp(q2,m,8*arity),
                "pair query differs from model");
        free(m);
    }
    free(a);free(b);free(s);free(q1);free(q2);
}

/* The masked scan over arbitrary ranges of long member arrays, mostly mask
   misses with a few hits, false hits and divisors placed anywhere, so the
   32-member runs, the blocks of eight and the scalar tail all meet hits at
   every offset: the scalar and vector scans agree with the member-by-member
   model on the result and the work. */
static void scan_case(uint64_t arity,size_t n,unsigned w) {
    int avx=sig_has_avx512();
    uint8_t *vecs=malloc(n*4*arity+4),*masks=malloc(n*8+8),*q=malloc(8*arity);
    for(uint64_t i=0;i<arity;++i) sig_write(q+(size_t)w*i,w,2+below(3));
    /* u64 queries: a word at and beyond the u32 range, 2^32-2 .. 2^32+1. */
    if(w==8 && below(2)) sig_write(q+8*below(arity),8,UINT32_MAX-1+below(4));
    uint64_t qm=sig_divmask(arity,q,w);
    for(size_t k=0;k<n;++k) {
        uint8_t *v=vecs+4*arity*k;
        unsigned kind=(unsigned)below(64);
        for(uint64_t i=0;i<arity;++i)
            sig_write(v+4*i,4,kind==0?below(3):kind==1?below(6):6+below(4));
        uint64_t m=sig_divmask(arity,v,4);
        /* kind 1 may divide or not; its mask is forced to hit either way. */
        if(kind==1) m&=qm;
        sig_write(masks+8*k,8,m);
    }
    for(unsigned t=0;t<40;++t) {
        size_t from=below(n+1),to=from+below(n+1-from);
        uint64_t work=0,hits=0;size_t found=0;
        for(size_t k=from;k<to;++k) {
            ++work;
            uint64_t m=sig_ld64(masks+8*k);
            if((m&qm)!=m) continue;
            ++hits;work+=arity;
            if(sig_divides(arity,vecs+4*arity*k,q,w)) {found=k+1;break;}
        }
        (void)hits;
        uint64_t ws=0,wv=0;
        size_t fs=sig_scan(masks,vecs,from,to,arity,q,w,qm,&ws,0);
        size_t fv=sig_scan(masks,vecs,from,to,arity,q,w,qm,&wv,avx);
        require(fs==found && fv==found && ws==work && wv==work,"ranged scan differs from model");
    }
    free(vecs);free(masks);free(q);
}

static void set_case(uint64_t arity,unsigned count,unsigned bound) {
    int avx=sig_has_avx512();
    struct sig_set s;memset(&s,0,sizeof s);
    uint8_t *model=malloc((size_t)count*4*arity),*wide=malloc(8*arity);size_t n=0;
    uint8_t *q=malloc(8*arity),*packed=malloc(4*arity);
    for(unsigned t=0;t<count;++t) {
        for(uint64_t i=0;i<arity;++i) sig_write(q+8*i,8,below(bound));
        /* Exponents at and beyond the u32 range: 2^32-2, 2^32-1, 2^32, 2^32+1. */
        if(below(8)==0) sig_write(q+8*below(arity),8,UINT32_MAX-1+below(4));
        int found=0,over=0;
        for(size_t i=0;i<n;++i) if(model_divides(arity,model+4*arity*i,q)) found=1;
        for(uint64_t i=0;i<arity;++i) {
            uint64_t x=sig_read(q+8*i,8);
            if(x>UINT32_MAX) over=1;
            sig_write(packed+4*i,4,x);
        }
        uint64_t w=0,w4=0;
        require(sig_set_find(&s,arity,q,&w)==found,"find differs from model");
        require(w==model_work(&s,arity,q,8),"find work differs from model");
        {
            /* Syzygies.findHint: a trial of member h (one unit, arity more on
               a mask hit), then the scan, which moves the hint. */
            uint64_t mq=sig_divmask(arity,q,8);
            for(size_t h=0;h<=s.n+1;h+=(s.n>8?s.n/4:1)) {
                size_t hint=h;
                uint64_t wh=0,we=0;
                int fh=sig_set_find_hint(&s,arity,q,mq,&hint,&wh,sig_has_avx512());
                int tried=0;
                if(h<s.n) {
                    ++we;
                    if(!(sig_ld64(s.m+8*h)&~mq)) {we+=arity;tried=sig_divides(arity,s.e+4*arity*h,q,8);}
                }
                size_t at=tried?0:sig_scan(s.m,s.e,0,s.n,arity,q,8,mq,&we,0);
                require(fh==found && wh==we,"find with a hint differs");
                require(hint==(at?at-1:h),"hint after find differs");
            }
        }
        {
            /* The scalar and vector scans agree with the model, work included. */
            uint64_t ws=0,wv=0,mq=sig_divmask(arity,q,8);
            size_t fs=sig_scan(s.m,s.e,0,s.n,arity,q,8,mq,&ws,0);
            size_t fv=sig_scan(s.m,s.e,0,s.n,arity,q,8,mq,&wv,avx);
            require((fs!=0)==found && fs==fv && ws==w && wv==w,"scalar and vector scans differ");
        }
        if(!over) {
            /* The u32 query of the screen agrees with the u64 one, work included. */
            uint64_t w8=0;
            require(sig_set_find_w(&s,arity,packed,4,&w4)==found && sig_set_find(&s,arity,q,&w8)==found &&
                    w4==w8,"u32 find differs from u64 find");
        }
        int inserted=sig_set_insert(&s,arity,q,&w);
        require(inserted==(found?0:over?-1:1),"insert differs from model");
        if(inserted!=1) continue;
        size_t k=0;
        for(size_t i=0;i<n;++i) {
            for(uint64_t v=0;v<arity;++v) sig_write(wide+8*v,8,sig_read(model+4*arity*i+4*v,4));
            if(!model_divides(arity,packed,wide)) {memmove(model+4*arity*k,model+4*arity*i,4*arity);++k;}
        }
        memcpy(model+4*arity*k,packed,4*arity);n=k+1;
        require(s.n==n && !memcmp(s.e,model,n*4*arity),"set members differ from model");
        for(size_t i=0;i<n;++i)
            require(sig_ld64(s.m+8*i)==sig_divmask(arity,model+4*arity*i,4),"stale mask");
    }
    free(s.oe);free(s.om);free(model);free(wide);free(q);free(packed);
}

/* sig_group16, or sig_group32 for the other p, against the rows one after
   the other: a candidate with a free leading column is installed as a monic
   pivot, otherwise skipped (mode 2) or reduced; every kernel gives the same
   rows and records; and without candidates the records add up to
   sig_band16's or sig_band32's counters. */
static void group_case(uint64_t p,uint32_t columns,unsigned npivots,unsigned nb,unsigned density,
        unsigned candidates) {
    struct sig_frame f;memset(&f,0,sizeof f);
    f.p=p;f.big=(UINT64_C(1)<<63)/p*p;f.columns=columns;f.w=p<=256?1:p<=65536?2:4;f.prime=sig_prime(p);
    f.slot=calloc(columns,4);
    const int narrow=p<65536 && (p&1);
    const uint64_t pinv=UINT64_MAX/p;
    uint32_t *pc[64+SIG_NARROW],*pv[64+SIG_NARROW],pn[64+SIG_NARROW];
    unsigned made=0;
    for(unsigned i=0;i<npivots;++i) {
        uint32_t lead=(uint32_t)below(columns);
        if(f.slot[lead]) continue;
        uint32_t *c=malloc(4*columns),*v=malloc(4*columns);
        uint32_t n=random_row(p,columns,lead,density,c,v);
        v[0]=1;
        if(f.w==2 && (i&1)) {
            /* u16 values, as a kept pivot of 2-byte coefficients reads them in place. */
            uint16_t *h=malloc(2*(n?n:1));
            for(uint32_t j=0;j<n;++j) h[j]=(uint16_t)v[j];
            require(sig_own(&f,c) && sig_own(&f,v) && sig_own(&f,h) && sig_pushw(&f,c,h,n,2),"allocation");
            ++u16_pivots;
        } else require(sig_own(&f,c) && sig_own(&f,v) && sig_push(&f,c,v,n),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[lead]=made;
    }
    uint32_t *bc[SIG_NARROW],*bv[SIG_NARROW],bn[SIG_NARROW];uint8_t cand[SIG_NARROW];
    for(unsigned b=0;b<nb;++b) {
        bc[b]=malloc(4*columns);bv[b]=malloc(4*columns);
        /* candidates often share leading columns, so some find theirs taken */
        uint32_t from=(uint32_t)below(b && below(3)==0?columns/4+1:columns);
        bn[b]=random_row(p,columns,from,density,bc[b],bv[b]);
        cand[b]=!f.slot[from] && below(100)<candidates?(uint8_t)(1+below(2)):0;
    }
    uint32_t q=(uint32_t)p;
    for(unsigned k=0;k<4;++k) q=(uint32_t)(uint16_t)(q*(UINT32_C(0x10002)-(uint32_t)(uint16_t)(p*q)));
    uint32_t r2=narrow?(uint32_t)((UINT64_C(1)<<32)%p):0;
    uint32_t *oc[3][SIG_NARROW],*ov[3][SIG_NARROW],on[3][SIG_NARROW];
    struct sig_lane ln[3][SIG_NARROW];struct sig_pivot ip[3][SIG_NARROW];
    int simd=narrow?sig_narrow_simd():sig_wide_simd();
    for(int k=0;k<=simd;++k) {
        for(unsigned b=0;b<nb;++b) {oc[k][b]=malloc(4*columns);ov[k][b]=malloc(4*columns);}
        memset(ip[k],0,sizeof ip[k]);
        if(narrow) {
            uint16_t *bd=(uint16_t *)sig_alloc_band((size_t)columns*SIG_NARROW/4+8);
            require(bd!=NULL,"allocation");
            sig_group16(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[k],ov[k],on[k],
                        k,q,r2,cand,ln[k],ip[k]);
            for(size_t i=0;i<(size_t)columns*SIG_NARROW+32;++i) require(!bd[i],"group accumulator not cleared");
            free(bd);
        } else {
            uint32_t *bd=(uint32_t *)sig_alloc_band((size_t)columns*SIG_WIDE/2+8);
            require(bd!=NULL,"allocation");
            sig_group32(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[k],ov[k],on[k],
                        k,pinv,cand,ln[k],ip[k]);
            for(size_t i=0;i<(size_t)columns*SIG_WIDE+16;++i) require(!bd[i],"wide group accumulator not cleared");
            free(bd);
        }
    }
    for(int k=1;k<=simd;++k)
        for(unsigned b=0;b<nb;++b) {
            require(!memcmp(&ln[k][b],&ln[0][b],sizeof ln[k][b]),"group records differ");
            require(on[k][b]==on[0][b] && !memcmp(oc[k][b],oc[0][b],4*on[k][b]) &&
                    !memcmp(ov[k][b],ov[0][b],4*on[k][b]),"group rows differ");
        }
    int any=0;for(unsigned b=0;b<nb;++b) any|=cand[b];
    if(!any) {
        uint32_t *c2[SIG_NARROW],*v2[SIG_NARROW],n2[SIG_NARROW];uint64_t w=0,red=0,sub=0;
        for(unsigned b=0;b<nb;++b) {c2[b]=malloc(4*columns);v2[b]=malloc(4*columns);}
        if(narrow) {
            uint16_t *bd=(uint16_t *)sig_alloc_band((size_t)columns*SIG_NARROW/4+8);
            sig_band16(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,c2,v2,n2,&w,&red,&sub,0,q,r2);
            free(bd);
        } else {
            uint32_t *bd=(uint32_t *)sig_alloc_band((size_t)columns*SIG_WIDE/2+8);
            sig_band32(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,c2,v2,n2,&w,&red,&sub,0,pinv);
            free(bd);
        }
        uint64_t from=UINT64_MAX,last=0,gw=0,gr=0,gs=0;
        for(unsigned b=0;b<nb;++b) {
            require(n2[b]==on[0][b] && !memcmp(c2[b],oc[0][b],4*n2[b]) && !memcmp(v2[b],ov[0][b],4*n2[b]),
                    "group row differs from band");
            if(bc[b][0]<from) from=bc[b][0];
            if(bc[b][bn[b]-1]>last) last=bc[b][bn[b]-1];
            if(ln[0][b].last>last) last=ln[0][b].last;
            gw+=ln[0][b].subs;gs+=ln[0][b].subs;gr+=ln[0][b].red+(uint64_t)__builtin_popcount(ln[0][b].redm);
            for(uint32_t m=ln[0][b].relm;m;m&=m-1) gw+=on[0][__builtin_ctz(m)]-1;
            free(c2[b]);free(v2[b]);
        }
        require(gw+last+1-from==w && gr==red && gs==sub,"group records differ from band counters");
    }
    int prime=1;
    for(uint64_t d=2;d*d<=p;++d) if(p%d==0) prime=0;
    uint64_t *d=malloc(8*(size_t)columns);
    for(unsigned b=0;b<nb && prime;++b) {
        const struct sig_lane *L=&ln[0][b];
        if(cand[b]) {
            int taken=f.slot[bc[b][0]]!=0;
            require(L->fate==(taken?(cand[b]==2?2:3):1),"candidate fate");
            if(L->fate==1) {
                uint64_t inv=sig_inverse(p,bv[b][0]);
                require(L->unit && ip[0][b].n==bn[b],"installed row");
                uint32_t *c=malloc(4*bn[b]),*v=malloc(4*bn[b]);
                for(uint32_t i=0;i<bn[b];++i) {
                    c[i]=bc[b][i];v[i]=(uint32_t)(bv[b][i]*inv%p);
                    require(ip[0][b].col[i]==c[i] && ((const uint32_t *)ip[0][b].val)[i]==v[i],"installed pivot");
                }
                require(sig_own(&f,c) && sig_own(&f,v),"allocation");
                pc[made]=c;pv[made]=v;pn[made]=bn[b];++made;
                f.slot[c[0]]=made;
                continue;
            }
            if(L->fate==2) {require(!on[0][b],"skipped row has a remainder");continue;}
        } else require(L->fate==0,"band row fate");
        memset(d,0,8*(size_t)columns);
        for(uint32_t i=0;i<bn[b];++i) d[bc[b][i]]=bv[b][i];
        reduce_dense(p,columns,d,f.slot,pc,pv,pn);
        uint32_t n=0;
        for(uint32_t k=0;k<columns;++k) if(d[k]) {
            require(n<on[0][b] && oc[0][b][n]==k && ov[0][b][n]==d[k],"group row differs from model");
            ++n;
        }
        require(n==on[0][b],"group row length differs from model");
        if(!n) continue;
        uint64_t inv=sig_inverse(p,d[oc[0][b][0]]);
        uint32_t *c=malloc(4*n),*v=malloc(4*n);
        for(uint32_t i=0;i<n;++i) {c[i]=oc[0][b][i];v[i]=(uint32_t)(ov[0][b][i]*inv%p);}
        require(sig_own(&f,c) && sig_own(&f,v),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[c[0]]=made;
    }
    free(d);
    for(int k=0;k<=simd;++k)
        for(unsigned b=0;b<nb;++b) {
            free(oc[k][b]);free(ov[k][b]);
            free((void *)ip[k][b].col);free((void *)ip[k][b].val);
        }
    for(unsigned b=0;b<nb;++b) {free(bc[b]);free(bv[b]);}
    sig_release(&f);
}

/* Shoup multipliers equal floor(a*2^32/p), and the lazy update keeps a cell
   in [0,2p) congruent to t - a*c, at random and extreme residues. */
static void shoup_case(uint64_t p) {
    const uint64_t pinv=UINT64_MAX/p;
    for(unsigned t=0;t<2000;++t) {
        uint64_t a=t<2?(t?p-1:1):1+below(p-1),c=t%3?below(p):p-1,cell=t%5?below(2*p):2*p-1;
        uint32_t m=sig_shoup32(a,p,pinv);
        require(m==(uint32_t)((a<<32)/p),"Shoup multiplier");
        uint32_t y=sig_lazy32((uint32_t)cell,(uint32_t)a,m,(uint32_t)c,(uint32_t)p);
        require(y<2*p && (y+p*4-(cell%p)+a*c%p)%p==0,"lazy update");
    }
}

/* The divisibility scan against a direct model: support masks, the scan in
   order, the hits up to the first divisor. Exponents are mostly small, with
   zeros, so that masks, hits and divisors all occur; arities cross 64. */
static void divisible_case(uint64_t arity,unsigned old,unsigned queries) {
    uint8_t *ld=malloc(4*arity*(old+1)),*q=malloc(4*arity);
    uint64_t *mask=malloc(8*(old+1));
    require(ld && q && mask,"divisible allocation");
    for(unsigned k=0;k<old;++k)
        for(uint64_t i=0;i<arity;++i) sig_write(ld+4*(arity*k+i),4,below(4)?below(3):0);
    for(unsigned k=0;k<old;++k) {
        uint64_t m=0;
        for(uint64_t i=0;i<arity;++i) if(sig_ld32(ld+4*(arity*k+i))) m|=(uint64_t)1<<(i%64);
        mask[k]=m;
        require(sig_support(arity,ld+4*arity*k)==m,"support mask");
    }
    for(unsigned t=0;t<queries;++t) {
        for(uint64_t i=0;i<arity;++i)
            sig_write(q+4*i,4,below(5)?below(5):(t%7?0:(uint64_t)UINT32_MAX-below(2)));
        uint64_t qm=0,hits=0,found=0;
        for(uint64_t i=0;i<arity;++i) if(sig_ld32(q+4*i)) qm|=(uint64_t)1<<(i%64);
        for(unsigned k=0;k<old && !found;++k) {
            if((mask[k]&~qm)!=0) continue;
            ++hits;
            int divides=1;
            for(uint64_t i=0;i<arity;++i)
                if(sig_ld32(ld+4*(arity*k+i))>sig_ld32(q+4*i)) {divides=0;break;}
            found=(uint64_t)divides;
        }
        require(sig_divisible_scan(arity,old,mask,ld,q)==2*hits+found,"divisible scan");
    }
    free(ld);free(q);free(mask);
}

/* sig_prime against trial division, and sig_inv against sig_inverse. */
static int trial_prime(uint64_t n) {
    if(n<2) return 0;
    for(uint64_t d=2;d*d<=n;++d) if(n%d==0) return 0;
    return 1;
}
static void inverse_cases(void) {
    for(uint64_t n=0;n<200000;++n) require(sig_prime(n)==(n>=3 && trial_prime(n)),"prime below 200000");
    /* Strong pseudoprimes to some of the bases, Carmichael numbers, prime
       squares, and the largest primes below 2^31 and 2^32. */
    const uint64_t odd[]={2047,1373653,25326001,3215031751u,1162193,10403,4294967291u,4294967279u,
                          2147483647,2147483629,2147483649u,1999999973,UINT64_C(46337)*46337,UINT64_C(46337)*46351,
                          561,41041,825265,321197185,4294967295u,4294967296u};
    for(unsigned i=0;i<sizeof odd/sizeof *odd;++i)
        require(sig_prime(odd[i])==trial_prime(odd[i]),"prime");
    for(uint64_t n=2147483648u-2000;n<2147483648u;++n) require(sig_prime(n)==trial_prime(n),"prime below 2^31");
    const uint64_t moduli[]={3,5,7,9,15,251,256,257,561,32003,65521,65535,65537,1000003,2147483629,
                             2147483646,2147483647};
    for(unsigned i=0;i<sizeof moduli/sizeof *moduli;++i) {
        uint64_t p=moduli[i];
        struct sig_frame f;memset(&f,0,sizeof f);f.p=p;f.prime=sig_prime(p);
        require(f.prime==trial_prime(p),"modulus primality");
        for(uint64_t a=0;a<2*p && a<3000;++a) require(sig_inv(&f,a)==sig_inverse(p,a),"inverse");
        for(unsigned t=0;t<3000;++t) {
            uint64_t a=below(p);
            require(sig_inv(&f,a)==sig_inverse(p,a),"inverse");
        }
    }
}

int main(void) {
    inverse_cases();
    const uint64_t wide[]={3,256,65536,65537,1000003,2147483629,2147483646,2147483647};
    for(unsigned i=0;i<sizeof wide/sizeof *wide;++i) shoup_case(wide[i]);
    const uint64_t primes[]={3,7,9,251,256,257,32003,65521,65535,65536,65537,1000003,2147483629,2147483646,2147483647};
    for(unsigned i=0;i<sizeof primes/sizeof *primes;++i) {
        unsigned rows=primes[i]<65536 && (primes[i]&1)?SIG_NARROW:SIG_WIDE;
        for(unsigned t=0;t<80;++t)
            band_case(primes[i],8+(uint32_t)below(200),(unsigned)below(64),1+(unsigned)below(t%2?SIG_BAND:rows),
                      5+(unsigned)below(80));
    }
    /* Single rows reduced by many dense pivots, so that entries take many
       pivot applications: exact accumulation over p < 2^16, the subtraction
       of big beyond. */
    const uint64_t dense[]={3,32003,65521,65535,65537,2147483647};
    for(unsigned i=0;i<sizeof dense/sizeof *dense;++i)
        for(unsigned t=0;t<20;++t) band_case(dense[i],64+(uint32_t)below(200),64,1,90);
    /* Groups of bands across candidates: UInt16 lanes over odd moduli below
       2^16, u32 lanes over the others. */
    const uint64_t odd[]={3,7,9,251,32003,32749,65521,65535,
                          256,65536,65537,1000003,2147483629,2147483646,2147483647};
    for(unsigned i=0;i<sizeof odd/sizeof *odd;++i) {
        unsigned rows=odd[i]<65536 && (odd[i]&1)?SIG_NARROW:SIG_WIDE;
        for(unsigned t=0;t<120;++t)
            group_case(odd[i],8+(uint32_t)below(160),(unsigned)below(64),1+(unsigned)below(rows),
                       5+(unsigned)below(60),t%4?40:0);
    }
    const uint64_t arities[]={1,2,3,7,8,21,63,64,65,70,200};
    for(unsigned i=0;i<sizeof arities/sizeof *arities;++i)
        for(unsigned t=0;t<8;++t) set_case(arities[i],200,2+(unsigned)below(6));
    for(unsigned i=0;i<sizeof arities/sizeof *arities;++i)
        for(unsigned t=0;t<2;++t) divmask_case(arities[i],t?8:4);
    for(uint64_t arity=1;arity<=20;++arity) {
        divmask_case(arity,4);
        for(unsigned w=1;w<=4;w*=2) lead_case(arity,w);
    }
    for(uint64_t arity=1;arity<=20;++arity) query_case(arity);
    query_case(64);query_case(65);
    for(unsigned i=0;i<sizeof arities/sizeof *arities;++i)
        for(unsigned t=0;t<8;++t) scan_case(arities[i],1+(size_t)below(700),t%2?8:4);
    for(unsigned i=0;i<sizeof arities/sizeof *arities;++i)
        for(unsigned t=0;t<8;++t) divisible_case(arities[i],(unsigned)below(120),300);
    require(u16_pivots>0,"u16 pivots exercised");
    printf("signature_selftest: ok (AVX-512 %s, narrow kernels %d, wide kernels %d, u16 pivots %lu)\n",
           sig_has_avx512()?"checked":"unavailable",sig_narrow_simd()+1,sig_wide_simd()+1,u16_pivots);
    return 0;
}
