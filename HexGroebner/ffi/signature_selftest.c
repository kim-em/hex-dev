/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#define HEX_GROEBNER_NO_LEAN
#define HEX_GROEBNER_SIGNATURE_SELFTEST
#include "signature.h"
#include <stdio.h>

/* Compares sig_band, with and without AVX-512, and sig_single with row-by-row reduction of
   the band rows by the pivots and by the remainders of earlier band rows, and
   the masked syzygy sets with a linear model without masks. */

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

static void band_case(uint64_t p,uint32_t columns,unsigned npivots,unsigned nb,unsigned density) {
    struct sig_frame f;memset(&f,0,sizeof f);
    f.p=p;f.big=(UINT64_C(1)<<63)/p*p;f.columns=columns;f.w=p<=256?1:p<=65536?2:4;
    f.slot=calloc(columns,4);
    uint32_t *pc[64+SIG_BAND],*pv[64+SIG_BAND],pn[64+SIG_BAND];
    unsigned made=0;
    for(unsigned i=0;i<npivots;++i) {
        uint32_t lead=(uint32_t)below(columns);
        if(f.slot[lead]) continue;
        uint32_t *c=malloc(4*columns),*v=malloc(4*columns);
        uint32_t n=random_row(p,columns,lead,density,c,v);
        v[0]=1;
        require(sig_own(&f,c) && sig_own(&f,v) && sig_push(&f,c,v,n),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[lead]=made;
    }
    /* Pivot tails may have entries at later pivots' leading columns; the
       remainder is unique either way, so the comparison holds for any pivots
       of distinct leading columns. */
    uint32_t *bc[SIG_BAND],*bv[SIG_BAND],bn[SIG_BAND],*oc[2][SIG_BAND],*ov[2][SIG_BAND],on[2][SIG_BAND];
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
        for(unsigned a=0;a<2;++a) {oc[a][b]=malloc(4*columns);ov[a][b]=malloc(4*columns);}
    }
    uint64_t work[2]={0,0},reductions[2]={0,0},subs[2]={0,0};
    int avx=sig_has_avx512();
    for(int a=0;a<=avx;++a) {
        uint64_t *bd=sig_alloc_band((size_t)columns*SIG_BAND+SIG_BAND);
        require(bd!=NULL,"allocation");
        sig_band(&f,bd,(const sig_u32 *const *)bc,(const sig_u32 *const *)bv,bn,nb,oc[a],ov[a],on[a],
                 &work[a],&reductions[a],&subs[a],a);
        for(size_t i=0;i<(size_t)columns*SIG_BAND+SIG_BAND;++i) require(!bd[i],"accumulator not cleared");
        free(bd);
    }
    if(avx) {
        require(work[0]==work[1] && reductions[0]==reductions[1] && subs[0]==subs[1],"AVX-512 counters differ");
        for(unsigned b=0;b<nb;++b) {
            require(on[0][b]==on[1][b],"AVX-512 row lengths differ");
            require(!memcmp(oc[0][b],oc[1][b],4*on[0][b]) && !memcmp(ov[0][b],ov[1][b],4*on[0][b]),
                    "AVX-512 rows differ");
        }
    }
    if(nb==1) {
        /* sig_single: the same remainder and counters as a band of one row. */
        uint64_t *dr=calloc((size_t)columns+1,8),w1=0,r1=0,s1=0;uint32_t n1=0;
        uint32_t *c1=malloc(4*columns),*v1=malloc(4*columns);
        sig_single(&f,dr,bc[0],bv[0],bn[0],c1,v1,&n1,&w1,&r1,&s1);
        for(uint32_t k=0;k<=columns;++k) require(!dr[k],"single row not cleared");
        require(w1==work[0] && r1==reductions[0] && s1==subs[0],"single row counters differ");
        require(n1==on[0][0] && !memcmp(c1,oc[0][0],4*n1) && !memcmp(v1,ov[0][0],4*n1),
                "single row differs from band");
        free(dr);free(c1);free(v1);
    }
    /* Row-by-row model: each remainder becomes a monic pivot for the rows after it. */
    uint64_t *d=malloc(8*(size_t)columns);
    for(unsigned b=0;b<nb;++b) {
        memset(d,0,8*(size_t)columns);
        for(uint32_t i=0;i<bn[b];++i) d[bc[b][i]]=bv[b][i];
        reduce_dense(p,columns,d,f.slot,pc,pv,pn);
        uint32_t n=0;
        for(uint32_t k=0;k<columns;++k) if(d[k]) {
            require(n<on[0][b] && oc[0][b][n]==k && ov[0][b][n]==d[k],"band row differs from model");
            ++n;
        }
        require(n==on[0][b],"band row length differs from model");
        if(!n) continue;
        uint64_t inv=sig_inverse(p,d[oc[0][b][0]]);
        uint32_t *c=malloc(4*n),*v=malloc(4*n);
        for(uint32_t i=0;i<n;++i) {c[i]=oc[0][b][i];v[i]=(uint32_t)(ov[0][b][i]*inv%p);}
        require(!f.slot[c[0]],"band row leads at a pivot column");
        require(sig_own(&f,c) && sig_own(&f,v),"allocation");
        pc[made]=c;pv[made]=v;pn[made]=n;++made;
        f.slot[c[0]]=made;
    }
    free(d);
    for(unsigned b=0;b<nb;++b) {
        free(bc[b]);free(bv[b]);
        for(unsigned a=0;a<2;++a) {free(oc[a][b]);free(ov[a][b]);}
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

int main(void) {
    const uint64_t primes[]={3,7,251,257,32003,65521,65537,2147483647};
    for(unsigned i=0;i<sizeof primes/sizeof *primes;++i)
        for(unsigned t=0;t<40;++t)
            band_case(primes[i],8+(uint32_t)below(200),(unsigned)below(64),1+(unsigned)below(SIG_BAND),
                      5+(unsigned)below(80));
    const uint64_t arities[]={1,2,3,7,8,21,63,64,65,70,200};
    for(unsigned i=0;i<sizeof arities/sizeof *arities;++i)
        for(unsigned t=0;t<8;++t) set_case(arities[i],200,2+(unsigned)below(6));
    printf("signature_selftest: ok (AVX-512 %s)\n",sig_has_avx512()?"checked":"unavailable");
    return 0;
}
