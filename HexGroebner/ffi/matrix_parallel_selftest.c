/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Multithreaded delayed and sparse F2 frames return exactly the sequential
   frame's option, rows, labels and counters, including tight work, entry and
   byte allowances that make the parallel route restart sequentially. Link
   against the Lean runtime; build under -fsanitize=thread to check helper
   publication and under ASan/UBSan for private buffers. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include <stdatomic.h>
#include <stdint.h>
static unsigned started=0,restarts=0,packed_restarts=0;
/* Charged helper work in the current parallel frame and its leased budget, and
   the helper work of the current call against its first frame's budget. */
static uint64_t budget=0,call_budget=UINT64_MAX;
static _Atomic uint64_t spent=0,call_spent=0;
/* Set while check() runs packed F2 frames. */
static int packed_frames=0;
#define HEX_GROEBNER_PARALLEL_STARTED(b) (++started,budget=(b),atomic_store(&spent,0), \
    call_budget==UINT64_MAX?(call_budget=(b)):0)
#define HEX_GROEBNER_PARALLEL_SPENT(n) (atomic_fetch_add(&spent,(n)),atomic_fetch_add(&call_spent,(n)))
#define HEX_GROEBNER_PARALLEL_STOPPED() assert(atomic_load(&spent)<=budget)
#define HEX_GROEBNER_PARALLEL_RESTART() (++restarts,packed_restarts+=packed_frames)
/* The reference frames below disable grouping; small frames also group. */
static int group_off=0;
static _Atomic uint64_t group_updates=0,f2_jobs=0,f2_widths=0,packed_jobs=0,packed_widths=0;
#define HEX_GROEBNER_GROUP_ENABLED (!group_off)
/* Target pivots added to the known pivots of later delayed jobs. */
static _Atomic uint64_t extended=0;
static _Atomic uint64_t moved=0;
#define HEX_GROEBNER_GROUP_EXTENDED(n,m) (atomic_fetch_add(&extended,(n)),atomic_fetch_add(&moved,(m)))
#define HEX_GROEBNER_GROUP_MIN_TARGETS 2
/* The rank of every delayed head search's stopping column among the sorted
   known heads, which fixes the job's per-head charges and pivot choices. */
struct group_frame;
static void head_rank(const struct group_frame *f,uint64_t col,uint64_t rank);
#define HEX_GROEBNER_GROUP_HEAD(f,col,rank) head_rank((f),(col),(rank))
/* Every delayed job finds its slot's touched map cleared by the previous one,
   and its cells zero, p when lazy, or a multiple of p when wide. */
static _Atomic uint64_t stale_cells=0;
#define HEX_GROEBNER_GROUP_ZERO(f,g) \
    for(uint64_t zero_i=0;zero_i<(f)->columns*((f)->narrow?32:16);++zero_i) { \
        uint32_t zero_x=(f)->narrow?((const uint16_t *)(g)->acc)[zero_i]:((const uint32_t *)(g)->acc)[zero_i]; \
        assert(!zero_x || ((f)->lazy && zero_x==(f)->p) || (!(f)->narrow && zero_x%(f)->p==0)); \
        if(zero_x && !(f)->narrow) atomic_fetch_add(&stale_cells,1); \
    }
#define HEX_GROEBNER_GROUP_CLEAN(map,bytes) \
    for(uint64_t clean_i=0;clean_i<(bytes);++clean_i) assert(!(map)[clean_i])
#define HEX_GROEBNER_GROUP_BINARY(packed,words) (atomic_fetch_add(&f2_jobs,1),atomic_fetch_or(&f2_widths,(words)), \
    (packed)?(atomic_fetch_add(&packed_jobs,1),atomic_fetch_or(&packed_widths,(words))):0)
#define HEX_GROEBNER_GROUP_USED(active) atomic_fetch_add(&group_updates,(active))
/* F2 targets finished on dense free-column vectors; dense_off keeps the sparse scan. */
static int dense_off=0;
static _Atomic uint64_t dense_targets=0;
#define HEX_GROEBNER_GROUP_DENSE (!dense_off)
#define HEX_GROEBNER_GROUP_DENSE_USED() atomic_fetch_add(&dense_targets,1)
/* Remainder blocks of consecutive free columns, and dense scans past their
   leading column that visit only headed bits. */
static _Atomic uint64_t run_blocks=0,straddles=0,headed_scans=0;
#define HEX_GROEBNER_GROUP_RUN_USED(straddle) (atomic_fetch_add(&run_blocks,1),atomic_fetch_add(&straddles,(straddle)))
#define HEX_GROEBNER_GROUP_HEADED_USED() atomic_fetch_add(&headed_scans,1)
/* Sparse F2 frames without known pivots on dense support vectors. */
static uint64_t bare_frames=0;
#define HEX_GROEBNER_GROUP_BARE(nfree) (++bare_frames,assert((nfree)>0))
/* Failed F2 targets after the first lane of their job, whose restart removes
   the job's charges ahead, and those among them before its last lane. */
static _Atomic uint64_t settled=0,settled_inside=0;
#define HEX_GROEBNER_GROUP_SETTLED(lane,count) \
    (assert((lane)>0 && (lane)<(count)),atomic_fetch_add(&settled,1),atomic_fetch_add(&settled_inside,(lane)+1<(count)))
#include "matrix_eliminate.c"

static _Atomic uint64_t head_searches=0;
static void head_rank(const struct group_frame *f,uint64_t col,uint64_t rank) {
    uint64_t lo=0,hi=f->nheads;
    while(lo<hi) {uint64_t mid=(lo+hi)/2;if(f->heads[mid]<col) lo=mid+1;else hi=mid;}
    assert(rank==lo);
    atomic_fetch_add(&head_searches,1);
}

/* Ordinary scans live in the Lean matrix carrier; delayed and sparse frames never call them. */
lean_obj_res lean_hex_scan_transition(uint64_t p,b_lean_obj_arg a,b_lean_obj_arg b,
        lean_obj_arg c,b_lean_obj_arg d,b_lean_obj_arg e,b_lean_obj_arg f,uint8_t g) {
    (void)p;(void)a;(void)b;(void)c;(void)d;(void)e;(void)f;(void)g;abort();
}
lean_obj_res lean_hex_gather(uint64_t p,lean_obj_arg a,b_lean_obj_arg b,b_lean_obj_arg c,
        b_lean_obj_arg d,b_lean_obj_arg e,b_lean_obj_arg f,uint64_t g) {
    (void)p;(void)a;(void)b;(void)c;(void)d;(void)e;(void)f;(void)g;abort();
}

static uint64_t state=UINT64_C(0x9e3779b97f4a7c15);
static uint64_t next(void) {
    state^=state<<13;state^=state>>7;state^=state<<17;return state;
}

static lean_object *row(const uint32_t *cols,const uint64_t *vals,size_t n,unsigned width) {
    lean_object *cs=lean_alloc_sarray(1,n*4,n*4),*vs=lean_alloc_sarray(1,n*width,n*width);
    for(size_t i=0;i<n;++i) {
        matrix_write(lean_sarray_cptr(cs)+4*i,4,cols[i]);
        matrix_write(lean_sarray_cptr(vs)+width*i,width,vals[i]);
    }
    return matrix_row(cs,vs);
}

/* Seeded reducers with distinct heads, targets including empty rows,
   repeated targets and reducer copies, and an optional far final column.
   With empty_runs, every third run of 32 targets is empty, so whole grouped
   jobs (32 lanes below 2^16, 16 above) are skipped while later jobs wrap the
   job ring. */
static int empty_runs=0;
static void build(uint64_t p,uint64_t columns,uint64_t span,uint64_t nt,
        lean_object **reducers,lean_object **targets,lean_object **sugars) {
    unsigned width=p<=256?1:p<=65536?2:4;
    uint32_t *cols=malloc(4*(span+2));uint64_t *vals=malloc(8*(span+2));
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    uint64_t w=span<columns?span:columns;
    for(uint64_t h=0;h<w;++h) {
        if(next()%3==0) continue;
        size_t n=0;cols[n]=(uint32_t)h;vals[n++]=next()%(p-1)+1;
        for(uint64_t j=h+1;j<w;++j) if(next()%6==0) {cols[n]=(uint32_t)j;vals[n++]=next()%(p-1)+1;}
        if(h%5==0 && columns>w) {cols[n]=(uint32_t)(columns-1);vals[n++]=1;}
        rs=lean_array_push(rs,row(cols,vals,n,width));
    }
    size_t nr=lean_array_size(rs);
    for(uint64_t t=0;t<nt;++t) {
        lean_object *r;
        if(t%9==4 || (empty_runs && (t/32)%3==1)) r=row(cols,vals,0,width);
        else if(t%11==7 && t) {r=lean_array_cptr(ts)[t/2];lean_inc(r);}
        else if(t%13==5 && nr) {r=lean_array_cptr(rs)[t%nr];lean_inc(r);}
        else {
            size_t n=0;
            for(uint64_t j=0;j<w;++j) if(next()%4==0) {cols[n]=(uint32_t)j;vals[n++]=next()%(p-1)+1;}
            if(t%3==0 && columns>w) {cols[n]=(uint32_t)(columns-1);vals[n++]=1;}
            r=row(cols,vals,n,width);
        }
        ts=lean_array_push(ts,r);
    }
    for(size_t i=0;i<nr+nt;++i) ss=lean_array_push(ss,lean_box(next()%97));
    free(cols);free(vals);
    *reducers=rs;*targets=ts;*sugars=ss;
}

static lean_object *limits(uint64_t work,uint64_t bytes,uint64_t output,unsigned threads,int binary) {
    lean_object *l=lean_alloc_ctor(0,7,4);
    uint64_t v[7]={binary?1048576:1000000,binary?1052672:100000,10000000,output,bytes,work,1000000};
    for(unsigned i=0;i<7;++i) lean_ctor_set(l,i,lean_uint64_to_nat(v[i]));
    lean_ctor_set_uint8(l,7*sizeof(void*),0);
    lean_ctor_set_uint8(l,7*sizeof(void*)+1,(uint8_t)binary);
    lean_ctor_set_uint8(l,7*sizeof(void*)+2,(uint8_t)!binary);
    lean_ctor_set_uint8(l,7*sizeof(void*)+3,(uint8_t)threads);
    return l;
}

static int same_bytes(lean_object *a,lean_object *b) {
    return lean_sarray_size(a)==lean_sarray_size(b) &&
        !memcmp(lean_sarray_cptr(a),lean_sarray_cptr(b),lean_sarray_size(a));
}
static int same_row(lean_object *a,lean_object *b) {
    return same_bytes(lean_ctor_get(a,0),lean_ctor_get(b,0)) && same_bytes(lean_ctor_get(a,1),lean_ctor_get(b,1));
}
static int same_nat(lean_object *a,lean_object *b) {
    return lean_is_scalar(a) && lean_is_scalar(b) && a==b;
}
/* Option Result: rows, labels, multipliers, sugars, remainders, rank and all counters. */
static int same_result(lean_object *a,lean_object *b) {
    if(lean_is_scalar(a) || lean_is_scalar(b)) return a==b;
    lean_object *x=lean_ctor_get(a,0),*y=lean_ctor_get(b,0);
    for(unsigned i=0;i<8;++i)
        if(!same_nat(lean_ctor_get(lean_ctor_get(x,1),i),lean_ctor_get(lean_ctor_get(y,1),i))) return 0;
    lean_object *ex=lean_ctor_get(lean_ctor_get(x,0),0),*ey=lean_ctor_get(lean_ctor_get(y,0),0);
    lean_object *px=lean_ctor_get(ex,0),*py=lean_ctor_get(ey,0);
    if(!same_nat(lean_ctor_get(px,1),lean_ctor_get(py,1))) return 0;
    lean_object *rx=lean_ctor_get(px,0),*ry=lean_ctor_get(py,0);
    if(lean_array_size(rx)!=lean_array_size(ry)) return 0;
    for(size_t i=0;i<lean_array_size(rx);++i) {
        lean_object *u=lean_array_cptr(rx)[i],*v=lean_array_cptr(ry)[i];
        if(!same_row(lean_ctor_get(u,0),lean_ctor_get(v,0)) || !same_nat(lean_ctor_get(u,2),lean_ctor_get(v,2)) ||
           lean_ctor_get_uint64(u,3*sizeof(void*))!=lean_ctor_get_uint64(v,3*sizeof(void*)) ||
           lean_ctor_get_uint8(u,3*sizeof(void*)+8)!=lean_ctor_get_uint8(v,3*sizeof(void*)+8)) return 0;
    }
    lean_object *mx=lean_ctor_get(ex,1),*my=lean_ctor_get(ey,1);
    if(lean_array_size(mx)!=lean_array_size(my)) return 0;
    for(size_t i=0;i<lean_array_size(mx);++i) {
        lean_object *u=lean_array_cptr(mx)[i],*v=lean_array_cptr(my)[i];
        if(!same_row(lean_ctor_get(u,0),lean_ctor_get(v,0)) || !same_nat(lean_ctor_get(u,2),lean_ctor_get(v,2))) return 0;
    }
    return 1;
}
static uint64_t stat(lean_object *r,unsigned i) {
    return lean_unbox(lean_ctor_get(lean_ctor_get(lean_ctor_get(r,0),1),i));
}

static unsigned checked=0;
static void check(uint64_t p,uint64_t columns,uint64_t span,uint64_t nt) {
    int binary=p==2;
    packed_frames=binary && columns<=131072;
    lean_object *rs,*ts,*ss;
    build(p,columns,span,nt,&rs,&ts,&ss);
    lean_object *cs=lean_box(columns);
    for(uint8_t independent=0;independent<2;++independent) {
        lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30,1,binary);
        group_off=1;
        lean_object *reference=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        group_off=0;
        lean_dec(l);
        assert(!lean_is_scalar(reference));
        unsigned counts[]={0,2,3,4,8,16,255};
        for(unsigned k=0;k<sizeof(counts)/sizeof(counts[0]);++k) {
            l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30,counts[k],binary);
            lean_object *actual=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
            assert(same_result(actual,reference));
            lean_dec(actual);lean_dec(l);++checked;
        }
        uint64_t work=stat(reference,0),bytes=stat(reference,3),output=stat(reference,2);
        uint64_t scratch=(8-(p<=256?1:p<=65536?2:4))*columns+40*(lean_array_size(rs)+nt<columns?lean_array_size(rs)+nt:columns);
        uint64_t threads=4<nt?4:nt,ring=4*threads<nt?4*threads:nt,extra=(8*threads+4+12*ring)*columns;
        uint64_t cuts[][3]={{work,bytes+scratch,output},{work-1,bytes+scratch,output},{work/2,bytes+scratch,output},
            {work,bytes+scratch-1,output},{work,bytes+scratch,output-1}};
        for(unsigned k=0;k<5+10;++k) {
            uint64_t w=k<5?cuts[k][0]:work,b=k<5?cuts[k][1]:bytes+scratch+(k-4)*extra/8,o=k<5?cuts[k][2]:output;
            lean_object *sl=limits(w,b,o,1,binary),*pl=limits(w,b,o,4,binary);
            group_off=1;
            lean_object *x=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            group_off=0;
            lean_object *y=lean_hex_groebner_eliminate_matrix(p,pl,cs,rs,ts,ss,independent);
            lean_object *z=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            assert(same_result(x,y) && same_result(x,z));
            lean_dec(x);lean_dec(y);lean_dec(z);lean_dec(sl);lean_dec(pl);checked+=2;
        }
        /* Packed F2 work cuts inside the targets exhaust a job's lease, and
           byte allowances that admit the grouped payload but not a later
           gather beside it restart that target sequentially. */
        uint64_t words=(columns+63)/64,nr=lean_array_size(rs),capacity=nr+nt<columns?nr+nt:columns;
        uint64_t frame=(capacity+1)*words*8+16*capacity;
        if(columns>=64 && nr>=4 && nt>=64) frame+=nt*(words*8+16)+16*words*8;
        for(uint64_t k=0;binary && columns<=131072 && k<64;++k) {
            uint64_t b=bytes+frame+(k<32?k*8:(UINT64_C(1)<<(k-22)));
            lean_object *sl=limits(UINT64_C(1)<<40,b,output,1,binary);
            group_off=1;
            lean_object *x=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            group_off=0;
            lean_object *y=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            assert(same_result(x,y));
            lean_dec(x);lean_dec(y);lean_dec(sl);++checked;
        }
        for(uint64_t k=0;binary && columns<=131072 && k<1024;++k) {
            uint64_t w=k<512?work-1-5*k:work/2+(work/2)*(k-512)/512;
            lean_object *sl=limits(w,UINT64_C(1)<<34,output,1,binary);
            group_off=1;
            lean_object *x=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            group_off=0;
            lean_object *y=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,independent);
            assert(same_result(x,y));
            lean_dec(x);lean_dec(y);lean_dec(sl);++checked;
        }
        lean_dec(reference);
    }
    lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

/* A chain of reducers e_i+e_{i+1} makes every target e_0 apply all of them.
   Under allowances that run out inside the targets, helper work must stay
   within the allowance remaining when the helpers start (asserted on stop). */
static void check_chain(void) {
    const uint64_t p=3,columns=129;
    uint32_t cols[2];uint64_t vals[2]={1,1};
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    for(uint32_t h=0;h+1<columns;++h) {cols[0]=h;cols[1]=h+1;rs=lean_array_push(rs,row(cols,vals,2,1));}
    cols[0]=0;
    for(unsigned t=0;t<8;++t) ts=lean_array_push(ts,row(cols,vals,1,1));
    lean_object *cs=lean_box(columns);
    lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30,1,0);
    lean_object *reference=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,0);
    lean_dec(l);
    assert(!lean_is_scalar(reference));
    uint64_t work=stat(reference,0);
    for(uint64_t w=work>2000?work-2000:0;w<=work;w+=7) {
        lean_object *sl=limits(w,UINT64_C(1)<<34,UINT64_C(1)<<30,1,0),*pl=limits(w,UINT64_C(1)<<34,UINT64_C(1)<<30,4,0);
        group_off=1;
        lean_object *x=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,0);
        group_off=0;
        lean_object *y=lean_hex_groebner_eliminate_matrix(p,pl,cs,rs,ts,ss,0);
        lean_object *z=lean_hex_groebner_eliminate_matrix(p,sl,cs,rs,ts,ss,0);
        assert(same_result(x,y) && same_result(x,z));
        lean_dec(x);lean_dec(y);lean_dec(z);lean_dec(sl);lean_dec(pl);checked+=2;
    }
    lean_dec(reference);lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

/* A delayed frame above the former 4096-target ceiling, with chunked known
   pivots, equals the sequential frame for one and four threads. */
static void check_large(uint64_t p) {
    lean_object *rs,*ts,*ss;
    build(p,600,600,5000,&rs,&ts,&ss);
    lean_object *cs=lean_box(600);
    uint64_t before=atomic_load(&extended);
    for(uint8_t independent=0;independent<2;++independent) {
        lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<32,1,0);
        lean_object *pl=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<32,4,0);
        group_off=1;
        lean_object *x=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        group_off=0;
        lean_object *y=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        lean_object *z=lean_hex_groebner_eliminate_matrix(p,pl,cs,rs,ts,ss,independent);
        assert(!lean_is_scalar(x) && same_result(x,y) && same_result(x,z));
        lean_dec(x);lean_dec(y);lean_dec(z);lean_dec(l);lean_dec(pl);checked+=2;
    }
    assert(atomic_load(&extended)>before);
    lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

/* One reducer and 32768 singleton targets with descending heads: every target
   installs a pivot and needs no reduction, so extending every chunk would move
   each earlier target pivot again. Extensions wait for the charged work to
   cover their moves. */
static void check_singletons(uint64_t p) {
    const uint32_t n=32768;
    uint32_t col[1];uint64_t val[1]={1};
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    unsigned width=p<=256?1:p<=65536?2:4;
    col[0]=0;rs=lean_array_push(rs,row(col,val,1,width));
    for(uint32_t t=0;t<n;++t) {col[0]=n-t;ts=lean_array_push(ts,row(col,val,1,width));}
    for(uint32_t i=0;i<=n;++i) ss=lean_array_push(ss,lean_box(i%7));
    lean_object *cs=lean_box(n+1);
    lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<32,4,0);
    uint64_t before=atomic_load(&moved);
    group_off=1;
    lean_object *x=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,0);
    group_off=0;
    lean_object *y=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,0);
    assert(!lean_is_scalar(x) && same_result(x,y) && atomic_load(&moved)-before<=4*(uint64_t)n);
    lean_dec(x);lean_dec(y);lean_dec(l);lean_dec(rs);lean_dec(ts);lean_dec(ss);checked+=1;
}

/* Targets starting anywhere in a wide frame: each job's column range, and so
   the packed live-column map at the front of its touched map, moves between
   the jobs that reuse a ring slot, and lane ranges begin and end inside map
   words. Over F2 with more than 131072 columns the frame is sparse and its
   remainders are dense, so their blocks of consecutive free columns start
   inside vector words. */
static void check_offsets(uint64_t p,uint64_t frame) {
    const uint64_t columns=4000;
    int binary=p==2;
    unsigned width=p<=256?1:p<=65536?2:4;
    uint32_t cols[420];uint64_t vals[420];
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    for(uint64_t h=0;h<columns;++h) {
        if(next()%3==0) continue;
        size_t n=0;cols[n]=(uint32_t)h;vals[n++]=next()%(p-1)+1;
        for(uint64_t j=h+1;j<columns && j<h+300 && n<400;++j)
            if(next()%8==0) {cols[n]=(uint32_t)j;vals[n++]=next()%(p-1)+1;}
        rs=lean_array_push(rs,row(cols,vals,n,width));
    }
    size_t nr=lean_array_size(rs);
    for(uint64_t t=0;t<700;++t) {
        uint64_t s=next()%(columns-1);
        size_t n=0;cols[n]=(uint32_t)s;vals[n++]=next()%(p-1)+1;
        for(uint64_t j=s+1;j<columns && j<s+400;++j)
            if(next()%4==0) {cols[n]=(uint32_t)j;vals[n++]=next()%(p-1)+1;}
        ts=lean_array_push(ts,row(cols,vals,n,width));
    }
    for(size_t i=0;i<nr+700;++i) ss=lean_array_push(ss,lean_box(next()%97));
    lean_object *cs=lean_box(frame);
    for(uint8_t independent=0;independent<2;++independent) {
        lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<32,1,binary);
        lean_object *pl=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<32,4,binary);
        group_off=1;
        lean_object *x=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        group_off=0;
        lean_object *y=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        lean_object *z=lean_hex_groebner_eliminate_matrix(p,pl,cs,rs,ts,ss,independent);
        assert(!lean_is_scalar(x) && same_result(x,y) && same_result(x,z));
        lean_dec(x);lean_dec(y);lean_dec(z);lean_dec(l);lean_dec(pl);checked+=2;
    }
    lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

/* A packed F2 frame that groups, spends most of its work allowance on known
   pivots and declines at its first remainder's output charge, so the sparse
   retry runs too: the helper work of both attempts stays within the first
   attempt's allowance. */
static void check_retry(void) {
    const uint64_t columns=129;
    uint32_t cols[2];uint64_t vals[2]={1,1};
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    for(uint32_t h=0;h+1<columns;++h) {cols[0]=h;cols[1]=h+1;rs=lean_array_push(rs,row(cols,vals,2,1));}
    cols[0]=0;
    for(unsigned t=0;t<32;++t) ts=lean_array_push(ts,row(cols,vals,1,1));
    lean_object *cs=lean_box(columns);
    lean_object *l=limits(14000,UINT64_C(1)<<34,256,1,1);
    unsigned before=started;
    call_budget=UINT64_MAX;atomic_store(&call_spent,0);
    lean_object *a=lean_hex_groebner_eliminate_matrix(2,l,cs,rs,ts,ss,1);
    assert(lean_is_scalar(a) && started>=before+2 && call_budget!=UINT64_MAX &&
        atomic_load(&call_spent)<=call_budget);
    call_budget=UINT64_MAX;
    lean_dec(l);lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

/* Sparse F2 frames without reducers (group_start_bare) against the sequential
   frame: back-substitution shapes, monic pivots with distinct heads in
   decreasing head order, sparse and wide; and general targets with repeated
   heads, copies and empty rows. Every work allowance near and below the
   reference total, payload byte allowances around the dense reservation and
   output cuts restart sequentially or decline exactly as the sequential frame. */
static void check_bare(uint64_t columns,uint64_t nt,unsigned density,int echelon) {
    uint32_t *cols=malloc(4*columns);uint64_t *vals=malloc(8*columns);
    for(uint64_t j=0;j<columns;++j) vals[j]=1;
    lean_object *rs=matrix_empty(),*ts=matrix_empty(),*ss=matrix_empty();
    /* Support columns: a spread subset, so the dense map compresses. */
    uint64_t span=columns/3;
    for(uint64_t t=0;t<nt;++t) {
        size_t n=0;
        if(echelon) {
            uint64_t head=(nt-1-t)*(span/nt)+next()%(span/nt);
            cols[n++]=(uint32_t)(3*head);
            for(uint64_t j=head+1;j<span;++j) if(next()%density==0) cols[n++]=(uint32_t)(3*j);
            if(t%4==0) cols[n++]=(uint32_t)(columns-1);
        } else if(t%9==4) n=0;
        else if(t%11==7 && t) {lean_object *r=lean_array_cptr(ts)[t/2];lean_inc(r);ts=lean_array_push(ts,r);continue;}
        else {
            uint64_t s=next()%span;
            for(uint64_t j=s;j<span;++j) if(next()%density==0) cols[n++]=(uint32_t)(3*j);
            if(t%3==0) cols[n++]=(uint32_t)(columns-1);
        }
        ts=lean_array_push(ts,row(cols,vals,n,1));
    }
    for(uint64_t i=0;i<nt;++i) ss=lean_array_push(ss,lean_box(next()%97));
    lean_object *cs=lean_box(columns);
    lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30,1,1);
    group_off=1;
    lean_object *reference=lean_hex_groebner_eliminate_matrix(2,l,cs,rs,ts,ss,0);
    group_off=0;
    uint64_t before=bare_frames;
    lean_object *actual=lean_hex_groebner_eliminate_matrix(2,l,cs,rs,ts,ss,0);
    assert(!lean_is_scalar(reference) && same_result(actual,reference) && bare_frames==before+1);
    lean_dec(actual);lean_dec(l);++checked;
    uint64_t work=stat(reference,0),bytes=stat(reference,3),output=stat(reference,2);
    uint64_t scratch=7*columns+40*(nt<columns?nt:columns);
    for(uint64_t k=0;k<64;++k) {
        uint64_t w=k<32?work-k*(work/640+1):work/2+(work/2)*(k-32)/32;
        uint64_t b=k%2?UINT64_C(1)<<34:bytes+scratch+6*k*(columns/8+nt*64);
        uint64_t o=k%7==3?output-1-k:output;
        lean_object *sl=limits(w,b,o,1,1);
        group_off=1;
        lean_object *x=lean_hex_groebner_eliminate_matrix(2,sl,cs,rs,ts,ss,0);
        group_off=0;
        lean_object *y=lean_hex_groebner_eliminate_matrix(2,sl,cs,rs,ts,ss,0);
        assert(same_result(x,y));
        lean_dec(x);lean_dec(y);lean_dec(sl);++checked;
    }
    lean_dec(reference);lean_dec(rs);lean_dec(ts);lean_dec(ss);free(cols);free(vals);
}

/* A wide cell value of one of several kinds for prime p: zero, small, near
   2^32, a multiple of p, next to a multiple of p, or random. */
static uint32_t wide_cell(uint64_t p) {
    uint64_t x=next(),k=x%64,top=(UINT64_C(1)<<32)/p;
    switch((unsigned)(x>>8)%7) {
    case 0: return 0;
    case 1: return (uint32_t)k;
    case 2: return (uint32_t)(UINT32_MAX-k);
    case 3: return (uint32_t)(((x>>16)%(top+1))*p);
    case 4: {
        uint64_t v=((x>>16)%top+1)*p;
        if(k&1) return (uint32_t)(v-1-k%3);
        return (uint32_t)(v+k%3<(UINT64_C(1)<<32)?v+k%3:v-1);
    }
    case 5: return (uint32_t)((x>>16)%p);
    default: return (uint32_t)(x>>16);
    }
}

/* The wide pivot updates on cells that are any representatives: after
   subtracting a[r]*pivot every cell is congruent to the exact difference, the
   lanes with a[r] = 0 are unchanged, and the scalar, AVX2 and AVX-512
   routes store the same cells. Primes just below and above 2^30 and just
   below 2^31, where the Shoup product reaches 2p and a wrapped difference
   comes closest to wrap = 2^32 mod p. */
static unsigned update32_checks=0;
static void check_update32(void) {
    uint64_t primes[]={65537,1000003,1073741789,1073741827,2147483587,2147483629,2147483647};
    enum {COLS=40};
    uint32_t base[COLS*16] __attribute__((aligned(64))),out[3][COLS*16] __attribute__((aligned(64)));
    uint8_t touched[3][COLS],ids[4*COLS],cfs[4*COLS];
    uint32_t a[16] __attribute__((aligned(64))),m[16] __attribute__((aligned(64)));
    for(unsigned i=0;i<sizeof(primes)/sizeof(primes[0]);++i) {
        uint64_t p=primes[i],pinv=UINT64_MAX/p;
        uint32_t wrap=(uint32_t)((UINT64_C(1)<<32)%p);
        for(unsigned round=0;round<3000;++round) {
            /* A pivot over distinct increasing columns; entry 0 is its head. */
            uint64_t size=1;
            for(uint32_t col=(uint32_t)(next()%3);col<COLS && size<COLS;col+=1+(uint32_t)(next()%3)) {
                uint32_t c=(uint32_t)(next()%4==0?(next()&1?p-1:1):next()%p);
                for(unsigned b=0;b<4;++b) {ids[4*size+b]=(uint8_t)(col>>(8*b));cfs[4*size+b]=(uint8_t)(c>>(8*b));}
                ++size;
            }
            for(unsigned b=0;b<4;++b) {ids[b]=0;cfs[b]=0;}
            group_pivot pv={ids,cfs,size};
            for(unsigned r=0;r<16;++r) {
                uint64_t x=next();
                a[r]=(uint32_t)(x%5==0?0:x%5==1?p-1:(x>>8)%p);
                m[r]=a[r]?group_shoup(a[r],p,pinv):0;
            }
            for(unsigned k=0;k<COLS*16;++k) base[k]=wide_cell(p);
            unsigned routes=1;
            for(unsigned v=0;v<3;++v) {memcpy(out[v],base,sizeof(base));memset(touched[v],0,COLS);}
            group_update_scalar(out[0],touched[0],pv,a,m,(uint32_t)p,wrap,4);
#if HEX_GROEBNER_AVX2
            if(hex_avx2_available()) {group_update_avx2(out[1],touched[1],pv,a,m,(uint32_t)p,wrap,4);routes|=2;}
#endif
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
            if(delayed_avx512_available()) {group_update_avx512(out[2],touched[2],pv,a,m,(uint32_t)p,wrap,4);routes|=4;}
#endif
            for(unsigned v=1;v<3;++v) if(routes>>v&1) {
                assert(!memcmp(out[v],out[0],sizeof(base)));
                assert(!memcmp(touched[v],touched[0],COLS));
            }
            /* The calling thread reads the updated cells as their residues. */
            group_frame f;memset(&f,0,sizeof(f));
            f.p=p;f.pinv=pinv;f.wrap=wrap;
            group_job g;memset(&g,0,sizeof(g));
            g.acc=out[0];
            for(uint32_t col=0;col<COLS;++col) {
                uint32_t c=0;int hit=0;
                for(uint64_t j=1;j<size;++j) if(group_column(ids,j)==col) {c=group_cf(cfs,j,4);hit=1;}
                assert(touched[0][col]==hit);
                for(unsigned r=0;r<16;++r) {
                    uint32_t t=base[col*16+r],y=out[0][col*16+r];
                    if(!a[r] || !hit) {assert(y==t);continue;}
                    uint64_t want=((uint64_t)t%p+p-(uint64_t)a[r]*c%p)%p;
                    assert(y%p==want && group_residue(y,p,pinv)==want && group_get(&f,&g,col,r)==want);
                }
            }
            ++update32_checks;
        }
    }
}

/* The lazy 16-bit pivot updates on cells in [0,2p): after subtracting
   a[r]*pivot every cell is again in [0,2p) and congruent to the exact
   difference, and the lanes with a[r] = 0 are unchanged. Primes on both
   sides of 2^14, where a wrapped difference and an unwrapped one first
   share values, and just below 2^15, where 2p comes closest to 2^16. */
static unsigned update16_checks=0;
static void check_update16(void) {
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    if(!group_avx512bw_available()) return;
    uint32_t primes[]={3,251,16381,16411,32003,32749};
    enum {COLS=40};
    uint16_t base[COLS*32] __attribute__((aligned(64))),out[COLS*32] __attribute__((aligned(64)));
    uint8_t touched[COLS],ids[4*COLS],cfs[4*COLS];
    uint16_t a[32] __attribute__((aligned(64))),m[32] __attribute__((aligned(64)));
    for(unsigned i=0;i<sizeof(primes)/sizeof(primes[0]);++i) {
        uint32_t p=primes[i];
        for(unsigned round=0;round<3000;++round) {
            unsigned width=round&1?2:1;
            if(width==1 && p>255) width=2;
            uint64_t size=1;
            for(uint32_t col=(uint32_t)(next()%3);col<COLS && size<COLS;col+=1+(uint32_t)(next()%3)) {
                uint32_t c=(uint32_t)(next()%4==0?(next()&1?p-1:1):next()%p);
                for(unsigned b=0;b<4;++b) ids[4*size+b]=(uint8_t)(col>>(8*b));
                for(unsigned b=0;b<width;++b) cfs[width*size+b]=(uint8_t)(c>>(8*b));
                ++size;
            }
            for(unsigned b=0;b<4;++b) {ids[b]=0;cfs[b]=0;}
            group_pivot pv={ids,cfs,size};
            for(unsigned r=0;r<32;++r) {
                uint64_t x=next();
                a[r]=(uint16_t)(x%5==0?0:x%5==1?p-1:(x>>8)%p);
                m[r]=(uint16_t)(((uint32_t)a[r]<<16)/p);
            }
            for(unsigned k=0;k<COLS*32;++k) {
                uint64_t x=next();
                base[k]=(uint16_t)(x%4==0?0:x%4==1?2*p-1-(x>>8)%2:(x>>8)%(2*p));
            }
            memcpy(out,base,sizeof(base));memset(touched,0,COLS);
            group_update16_lazy(out,touched,pv,a,m,p,width);
            for(uint32_t col=0;col<COLS;++col) {
                uint32_t c=0;int hit=0;
                for(uint64_t j=1;j<size;++j) if(group_column(ids,j)==col) {c=group_cf(cfs,j,width);hit=1;}
                assert(touched[col]==hit);
                for(unsigned r=0;r<32;++r) {
                    uint32_t t=base[col*32+r],y=out[col*32+r];
                    if(!a[r] || !hit) {assert(y==t);continue;}
                    assert(y<2*p && y%p==(t%p+p-a[r]*c%p)%p);
                }
            }
            ++update16_checks;
        }
    }
#endif
}

/* Wide head multipliers against the scalar Shoup multipliers, at the
   residues nearest 0, p/2 and p and at random ones, for small and large p,
   and on cells that are other representatives of those residues. */
static void check_head32(void) {
#if HEX_GROEBNER_AVX2 && !defined(HEX_GROEBNER_NO_AVX512)
    if(!delayed_avx512_available()) return;
    uint64_t primes[]={65537,65539,1000003,1073741827,2147483587,2147483629,2147483647};
    unsigned low=0,high=0;
    uint32_t cell[16] __attribute__((aligned(64))),a[16] __attribute__((aligned(64))),m[16] __attribute__((aligned(64)));
    for(unsigned i=0;i<sizeof(primes)/sizeof(primes[0]);++i) {
        group_frame f;memset(&f,0,sizeof(f));
        f.p=primes[i];f.pinv=UINT64_MAX/f.p;f.scale=4294967296.0/(double)f.p;
        /* 2^-32 mod p, by Fermat. */
        uint64_t inverse=1,base=(UINT64_C(1)<<32)%f.p;
        for(uint64_t e=f.p-2;e;e>>=1,base=base*base%f.p) if(e&1) inverse=inverse*base%f.p;
        for(unsigned round=0;round<20000;++round) {
            for(unsigned r=0;r<16;++r) {
                uint64_t x=next(),k=x%64;
                unsigned kind=(unsigned)(x>>8)%7;
                /* a*2^32 = +-(k+1) mod p: the double product lies within
                   (k+1)/p of an integer, where its truncation can be off by one. */
                uint64_t near=(k+1)*inverse%f.p;
                cell[r]=(uint32_t)(kind==0?0:kind==1?k%f.p:kind==2?f.p-1-k%f.p:kind==3?(f.p/2+k)%f.p:
                    kind==4?near:kind==5?f.p-near:(x>>16)%f.p);
                /* Every other round, another representative below 2^32. */
                if(round&1) {
                    uint64_t top=((UINT64_C(1)<<32)-1-cell[r])/f.p;
                    cell[r]=r==0?(uint32_t)(top*f.p+cell[r]):(uint32_t)(((x>>40)%(top+1))*f.p+cell[r]);
                }
            }
            uint32_t want=0,stored[16];
            memcpy(stored,cell,sizeof(stored));
            uint32_t in[16];
            for(unsigned r=0;r<16;++r) {in[r]=(uint32_t)(stored[r]%f.p);want|=(uint32_t)(in[r]!=0)<<r;}
            uint32_t nz=group_head32(&f,cell,a,m);
            assert(nz==want);
            /* The cell is cleared even when every residue is zero. */
            for(unsigned r=0;r<16;++r) assert(cell[r]==0);
            if(!nz) continue;
            for(unsigned r=0;r<16;++r) {
                /* How often the truncation needed each correction. */
                if(in[r]) {
                    double t=(double)in[r]*f.scale;
                    uint64_t q=(uint64_t)t,exact=((uint64_t)in[r]<<32)/f.p;
                    low+=q<exact;high+=q>exact;
                }
                assert(cell[r]==0 && a[r]==in[r]);
                assert(m[r]==group_shoup(in[r],f.p,f.pinv));
                assert(m[r]==(uint32_t)(((uint64_t)in[r]<<32)/f.p));
            }
        }
    }
    assert(low && high);
#endif
}

int main(void) {
    lean_initialize_runtime_module();
    check_head32();
    check_update32();
    uint64_t primes[]={3,251,257,65521,65537,1073741789,1073741827,2147483629,2147483647};
    uint64_t shapes[][2]={{1,9},{40,7},{97,9},{150,40},{301,100},{600,300}};
    for(unsigned i=0;i<sizeof(primes)/sizeof(primes[0]);++i)
        for(unsigned j=0;j<sizeof(shapes)/sizeof(shapes[0]);++j)
            check(primes[i],shapes[j][0],400,shapes[j][1]);
    /* Sparse F2 frames: one-word to eight-word jobs, several jobs per frame,
       with dense free-column remainders and with the sparse scan. */
    uint64_t f2[][2]={{150,9},{150,64},{200,130},{200,520}};
    for(unsigned j=0;j<sizeof(f2)/sizeof(f2[0]);++j) check(2,131073,f2[j][0],f2[j][1]);
    dense_off=1;
    check(2,131073,200,130);
    dense_off=0;
    assert(atomic_load(&dense_targets) && atomic_load(&run_blocks) && atomic_load(&headed_scans));
    uint64_t packed[][2]={{97,40},{301,100},{700,220},{600,300},{1031,600}};
    for(unsigned j=0;j<sizeof(packed)/sizeof(packed[0]);++j) check(2,packed[j][0],400,packed[j][1]);
    empty_runs=1;
    check(65521,150,400,400);
    check(2147483647,301,400,1000);
    empty_runs=0;
    packed_frames=0;
    check_large(65521);
    check_large(2147483647);
    check_singletons(65521);
    check_offsets(251,4000);
    check_offsets(65521,4000);
    check_offsets(2147483647,4000);
    uint64_t runs=atomic_load(&straddles);
    check_offsets(2,131073);
    assert(atomic_load(&straddles)>runs);
    check_chain();
    check_retry();
    check_bare(131075,300,5,1);
    check_bare(131075,300,400,1);
    check_bare(140001,64,3,1);
    check_bare(131075,257,6,0);
    check_bare(140001,40,50,0);
    assert(bare_frames>=5);
    assert(started && restarts && atomic_load(&group_updates) && atomic_load(&head_searches) && atomic_load(&f2_widths)==15 &&
        atomic_load(&packed_widths)==15 && packed_restarts && atomic_load(&settled_inside));
    check_update16();
    printf("lazy 16-bit updates: %u checks\n",update16_checks);
    printf("wide updates: %u checks, %llu wide job cells starting at a nonzero multiple of p\n",update32_checks,
        (unsigned long long)atomic_load(&stale_cells));
    printf("parallel matrix frames: %u comparisons, %u parallel starts, %u sequential restarts (%u packed), %llu grouped lane updates, %llu F2 jobs (%llu packed), %llu dense F2 targets, %llu settled F2 restarts\n",
        checked,started,restarts,packed_restarts,(unsigned long long)atomic_load(&group_updates),
        (unsigned long long)atomic_load(&f2_jobs),(unsigned long long)atomic_load(&packed_jobs),
        (unsigned long long)atomic_load(&dense_targets),(unsigned long long)atomic_load(&settled));
    return 0;
}
