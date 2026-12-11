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
static unsigned started=0,restarts=0;
/* Charged helper work in the current parallel frame and its leased budget. */
static uint64_t budget=0;
static _Atomic uint64_t spent=0;
#define HEX_GROEBNER_PARALLEL_STARTED(b) (++started,budget=(b),atomic_store(&spent,0))
#define HEX_GROEBNER_PARALLEL_SPENT(n) atomic_fetch_add(&spent,(n))
#define HEX_GROEBNER_PARALLEL_STOPPED() assert(atomic_load(&spent)<=budget)
#define HEX_GROEBNER_PARALLEL_RESTART() (++restarts)
/* The reference frames below disable grouping; small frames also group. */
static int group_off=0;
static _Atomic uint64_t group_updates=0;
#define HEX_GROEBNER_GROUP_ENABLED (!group_off)
#define HEX_GROEBNER_GROUP_MIN_TARGETS 2
#define HEX_GROEBNER_GROUP_USED(active) atomic_fetch_add(&group_updates,(active))
#include "matrix_eliminate.c"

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
   With empty_runs, every third run of sixteen targets is empty, so whole
   grouped jobs are skipped while later jobs wrap the job ring. */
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
        if(t%9==4 || (empty_runs && (t/16)%3==1)) r=row(cols,vals,0,width);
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

/* Saved frame states: cursors, status, pivots, remainders, rank and counters. */
static int same_frame(lean_object *a,lean_object *b) {
    lean_object *x=lean_ctor_get(a,1),*y=lean_ctor_get(b,1);
    if(lean_ctor_get_uint8(x,7*sizeof(void*))!=lean_ctor_get_uint8(y,7*sizeof(void*)) ||
       !same_nat(lean_ctor_get(x,0),lean_ctor_get(y,0)) || !same_nat(lean_ctor_get(x,4),lean_ctor_get(y,4)) ||
       !same_nat(lean_ctor_get(x,6),lean_ctor_get(y,6)) ||
       !same_bytes(lean_ctor_get(x,1),lean_ctor_get(y,1))) return 0;
    for(unsigned i=0;i<8;++i)
        if(!same_nat(lean_ctor_get(lean_ctor_get(x,5),i),lean_ctor_get(lean_ctor_get(y,5),i))) return 0;
    lean_object *px=lean_ctor_get(x,2),*py=lean_ctor_get(y,2);
    if(lean_array_size(px)!=lean_array_size(py)) return 0;
    for(size_t i=0;i<lean_array_size(px);++i)
        if(!same_row(lean_ctor_get(lean_array_cptr(px)[i],0),lean_ctor_get(lean_array_cptr(py)[i],0))) return 0;
    lean_object *rx=lean_ctor_get(x,3),*ry=lean_ctor_get(y,3);
    if(lean_array_size(rx)!=lean_array_size(ry)) return 0;
    for(size_t i=0;i<lean_array_size(rx);++i)
        if(!same_row(lean_ctor_get(lean_array_cptr(rx)[i],0),lean_ctor_get(lean_array_cptr(ry)[i],0))) return 0;
    return 1;
}
static lean_object *frame_open(uint64_t p,lean_object *l,lean_object *cs,lean_object *rs,
        lean_object *ts,lean_object *ss,uint8_t independent) {
    lean_inc(l);lean_inc(cs);lean_inc(rs);lean_inc(ts);lean_inc(ss);
    return lean_hex_groebner_frame_start(p,l,cs,rs,ts,ss,independent);
}
static uint8_t frame_status(lean_object *f) {
    return lean_ctor_get_uint8(lean_ctor_get(f,1),7*sizeof(void*));
}

/* Run a frame to completion in slices. Every other call resumes a shared
   frame, which must be left unchanged and must continue exactly like the
   exclusive one; the result must equal the whole-frame call's. */
static unsigned frame_calls=0;
static void frame_run(uint64_t p,lean_object *l,lean_object *cs,lean_object *rs,lean_object *ts,
        lean_object *ss,uint8_t independent,uint64_t slice,lean_object *whole) {
    lean_object *f=frame_open(p,l,cs,rs,ts,ss,independent),*s=lean_uint64_to_nat(slice);
    unsigned k=0;
    while(frame_status(f)==FRAME_RUNNING) {
        if(++k%2) {
            lean_inc(f);
            lean_object *a=lean_hex_groebner_frame_resume(f,s);
            lean_inc(f);
            lean_object *b=lean_hex_groebner_frame_resume(f,s);
            assert(same_frame(a,b) && frame_status(f)==FRAME_RUNNING);
            lean_dec(b);lean_dec(f);f=a;
        } else f=lean_hex_groebner_frame_resume(f,s);
        ++frame_calls;
    }
    lean_object *r=lean_hex_groebner_frame_result(f);
    assert(same_result(r,whole));
    lean_dec(r);lean_dec(f);lean_dec(s);++checked;
}

static void check_frames(uint64_t p,uint64_t columns,uint64_t span,uint64_t nt) {
    lean_object *rs,*ts,*ss;
    build(p,columns,span,nt,&rs,&ts,&ss);
    lean_object *cs=lean_box(columns);
    uint64_t slices[]={0,1,37,1000,UINT64_MAX};
    for(uint8_t independent=0;independent<2;++independent) {
        lean_object *l=limits(UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30,1,0);
        lean_object *reference=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
        lean_dec(l);
        assert(!lean_is_scalar(reference));
        uint64_t work=stat(reference,0),bytes=stat(reference,3),output=stat(reference,2);
        uint64_t scratch=(8-(p<=256?1:p<=65536?2:4))*columns+40*(lean_array_size(rs)+nt<columns?lean_array_size(rs)+nt:columns);
        lean_dec(reference);
        uint64_t cuts[][3]={{UINT64_C(1)<<40,UINT64_C(1)<<34,UINT64_C(1)<<30},{work,bytes+scratch,output},
            {work-1,bytes+scratch,output},{work/2,bytes+scratch,output},
            {work,bytes+scratch-1,output},{work,bytes+scratch,output-1}};
        unsigned counts[]={1,4};
        for(unsigned c=0;c<6;++c) for(unsigned t=0;t<2;++t) {
            l=limits(cuts[c][0],cuts[c][1],cuts[c][2],counts[t],0);
            lean_object *whole=lean_hex_groebner_eliminate_matrix(p,l,cs,rs,ts,ss,independent);
            for(unsigned k=0;k<sizeof(slices)/sizeof(slices[0]);++k)
                frame_run(p,l,cs,rs,ts,ss,independent,slices[k],whole);
            lean_dec(whole);lean_dec(l);
        }
    }
    lean_dec(rs);lean_dec(ts);lean_dec(ss);
}

int main(void) {
    lean_initialize_runtime_module();
    uint64_t frame_primes[]={3,65521,2147483647};
    uint64_t frame_shapes[][2]={{1,9},{97,40},{301,100}};
    for(unsigned i=0;i<3;++i)
        for(unsigned j=0;j<3;++j)
            check_frames(frame_primes[i],frame_shapes[j][0],400,frame_shapes[j][1]);
    empty_runs=1;
    check_frames(65521,150,400,400);
    empty_runs=0;
    assert(frame_calls>1000);
    uint64_t primes[]={3,251,257,65521,65537,2147483647};
    uint64_t shapes[][2]={{1,9},{40,7},{97,9},{150,40},{301,100},{600,300}};
    for(unsigned i=0;i<sizeof(primes)/sizeof(primes[0]);++i)
        for(unsigned j=0;j<sizeof(shapes)/sizeof(shapes[0]);++j)
            check(primes[i],shapes[j][0],400,shapes[j][1]);
    check(2,131073,150,9);
    check(2,131073,150,64);
    empty_runs=1;
    check(65521,150,400,400);
    check(2147483647,301,400,1000);
    empty_runs=0;
    check_chain();
    assert(started && restarts && atomic_load(&group_updates));
    printf("parallel matrix frames: %u comparisons, %u resumed calls, %u parallel starts, %u sequential restarts, %llu grouped lane updates\n",
        checked,frame_calls,started,restarts,(unsigned long long)atomic_load(&group_updates));
    return 0;
}
