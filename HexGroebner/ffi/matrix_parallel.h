/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_PARALLEL_H
#define HEX_GROEBNER_PARALLEL_H

/* Multithreaded target reduction for delayed prime-field and sparse F2 frames.

   Every target row from `base` is first reduced, independently and in
   parallel, by the known pivots alone: those installed before the first target
   of the current native call (the reducer pivots in a whole-frame call, and
   also earlier target pivots when a resumed frame starts at target `base`).
   The main thread then visits the targets in their input order and finishes
   each one with the ordinary sequential scan, which can now only apply pivots
   installed by earlier targets of the call, followed by the ordinary
   gather/installation.

   Results and counters equal the sequential frame exactly:
   - Pivots have distinct leading columns and are monic, so a row reduced to
     zero at every pivot column is unique. Target pivots installed during the
     call are themselves zero at every known pivot column, so finishing the partially reduced row with the
     earlier target pivots yields that same remainder, the same leading column
     and the same set of applied pivots (hence the same reductions and sugar).
   - The scan charges blocks from its first column through its final active
     column, which is `last+1-first` however the blocks fall; pivot updates
     charge their sizes. The main thread charges both totals for each target
     before its gather/installation, so every installation, optional dense
     preparation and later target observes the sequential counters.
   - Every charge is a monotone increment against a fixed cap. Any failure in
     the parallel route restores the counters from before the current target,
     stops the helpers and redoes that target sequentially, so declines and
     their counters are exactly the sequential frame's.
   - Each helper reduction runs under a lease, a share of one budget equal to
     the work allowance remaining when the helpers start; unused work is
     returned. A reduction that outgrows its lease publishes a failed slot and
     the calling thread restarts that target sequentially, as above. A helper's
     charge for a target is at most the sequential scan charge for it, so this
     costs speed only under allowances near the frame's total, and speculative
     helper work in one native call never exceeds the allowance remaining
     when that call starts, even when the frame declines. A resumable frame
     (Frame.resume) joins its helpers when it pauses and discards the at most
     `ring` remainders reduced beyond its cursor; the next call reduces them
     again under its own budget. Counters never include speculative work.

   Thread count is an execution parameter only. Helpers never allocate or
   reference-count Lean objects: they read borrowed immutable target rows,
   immutable known-pivot descriptors and a private copy of the known slots,
   and write their own accumulators (allocated by the main thread) and
   malloc'd remainder slots. Publication uses release/acquire atomics.
   The private payload (one UInt64 accumulator per thread, the slot copy and
   the ring of remainder slots) is reserved against the packed-byte allowance
   in addition to the existing frame scratch; when it does not fit, the frame
   runs sequentially. Helpers reduce at most `ring` targets ahead of the main
   thread, so speculative unreported work after a failure is bounded by the
   reference work of that many targets and by the leased budget. */

#if !defined(_WIN32) && !defined(HEX_GROEBNER_NO_THREADS)
#define HEX_GROEBNER_PARALLEL 1
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdlib.h>

#ifndef HEX_GROEBNER_PARALLEL_STARTED
#define HEX_GROEBNER_PARALLEL_STARTED(budget) ((void)(budget))
#endif
#ifndef HEX_GROEBNER_PARALLEL_SPENT
#define HEX_GROEBNER_PARALLEL_SPENT(work) ((void)(work))
#endif
#ifndef HEX_GROEBNER_PARALLEL_STOPPED
#define HEX_GROEBNER_PARALLEL_STOPPED() ((void)0)
#endif
#ifndef HEX_GROEBNER_PARALLEL_RESTART
#define HEX_GROEBNER_PARALLEL_RESTART() ((void)0)
#endif
#ifndef HEX_GROEBNER_PARALLEL_MIN_TARGETS
#define HEX_GROEBNER_PARALLEL_MIN_TARGETS 8
#endif

typedef struct {
    uint32_t *columns;
    uint64_t *values;
    uint64_t size,lead,last,sugar,reductions,updates;
    int failed;
    _Atomic uint64_t ready;
} parallel_slot;

typedef struct parallel_frame parallel_frame;
typedef struct {
    parallel_frame *frame;
    matrix_context ctx;
    pthread_t thread;
    int started;
} parallel_worker;

struct parallel_frame {
    b_lean_obj_arg targets,sugars;
    uint64_t nr,nt,ns,ring,bytes;
    unsigned count;
    int started;
    lean_object *known;
    parallel_slot *slots;
    parallel_worker *workers;
    _Atomic uint64_t next,done,budget;
    _Atomic int stop;
};

static void parallel_pause(unsigned *spins) {
    if(++*spins<64) {
#if defined(__x86_64__) || defined(__i386__)
        __builtin_ia32_pause();
#endif
    } else {*spins=0;sched_yield();}
}

/* Take a share of the remaining helper budget; zero when it is exhausted. */
static uint64_t parallel_lease(parallel_frame *f) {
    uint64_t b=atomic_load_explicit(&f->budget,memory_order_relaxed),l;
    do {
        if(!b) return 0;
        l=b/f->count;
        if(!l) l=b;
    } while(!atomic_compare_exchange_weak_explicit(&f->budget,&b,b-l,
        memory_order_relaxed,memory_order_relaxed));
    return l;
}

/* Reduce target t by the known pivots only and publish the remainder, or a
   failed slot if the target's charge exceeds the helper's lease. */
static void parallel_reduce(parallel_frame *f,matrix_context *w,uint64_t t) {
    parallel_slot *s=&f->slots[t%f->ring];
    lean_object *row=lean_array_cptr(f->targets)[t];
    lean_object *cs=lean_ctor_get(row,0),*vs=lean_ctor_get(row,1);
    uint64_t n=lean_sarray_size(cs)/4,size=0,lead=0,last=0;
    uint64_t sugar=f->ns?lean_unbox(lean_array_cptr(f->sugars)[f->nr+t]):0;
    w->stats[0]=0;w->stats[6]=0;s->failed=0;
    if(n) {
        uint64_t lease=parallel_lease(f);
        w->limits[5]=lease;
        if(!lease) {
            s->failed=1;
            atomic_store_explicit(&s->ready,t+1,memory_order_release);
            return;
        }
        const uint8_t *ids=lean_sarray_cptr(cs),*values=lean_sarray_cptr(vs);
        for(uint64_t j=0;j<n;++j)
            delayed_write(w,matrix_read(ids+(size_t)j*4,4),matrix_read(values+(size_t)j*w->width,w->width));
        uint64_t first=matrix_read(ids,4);
        last=matrix_read(ids+(size_t)(n-1)*4,4);
        int complete=w->sparse_binary?sparse_scan(w,first,&last,&lead,&sugar):
            delayed_scan(w,first,&last,&lead,&sugar);
        HEX_GROEBNER_PARALLEL_SPENT(w->stats[0]);
        if(!complete) {
            /* The lease is consumed; the partial scan leaves arbitrary cells. */
            memset(lean_sarray_cptr(w->dense),0,lean_sarray_size(w->dense));
            s->failed=1;
            atomic_store_explicit(&s->ready,t+1,memory_order_release);
            return;
        }
        atomic_fetch_add_explicit(&f->budget,lease-w->stats[0],memory_order_relaxed);
        s->updates=w->stats[0]-(last+1-first);
        /* The scan normalized every column of [first,last] and cleared every
           pivot column; this gather leaves the accumulator zero. */
        for(uint64_t col=lead?lead-1:last+1;col<=last;++col) {
            uint64_t a=delayed_read(w,col);
            if(!a) continue;
            delayed_write(w,col,0);
            s->columns[size]=(uint32_t)col;s->values[size]=a;++size;
        }
    } else s->updates=0;
    s->size=size;s->lead=lead;s->last=last;s->sugar=sugar;s->reductions=w->stats[6];
    atomic_store_explicit(&s->ready,t+1,memory_order_release);
}

static void *parallel_main(void *arg) {
    parallel_worker *me=arg;
    parallel_frame *f=me->frame;
    while(!atomic_load_explicit(&f->stop,memory_order_acquire)) {
        uint64_t t=atomic_fetch_add_explicit(&f->next,1,memory_order_relaxed);
        if(t>=f->nt) break;
        unsigned spins=0;
        while(atomic_load_explicit(&f->done,memory_order_acquire)+f->ring<=t) {
            if(atomic_load_explicit(&f->stop,memory_order_acquire)) return NULL;
            parallel_pause(&spins);
        }
        parallel_reduce(f,&me->ctx,t);
    }
    return NULL;
}

/* Wait for target i, reducing unclaimed targets meanwhile. Every claimed
   target below i+ring has a free slot because targets below i are finished. */
static parallel_slot *parallel_wait(parallel_frame *f,uint64_t i) {
    parallel_slot *s=&f->slots[i%f->ring];
    unsigned spins=0;
    while(atomic_load_explicit(&s->ready,memory_order_acquire)!=i+1) {
        uint64_t t=atomic_load_explicit(&f->next,memory_order_relaxed);
        if(t<f->nt && t<i+f->ring &&
           atomic_compare_exchange_weak_explicit(&f->next,&t,t+1,
               memory_order_relaxed,memory_order_relaxed)) {
            parallel_reduce(f,&f->workers[0].ctx,t);spins=0;
        } else parallel_pause(&spins);
    }
    return s;
}

static void parallel_finish(parallel_frame *f,uint64_t i) {
    atomic_store_explicit(&f->done,i+1,memory_order_release);
}

/* Join helpers and release every private buffer. Safe on partial setup. */
static void parallel_stop(parallel_frame *f,matrix_context *c) {
    atomic_store_explicit(&f->stop,1,memory_order_release);
    if(f->workers) {
        for(unsigned k=0;k<f->count;++k) {
            if(f->workers[k].started) pthread_join(f->workers[k].thread,NULL);
            if(f->workers[k].ctx.dense) lean_dec(f->workers[k].ctx.dense);
        }
        free(f->workers);f->workers=NULL;
    }
    if(f->slots) {
        for(uint64_t k=0;k<f->ring;++k) {free(f->slots[k].columns);free(f->slots[k].values);}
        free(f->slots);f->slots=NULL;
    }
    if(f->started) {HEX_GROEBNER_PARALLEL_STOPPED();f->started=0;}
    if(f->known) {lean_dec(f->known);f->known=NULL;}
    c->scratch-=f->bytes;f->bytes=0;
}

/* Start helpers at target `base`, once every pivot installed before it is
   known. Returns 0, with no state change, if the frame should run sequentially. */
static int parallel_start(parallel_frame *f,matrix_context *c,b_lean_obj_arg targets,
        b_lean_obj_arg sugars,uint64_t nr,uint64_t nt,uint64_t ns,unsigned threads,uint64_t base) {
    memset(f,0,sizeof(*f));
    /* Without known pivots the helpers would only copy rows. */
    if(threads<2 || nt<HEX_GROEBNER_PARALLEL_MIN_TARGETS || base>=nt || !(c->delayed || c->sparse_binary) ||
       c->binary || c->project || !c->columns || !c->rank) return 0;
    uint64_t cap=c->limits[5]<c->quantum?c->limits[5]:c->quantum;
    if(c->stats[0]>=cap) return 0;
    if(threads>nt) threads=(unsigned)nt;
    uint64_t ring=4*(uint64_t)threads;
    if(ring>nt) ring=nt;
    /* Accumulators, the known slot copy and remainder slots (UInt32 column,
       UInt64 residue) for at most `columns` entries each. */
    uint64_t bytes=(8*(uint64_t)threads+4+12*ring)*c->columns;
    if(c->scratch>c->limits[4] || bytes>c->limits[4]-c->scratch ||
       c->stats[3]>c->limits[4]-c->scratch-bytes) return 0;
    f->targets=targets;f->sugars=sugars;f->nr=nr;f->nt=nt;f->ns=ns;f->ring=ring;f->count=threads;
    f->slots=calloc(ring,sizeof(parallel_slot));
    f->workers=calloc(threads,sizeof(parallel_worker));
    if(!f->slots || !f->workers) goto fail;
    for(uint64_t k=0;k<ring;++k) {
        atomic_init(&f->slots[k].ready,0);
        f->slots[k].columns=malloc((size_t)c->columns*4);
        f->slots[k].values=malloc((size_t)c->columns*8);
        if(!f->slots[k].columns || !f->slots[k].values) goto fail;
    }
    f->known=matrix_zeros((size_t)c->columns*4);
    memcpy(lean_sarray_cptr(f->known),lean_sarray_cptr(c->slots),(size_t)c->columns*4);
    atomic_init(&f->next,base);atomic_init(&f->done,base);atomic_init(&f->stop,0);
    atomic_init(&f->budget,cap-c->stats[0]);
    for(unsigned k=0;k<threads;++k) {
        parallel_worker *w=&f->workers[k];
        w->frame=f;w->ctx=*c;
        w->ctx.dense=NULL;w->ctx.pivots=NULL;w->ctx.native_pivots=NULL;w->ctx.remainders=NULL;
        w->ctx.slots=f->known;
        for(unsigned j=0;j<8;++j) w->ctx.stats[j]=0;
        /* Each reduction is capped by its lease from the shared budget. */
        w->ctx.limits[5]=0;w->ctx.quantum=UINT64_MAX;
        w->ctx.dense=matrix_zeros((size_t)c->columns*8);
    }
    f->bytes=bytes;c->scratch+=bytes;
    /* Worker 0's context belongs to the main thread. */
    unsigned helpers=0;
    for(unsigned k=1;k<threads;++k) {
        if(pthread_create(&f->workers[k].thread,NULL,parallel_main,&f->workers[k])) break;
        f->workers[k].started=1;++helpers;
    }
    if(!helpers) goto fail;
    f->started=1;
    HEX_GROEBNER_PARALLEL_STARTED(cap-c->stats[0]);
    return 1;
fail:
    parallel_stop(f,c);return 0;
}

#endif
#endif
