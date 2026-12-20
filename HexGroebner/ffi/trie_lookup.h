/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#ifndef HEX_GROEBNER_TRIE_LOOKUP_H
#define HEX_GROEBNER_TRIE_LOOKUP_H

#if !defined(HEX_GROEBNER_NO_LEAN) || defined(HEX_GROEBNER_TRIE_SELFTEST)
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

/* Node cap of the packed format, matching `Native.Trie.validPortable`. */
#define HEX_GROEBNER_TRIE_NODES 1048576

static uint8_t trie_check(uint64_t arity,const uint8_t *nodes,const uint8_t *edges,
        uint64_t n,uint64_t e,uint64_t max_leading,uint8_t *parents);

static inline uint64_t trie_read(const uint8_t *p,unsigned width) {
    uint64_t out=0;
    for(unsigned i=0;i<width;++i) out|=(uint64_t)p[i]<<(i*8);
    return out;
}

/* Bounded read-only validator for the portable View constructor. */
static uint8_t trie_valid(uint64_t arity,const uint8_t *nodes,size_t node_bytes,
        const uint8_t *edges,size_t edge_bytes,uint64_t max_leading) {
    uint64_t n=node_bytes/24,e=edge_bytes/8;
    if(arity>4096 || node_bytes%24 || !n || n>HEX_GROEBNER_TRIE_NODES || edge_bytes%8 || e+1!=n ||
       max_leading>UINT32_MAX || trie_read(nodes,4)!=0) return 0;
    uint8_t *parents=calloc(n,1);
    if(!parents) abort();
    uint8_t valid=trie_check(arity,nodes,edges,n,e,max_leading,parents);
    free(parents);
    return valid;
}

static uint8_t trie_check(uint64_t arity,const uint8_t *nodes,const uint8_t *edges,
        uint64_t n,uint64_t e,uint64_t max_leading,uint8_t *parents) {
    uint64_t cursor=0;
    for(uint64_t i=0;i<n;++i) {
        const uint8_t *record=nodes+i*24;
        uint64_t depth=trie_read(record,4),start=trie_read(record+4,4),count=trie_read(record+8,4);
        uint64_t key=trie_read(record+12,4),priority=trie_read(record+16,4),leading=trie_read(record+20,4);
        if(depth>arity || start!=cursor || start+count>e || (depth==arity && count)) return 0;
        if(key && (depth!=arity || !priority || leading>max_leading)) return 0;
        uint64_t lower=0;
        for(uint64_t k=0;k<count;++k) {
            uint64_t child=trie_read(edges+(start+k)*8+4,4);
            if(!child || child>=n || trie_read(nodes+child*24,4)!=depth+1 || parents[child]) return 0;
            if(!key && priority) {
                uint64_t bound=trie_read(nodes+child*24+16,4);
                if(!bound) return 0;
                if(!lower || bound<lower) lower=bound;
            }
            parents[child]=1;
        }
        if(!key && priority && priority!=lower) return 0;
        cursor+=count;
    }
    if(cursor!=e || parents[0]) return 0;
    for(uint64_t i=1;i<n;++i) if(!parents[i]) return 0;
    return 1;
}

struct trie_result {uint32_t key;uint64_t work;uint8_t status;};
static inline struct trie_result trie_decline(void) {return (struct trie_result){0,0,3};}

/* Walk of `trie_lookup` over a caller-owned stack of `cap` entries. Each
   node's edges are sorted by exponent (`encode`), so the edge scan stops at the
   first exponent above the query's, as `lookupFromPortable` does. */
static inline __attribute__((always_inline)) struct trie_result trie_walk_with(uint64_t arity,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,const uint8_t *metadata,
        const uint8_t *nodes,uint64_t n,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining,uint32_t *pending,size_t cap,uint32_t best,uint32_t best_priority,uint32_t since) {
    uint32_t sp=1;
    pending[0]=0;
    uint32_t lower=(uint32_t)trie_read(nodes+16,4);
    uint64_t work=0,query_degree=trie_read(metadata+query*24,8);
    uint64_t query_mask=trie_read(metadata+query*24+8,8);
    for(uint64_t visited=0;visited<n && sp;++visited) {
        uint32_t node=pending[--sp];
        if(node>=n) return trie_decline();
        const uint8_t *record=nodes+(size_t)node*24;
        uint32_t depth=(uint32_t)trie_read(record,4);
        if(work>=32768) return trie_decline();
        if(work+1>remaining) return (struct trie_result){best,work,2};
        ++work;
        uint32_t bound=(uint32_t)trie_read(record+16,4);
        if(best && bound && bound>=best_priority) continue;
        if(best && since) {
            uint32_t top=(uint32_t)trie_read(record+12,4);
            if(!top) top=(uint32_t)trie_read(record+20,4);
            if(top && top<=since) continue;
        }
        if(depth==arity) {
            uint32_t key=(uint32_t)trie_read(record+12,4);
            if(key) {
                uint32_t priority=(uint32_t)trie_read(record+16,4);
                uint32_t leading=(uint32_t)trie_read(record+20,4);
                if(leading>=count || !priority) return trie_decline();
                uint64_t degree=trie_read(metadata+(uint64_t)leading*24,8);
                uint64_t mask=trie_read(metadata+(uint64_t)leading*24+8,8);
                if(degree<=query_degree && (mask&query_mask)==mask &&
                   (!best || priority<best_priority)) {
                    best=key;best_priority=priority;
                    if(lower && priority==lower) return (struct trie_result){best,work,1};
                }
            }
        } else {
            uint32_t start=(uint32_t)trie_read(record+4,4),size=(uint32_t)trie_read(record+8,4);
            if(depth>arity || (uint64_t)start+size>edge_bytes/8) return trie_decline();
            if(size>32768-work) return trie_decline();
            if(work+size>remaining) return (struct trie_result){best,work,2};
            work+=size;
            uint64_t exponent=trie_read(arena+(query*arity+depth)*w,w);
            for(uint32_t k=0;k<size;++k) {
                const uint8_t *edge=edges+((uint64_t)start+k)*8;
                if(trie_read(edge,4)>exponent) break;
                uint32_t child=(uint32_t)trie_read(edge+4,4);
                if(child>=n || sp>=cap) return trie_decline();
                pending[sp++]=child;
            }
        }
    }
    return (struct trie_result){best,work,1};
}

/* The walk without a `since` bound, and with one, compiled separately so the
   unbounded walk keeps its per-node cost. */
static __attribute__((noinline)) struct trie_result trie_walk_all(uint64_t arity,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,const uint8_t *metadata,
        const uint8_t *nodes,uint64_t n,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining,uint32_t *pending,size_t cap,uint32_t best,uint32_t best_priority) {
    return trie_walk_with(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,remaining,
        pending,cap,best,best_priority,0);
}
static __attribute__((noinline)) struct trie_result trie_walk_since(uint64_t arity,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,const uint8_t *metadata,
        const uint8_t *nodes,uint64_t n,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining,uint32_t *pending,size_t cap,uint32_t best,uint32_t best_priority,uint32_t since) {
    return trie_walk_with(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,remaining,
        pending,cap,best,best_priority,since);
}
static inline struct trie_result trie_walk(uint64_t arity,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,const uint8_t *metadata,
        const uint8_t *nodes,uint64_t n,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining,uint32_t *pending,size_t cap,uint32_t best,uint32_t best_priority,uint32_t since) {
    if(since) return trie_walk_since(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,
        remaining,pending,cap,best,best_priority,since);
    return trie_walk_all(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,remaining,
        pending,cap,best,best_priority);
}

/* A View carries the portable tree-validation proof. Each nonroot has one
   parent, depths increase, and there are at most 2^20 nodes. Validation is bounded separately
   from the 32768-unit query quantum; a walk that would exceed it declines.
   Each push follows a charged edge after the charged root visit, so a valid
   walk holds at most min(n, 32768) pending nodes. Trees of at most 16384
   nodes use a 64 KiB inline stack, larger ones a heap stack. The stack and
   work/edge guards additionally bound malformed raw probes.
   No storage is modified and no pointer outlives the call. A nonzero `seed`
   starts the walk with that key and priority as its current choice, and a
   nonzero `since` then omits subtrees whose largest key is at most `since`,
   exactly `Native.Trie.lookupFromPortable`. */
static struct trie_result trie_lookup_from(uint64_t arity,uint64_t max_leading,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,size_t arena_bytes,
        const uint8_t *metadata,size_t metadata_bytes,
        const uint8_t *nodes,size_t node_bytes,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining,uint32_t seed,uint32_t seed_priority,uint32_t since) {
    uint64_t n=node_bytes/24;
    if(arity>4096 || (w!=1 && w!=2 && w!=4) || !n || n>HEX_GROEBNER_TRIE_NODES || node_bytes%24 ||
       edge_bytes!=(n-1)*8 || count>UINT32_MAX || query>=count || max_leading>=count ||
       arena_bytes!=count*arity*w || metadata_bytes!=count*24) return trie_decline();
    size_t cap=n<32768?(size_t)n:32768;
    uint32_t inline_pending[16384];
    if(cap<=16384) return trie_walk(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,
        remaining,inline_pending,cap,seed,seed_priority,since);
    uint32_t *pending=malloc(cap*sizeof(uint32_t));
    if(!pending) abort();
    struct trie_result r=trie_walk(arity,w,count,query,arena,metadata,nodes,n,edges,edge_bytes,
        remaining,pending,cap,seed,seed_priority,since);
    free(pending);
    return r;
}

static inline struct trie_result trie_lookup(uint64_t arity,uint64_t max_leading,unsigned w,
        uint64_t count,uint64_t query,const uint8_t *arena,size_t arena_bytes,
        const uint8_t *metadata,size_t metadata_bytes,
        const uint8_t *nodes,size_t node_bytes,const uint8_t *edges,size_t edge_bytes,
        uint64_t remaining) {
    return trie_lookup_from(arity,max_leading,w,count,query,arena,arena_bytes,metadata,metadata_bytes,
        nodes,node_bytes,edges,edge_bytes,remaining,0,0,0);
}

#ifndef HEX_GROEBNER_NO_LEAN
LEAN_EXPORT uint8_t lean_hex_groebner_validate_trie(b_lean_obj_arg arity,
        b_lean_obj_arg nodes,b_lean_obj_arg edges,uint64_t max_leading) {
    if(!lean_is_scalar(arity)) return 0;
    return trie_valid(lean_unbox(arity),lean_sarray_cptr(nodes),lean_sarray_size(nodes),
        lean_sarray_cptr(edges),lean_sarray_size(edges),max_leading);
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_lookup_trie_from(b_lean_obj_arg view,uint8_t width,
        uint64_t count,uint64_t query,b_lean_obj_arg arena,b_lean_obj_arg metadata,uint64_t remaining,
        uint64_t seed,uint64_t seed_priority,uint64_t since) {
    lean_object *nodes=lean_ctor_get(view,1),*edges=lean_ctor_get(view,2);
    uint64_t arity=lean_unbox(lean_ctor_get(view,0));
    uint64_t max_leading=lean_ctor_get_uint64(view,3*sizeof(void*));
    struct trie_result result=seed>UINT32_MAX || seed_priority>UINT32_MAX || since>UINT32_MAX ? trie_decline() :
        trie_lookup_from(arity,max_leading,width,count,query,
        lean_sarray_cptr(arena),lean_sarray_size(arena),lean_sarray_cptr(metadata),lean_sarray_size(metadata),
        lean_sarray_cptr(nodes),lean_sarray_size(nodes),lean_sarray_cptr(edges),lean_sarray_size(edges),remaining,
        (uint32_t)seed,(uint32_t)seed_priority,(uint32_t)since);
    lean_object *reducer=lean_box(0);
    if(result.key) {
        reducer=lean_alloc_ctor(1,1,0);
        lean_ctor_set(reducer,0,lean_uint64_to_nat((uint64_t)result.key-1));
    }
    lean_object *out=lean_alloc_ctor(0,2,1);
    lean_ctor_set(out,0,reducer);lean_ctor_set(out,1,lean_uint64_to_nat(result.work));
    lean_ctor_set_uint8(out,2*sizeof(void*),result.status);
    return out;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_lookup_trie(b_lean_obj_arg view,uint8_t width,
        uint64_t count,uint64_t query,b_lean_obj_arg arena,b_lean_obj_arg metadata,uint64_t remaining) {
    return lean_hex_groebner_lookup_trie_from(view,width,count,query,arena,metadata,remaining,0,0,0);
}
#endif
#endif
#endif
