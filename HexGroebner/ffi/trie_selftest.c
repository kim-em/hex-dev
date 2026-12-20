/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#define HEX_GROEBNER_NO_LEAN
#define HEX_GROEBNER_TRIE_SELFTEST
#include "trie_lookup.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__linux__)
#include <sys/mman.h>
#include <unistd.h>
#endif

static void require(int condition,const char *message) {
    if(!condition) {fprintf(stderr,"trie_selftest: %s\n",message);exit(1);}
}
static void put(uint8_t *out,unsigned width,uint64_t value) {
    for(unsigned i=0;i<width;++i) out[i]=(uint8_t)(value>>(8*i));
}
struct buffer {uint8_t *data,*mapping;size_t size,mapped;};
static struct buffer buffer_new(size_t size,unsigned end) {
    struct buffer out={0};out.size=size;
#if defined(__linux__)
    size_t page=(size_t)sysconf(_SC_PAGESIZE),body=((size+page-1)/page)*page;
    if(!body) body=page;
    out.mapped=body+2*page;
    out.mapping=mmap(NULL,out.mapped,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(out.mapping!=MAP_FAILED,"mmap");
    require(!mprotect(out.mapping+page,body,PROT_READ|PROT_WRITE),"mprotect write");
    out.data=out.mapping+page+(end?body-size:0);
#else
    (void)end;out.mapping=calloc(size+1,1);require(out.mapping!=NULL,"allocation");out.data=out.mapping;
#endif
    memset(out.data,0,size);return out;
}
static void readonly(struct buffer *b) {
#if defined(__linux__)
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    require(!mprotect(b->mapping+page,b->mapped-2*page,PROT_READ),"mprotect read");
#else
    (void)b;
#endif
}
static void release(struct buffer b) {
#if defined(__linux__)
    require(!munmap(b.mapping,b.mapped),"munmap");
#else
    free(b.mapping);
#endif
}
/* The format-wide root reaches the maximum stack and 32767-unit walk and
   every last byte of all borrowed inputs. The independent answer is the last
   leaf, with the unique least priority. Both edge placements catch
   overreads and underreads; read protection catches writes to borrowed data. */
static void bush(unsigned n,unsigned width,unsigned end) {
    const size_t edge_bytes=(n-1)*8;
    struct buffer nodes=buffer_new(n*24,end),edges=buffer_new(edge_bytes,end);
    struct buffer arena=buffer_new(n*width,end),metadata=buffer_new(n*24,end);
    put(nodes.data+8,4,n-1);
    uint64_t maximum=width==1?255:width==2?65535:UINT32_MAX;
    for(unsigned i=1;i<n;++i) {
        uint8_t *record=nodes.data+i*24;
        put(record,4,1);put(record+4,4,n-1);put(record+12,4,i+1);
        put(record+16,4,n-i);put(record+20,4,i);
        put(edges.data+(i-1)*8,4,i%251);put(edges.data+(i-1)*8+4,4,i);
        put(arena.data+i*width,width,maximum);
    }
    require(trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"valid full bush");
    uint8_t *leaf=nodes.data+(n-1)*24;
    uint64_t priority=trie_read(leaf+16,4);
    put(leaf+16,4,0);
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"zero leaf priority");
    put(leaf+16,4,priority);
    put(leaf+20,4,n);
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"leading beyond maximum");
    put(leaf+20,4,n-1);
    put(nodes.data+24+4,4,0);
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"nonroot cursor mismatch");
    put(nodes.data+24+4,4,n-1);
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size-8,n-1),"aligned edge-count mismatch");

    readonly(&nodes);readonly(&edges);readonly(&arena);readonly(&metadata);
    struct trie_result r=trie_lookup(1,n-1,width,n,n-1,arena.data,arena.size,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,2*n-1);
    require(r.status==1 && r.work==2*n-1 && r.key==n,"complete maximum lookup");
    const uint64_t allowances[]={0,1,n-1,n,2*n-2};
    for(unsigned i=0;i<sizeof(allowances)/sizeof(allowances[0]);++i) {
        uint64_t budget=allowances[i];r=trie_lookup(1,n-1,width,n,n-1,
            arena.data,arena.size,metadata.data,metadata.size,nodes.data,nodes.size,
            edges.data,edges.size,budget);
        require(r.status==2 && r.work==(budget==0?0:budget<n?1:budget),"exact exhaustion prefix");
    }
    r=trie_lookup(1,n-1,width,n,n-1,arena.data,arena.size-1,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==3 && !r.work,"short arena rejected before reads");
    r=trie_lookup(1,n-1,width,n,n-1,arena.data,arena.size,
        metadata.data,metadata.size-1,nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==3 && !r.work,"short metadata rejected before reads");
    require(!trie_valid(1,nodes.data,nodes.size-1,edges.data,edges.size,n-1),"short node record");
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size-1,n-1),"short edge record");
    release(nodes);release(edges);release(arena);release(metadata);
}
/* A large validated tree completes within the format-wide native quantum.
   Smaller parent allowances retain the exact visit/edge prefix. */
static void large(unsigned end) {
    const unsigned n=3001;
    struct buffer nodes=buffer_new(n*24,end),edges=buffer_new((n-1)*8,end);
    struct buffer arena=buffer_new(n*4,end),metadata=buffer_new(n*24,end);
    put(nodes.data+8,4,n-1);
    for(unsigned i=1;i<n;++i) {
        uint8_t *record=nodes.data+i*24;
        put(record,4,1);put(record+4,4,n-1);put(record+12,4,i+1);
        put(record+16,4,n-i);put(record+20,4,i);
        put(edges.data+(i-1)*8,4,i-1);put(edges.data+(i-1)*8+4,4,i);
    }
    put(arena.data+(n-1)*4,4,n);
    require(trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"large validated view");
    readonly(&nodes);readonly(&edges);readonly(&arena);readonly(&metadata);
    for(unsigned i=0;i<2;++i) {
        uint64_t remaining=i?UINT64_MAX:4096;
        struct trie_result r=trie_lookup(1,n-1,4,n,n-1,arena.data,arena.size,
            metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,remaining);
        require(i?(r.status==1 && r.key==n && r.work==2*n-1):(r.status==2 && r.work==4096),"large query exact parent prefix");
    }
    struct trie_result r=trie_lookup(1,n-1,4,n,n-1,arena.data,arena.size,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,4095);
    require(r.status==2 && r.work==4095,"large query parent exhaustion");
    r=trie_lookup(1,n-1,4,n,0,arena.data,arena.size,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==1 && r.key==2 && r.work==n+1,"filtered large tree completes");
    release(nodes);release(edges);release(arena);release(metadata);
}
/* Trees above 16384 nodes are admitted up to the format cap. A filtered walk
   completes; a walk crossing the 32768-unit quantum declines without work. */
static void beyond(unsigned end) {
    const unsigned n=HEX_GROEBNER_TRIE_NODES;
    struct buffer nodes=buffer_new((size_t)n*24,end),edges=buffer_new((size_t)(n-1)*8,end);
    struct buffer arena=buffer_new(2*8,end),metadata=buffer_new(2*24,end);
    /* Root: edges to node 1 (exponent 0) and node 2 (exponent 1). Node 1 has the
       single leaf 3; node 2 has the leaves 4..n-1. */
    put(nodes.data+8,4,2);
    put(edges.data,4,0);put(edges.data+4,4,1);put(edges.data+8,4,1);put(edges.data+12,4,2);
    put(nodes.data+24,4,1);put(nodes.data+24+4,4,2);put(nodes.data+24+8,4,1);
    put(edges.data+16,4,0);put(edges.data+20,4,3);
    put(nodes.data+48,4,1);put(nodes.data+48+4,4,3);put(nodes.data+48+8,4,n-4);
    for(unsigned i=3;i<n;++i) {
        uint8_t *record=nodes.data+(size_t)i*24;
        put(record,4,2);put(record+4,4,n-1);put(record+12,4,i+1);
        put(record+16,4,n-i);put(record+20,4,i%2);
        if(i>3) {put(edges.data+(size_t)(i-1)*8,4,0);put(edges.data+(size_t)(i-1)*8+4,4,i);}
    }
    require(trie_valid(2,nodes.data,nodes.size,edges.data,edges.size,1),"maximum-size tree");
    readonly(&nodes);readonly(&edges);
    put(arena.data+8,4,1);put(arena.data+12,4,1);
    readonly(&arena);readonly(&metadata);
    struct trie_result r=trie_lookup(2,1,4,2,0,arena.data,arena.size,metadata.data,metadata.size,
        nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==1 && r.key==4 && r.work==6,"filtered walk in a maximum-size tree");
    r=trie_lookup(2,1,4,2,1,arena.data,arena.size,metadata.data,metadata.size,
        nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==3 && !r.work,"walk beyond the quantum declines");
    release(nodes);release(edges);release(arena);release(metadata);
}
/* A complete star walk of 16385 nodes charges 32769 and declines at the quantum;
   with a smaller parent allowance it reports the exact exhaustion prefix. */
static void crossing(unsigned end) {
    const unsigned n=16385;
    struct buffer nodes=buffer_new(n*24,end),edges=buffer_new((n-1)*8,end);
    struct buffer arena=buffer_new(n,end),metadata=buffer_new(n*24,end);
    put(nodes.data+8,4,n-1);
    for(unsigned i=1;i<n;++i) {
        uint8_t *record=nodes.data+i*24;
        put(record,4,1);put(record+4,4,n-1);put(record+12,4,i+1);
        put(record+16,4,n-i);put(record+20,4,i);
        put(edges.data+(i-1)*8,4,0);put(edges.data+(i-1)*8+4,4,i);
    }
    require(trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,n-1),"16385-node star");
    readonly(&nodes);readonly(&edges);readonly(&arena);readonly(&metadata);
    struct trie_result r=trie_lookup(1,n-1,1,n,n-1,arena.data,arena.size,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,UINT64_MAX);
    require(r.status==3 && !r.work,"star walk crossing the quantum declines");
    r=trie_lookup(1,n-1,1,n,n-1,arena.data,arena.size,
        metadata.data,metadata.size,nodes.data,nodes.size,edges.data,edges.size,20000);
    require(r.status==2 && r.work==20000,"star walk parent exhaustion");
    release(nodes);release(edges);release(arena);release(metadata);
}
static void constant(unsigned end) {
    struct buffer nodes=buffer_new(24,end),edges=buffer_new(0,end);
    struct buffer arena=buffer_new(0,end),metadata=buffer_new(24,end);
    put(nodes.data+12,4,1);put(nodes.data+16,4,1);
    require(trie_valid(0,nodes.data,24,edges.data,0,0),"zero-variable tree");
    readonly(&nodes);readonly(&edges);readonly(&arena);readonly(&metadata);
    struct trie_result r=trie_lookup(0,0,1,1,0,arena.data,0,metadata.data,24,
        nodes.data,24,edges.data,0,1);
    require(r.status==1 && r.key==1 && r.work==1,"zero-variable lookup");
    release(nodes);release(edges);release(arena);release(metadata);
}
/* A star one node past the format cap is rejected before any record is read. */
static void oversized(unsigned end) {
    const unsigned n=HEX_GROEBNER_TRIE_NODES+1;
    struct buffer nodes=buffer_new(n*24,end),edges=buffer_new((n-1)*8,end);
    put(nodes.data+8,4,n-1);
    for(unsigned i=1;i<n;++i) {
        uint8_t *record=nodes.data+i*24;
        put(record,4,1);put(record+4,4,n-1);
        put(record+12,4,i);put(record+16,4,i);
        put(edges.data+(i-1)*8+4,4,i);
    }
    readonly(&nodes);readonly(&edges);
    require(!trie_valid(1,nodes.data,nodes.size,edges.data,edges.size,0),"oversized tree rejected");
    release(nodes);release(edges);
}
/* `encode` sorts each node's edges by exponent, so the walk stops at the first
   edge above the query's exponent. On an unsorted list (as the portable walk
   does) it leaves the later smaller edge unvisited. */
static void early_stop(void) {
    uint8_t nodes[4*24]={0},edges[3*8]={0},arena[4]={0,2,1,1},metadata[4*24]={0};
    for(unsigned m=0;m<4;++m) {put(metadata+24*m,8,arena[m]);put(metadata+24*m+8,8,arena[m]?1:0);}
    put(nodes+8,4,3);
    static const unsigned exponent[3]={0,2,1},priority[3]={3,1,2};
    for(unsigned i=1;i<=3;++i) {
        uint8_t *r=nodes+i*24;
        put(r,4,1);put(r+4,4,3);put(r+12,4,i);put(r+16,4,priority[i-1]);put(r+20,4,i-1);
        put(edges+(i-1)*8,4,exponent[i-1]);put(edges+(i-1)*8+4,4,i);
    }
    require(trie_valid(1,nodes,sizeof nodes,edges,sizeof edges,2),"unsorted edges validate");
    struct trie_result result=trie_lookup(1,2,1,4,3,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096);
    require(result.status==1 && result.key==1 && result.work==5,"edge scan stops at a larger exponent");
}
/* Two depth-two branches: the first visited leaf has priority one. A
   checked global bound skips the other branch entirely, preserving selection. */
static void bounded_priority(void) {
    uint8_t nodes[5*24]={0},edges[4*8]={0},arena[3*2]={0},metadata[3*24]={0};
    put(nodes+8,4,2);put(nodes+16,4,1);
    for(unsigned i=1;i<=2;++i) {
        uint8_t *r=nodes+i*24;
        put(r,4,1);put(r+4,4,i+1);put(r+8,4,1);put(r+16,4,3-i);
    }
    for(unsigned i=3;i<5;++i) {
        uint8_t *r=nodes+i*24;
        put(r,4,2);put(r+4,4,4);put(r+12,4,i-2);
        put(r+16,4,5-i);put(r+20,4,i-3);
    }
    for(unsigned i=0;i<4;++i) put(edges+i*8+4,4,i+1);
    require(trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"checked priority bounds");
    struct trie_result result=trie_lookup(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096);
    require(result.status==1 && result.key==2 && result.work==6,"priority global pruning");
    /* A seed at the least priority prunes the root; a worse seed is replaced. */
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,2,1,0);
    require(result.status==1 && result.key==2 && result.work==1,"least seed prunes root");
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,1,2,0);
    require(result.status==1 && result.key==2 && result.work==6,"worse seed replaced");
    /* Largest keys below the branches: node 1 holds key 1, node 2 key 2. A
       seeded walk omits the subtrees whose largest key is at most `since`. */
    put(nodes+20,4,2);put(nodes+24+20,4,1);put(nodes+48+20,4,2);
    require(trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"largest-key words");
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,1,2,1);
    require(result.status==1 && result.key==2 && result.work==6,"newer leaf replaces the seed");
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,1,2,2);
    require(result.status==1 && result.key==1 && result.work==1,"no newer leaf keeps the seed");
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,0,0,2);
    require(result.status==1 && result.key==2 && result.work==6,"since needs a choice");
    put(nodes+20,4,0);
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096,1,2,2);
    require(result.status==1 && result.key==1 && result.work==5,"unknown largest key is walked");
    put(nodes+24+20,4,0);put(nodes+48+20,4,0);
    result=trie_lookup_from(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,0,2,1,0);
    require(result.status==2 && result.work==0,"seeded walk exhausts before the root");
    for(unsigned cap=0;cap<=9;++cap) {
        result=trie_lookup(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
            nodes,sizeof nodes,edges,sizeof edges,cap);
        require(result.work<=cap && result.status==(cap<6?2:1),"cached priority budget prefix");
    }
    put(nodes+16,4,2);
    require(!trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"overstated priority bound");
    put(nodes+16,4,1);put(nodes+24+16,4,1);
    require(!trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"understated child bound");
    put(nodes+24+16,4,2);
    put(nodes+16,4,1);put(nodes+24+16,4,0);
    require(!trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"cached parent with unknown child");
    put(nodes+16,4,0);put(nodes+48+16,4,0);
    require(trie_valid(2,nodes,sizeof nodes,edges,sizeof edges,1),"uncached legacy branches");
    result=trie_lookup(2,1,1,3,2,arena,sizeof arena,metadata,sizeof metadata,
        nodes,sizeof nodes,edges,sizeof edges,4096);
    require(result.status==1 && result.key==2 && result.work==9,"uncached complete traversal");
}
int main(void) {
    early_stop();
    bounded_priority();
    for(unsigned end=0;end<2;++end) {
        constant(end);
        large(end);
        oversized(end);
        beyond(end);
        crossing(end);
        for(unsigned width=1;width<=4;width*=2) {
            bush(2048,width,end);bush(2049,width,end);bush(16384,width,end);
        }
    }
    puts("trie_selftest: maximum tree/stack, read-only guard pages and exact budgets passed");
    return 0;
}
