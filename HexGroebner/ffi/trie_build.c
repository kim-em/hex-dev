/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Native `ReducerIndex.build` (HexGroebner/Reducer.lean).

   `lean_hex_groebner_build_trie` computes `ReducerIndex.buildPortable`, the
   reference run of `build`: the insertion loop, `priorities` and `encode`.
   It reads the counters, limits and table arenas through the exported
   `buildInputs`. On its fast range it builds the nodes and the packed payload
   directly, with their `leafMap` (the last node holding each reducer, written
   while the nodes are), and returns the exported `buildCommit` of them, which
   checks the view and sets the two counters a successful reference run changes. Everywhere
   else it passes all of its arguments to the exported `buildPortable`.

   Fast range: scalar inputs, a width of 1, 2 or 4 bytes, exponents of exactly
   count*arity*width bytes, metadata of exactly count*24 bytes, variables at
   most arity, every nonzero leading identifier below count, fewer than 2^32
   nodes, and a build whose charges fit: `spend (count+1)` per coordinate,
   `spend 1` per nonzero element and `allocate 8` per new edge. Every check is
   monotone, so the total fits exactly when every prefix does; a build that
   would exhaust always reaches the reference, which keeps its exact prefix.
   `encode` then either returns no view without charging (more than 4096
   variables, more than 2^20 nodes, or a charge that does not fit) or charges
   `16*(nodes+edges+1) + leaves*log2(leaves+1)` work and `nodes*24+edges*8`
   bytes before encoding.

   Layouts (all object fields): BasisElement (polynomial, sugar); Polynomial
   (support, coefficients); DivisorNode (edges, reducer, depth); BuildInputs as
   declared. No pointer is retained and no borrowed object is mutated.

   `lean_hex_groebner_leaf_map` (at the end) computes `ReducerIndex.leafMap`. */
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern lean_object *lean_hex_groebner_build_inputs(lean_obj_arg context, lean_obj_arg limits,
    lean_obj_arg s);
extern lean_object *lean_hex_groebner_build_commit(lean_obj_arg variables, lean_obj_arg nodes,
    uint8_t encoded, lean_obj_arg data, lean_obj_arg links, uint64_t maximum, lean_obj_arg leaves,
    lean_obj_arg work, lean_obj_arg allocated, lean_obj_arg s);
extern lean_object *lean_hex_groebner_build_portable(lean_obj_arg context, lean_obj_arg limits,
    lean_obj_arg basis, lean_obj_arg s);
extern lean_object *lean_hex_groebner_collect_portable(lean_obj_arg variables, lean_obj_arg index,
    lean_obj_arg table, lean_obj_arg monomial, lean_obj_arg max_work, lean_obj_arg work);
extern lean_object *lean_hex_groebner_collect_table(lean_obj_arg table);
extern lean_object *lean_hex_groebner_leaf_map_portable(lean_obj_arg nodes);

#define TB_NONE UINT32_MAX
#define TB_FORMAT_NODES 1048576u

static inline uint64_t tb_read(const uint8_t *p, unsigned width) {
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

static inline void tb_write32(uint8_t *p, uint64_t v) {
    p[0]=(uint8_t)v; p[1]=(uint8_t)(v>>8); p[2]=(uint8_t)(v>>16); p[3]=(uint8_t)(v>>24);
}

/* Node: insertion-ordered edge list through `next`, depth and reducer (or TB_NONE). */
struct tb_node {uint32_t head,tail,count,depth,reducer;};
struct tb_edge {uint32_t exponent,child,next;};
struct tb_leaf {uint32_t node,order; uint64_t size,degree;};

struct tb_state {
    struct tb_node *nodes; size_t n,node_cap;
    struct tb_edge *edges; size_t e,edge_cap;
};

static int tb_grow(void **p, size_t *cap, size_t need, size_t elem) {
    if(need<=*cap) return 1;
    size_t next=*cap?*cap:64;
    while(next<need) next*=2;
    void *q=realloc(*p,next*elem);
    if(!q) return 0;
    *p=q; *cap=next;
    return 1;
}

static inline lean_object *tb_support(lean_object *element) {
    return lean_ctor_get(lean_ctor_get(element,0),0);
}

static int tb_layout(b_lean_obj_arg inputs) {
    if(lean_is_scalar(inputs) || lean_ctor_num_objs(inputs)!=11) return 0;
    for(unsigned k=0;k<11;++k) {
        lean_object *field=lean_ctor_get(inputs,k);
        if(k==4 || k==5) {
            if(lean_is_scalar(field) || !lean_is_sarray(field)) return 0;
        } else if(!lean_is_scalar(field)) return 0;
    }
    return 1;
}

static int tb_leaf_order(const void *x, const void *y) {
    const struct tb_leaf *a=x,*b=y;
    if(a->size!=b->size) return a->size<b->size?-1:1;
    if(a->degree!=b->degree) return a->degree>b->degree?-1:1;
    return a->order<b->order?-1:a->order>b->order;
}

static inline unsigned tb_log2(uint64_t x) {return x?63u-(unsigned)__builtin_clzll(x):0u;}

/* The packed payload of `encode` after its charge: `priorities`, the lower-bound
   pass and the node records. Returns 0 where `encode` returns no view. */
static int tb_encode(const struct tb_state *st, b_lean_obj_arg basis, const uint8_t *metadata,
        uint64_t leaves, lean_object **data_out, lean_object **links_out, uint64_t *maximum_out) {
    size_t n=st->n,nb=lean_array_size(basis);
    uint32_t *ranks=calloc(n,sizeof(uint32_t)),*pending=malloc(n*sizeof(uint32_t));
    struct tb_leaf *leaf=malloc((leaves?leaves:1)*sizeof(struct tb_leaf));
    uint64_t *newest=NULL;
    int ok=0;
    if(!ranks || !pending || !leaf) goto done;
    size_t sp=1,found=0;
    pending[0]=0;
    for(size_t visit=0;visit<n && sp;++visit) {
        uint32_t node=pending[--sp];
        const struct tb_node *x=&st->nodes[node];
        if(x->reducer!=TB_NONE) {
            lean_object *support=tb_support(lean_array_get_core(basis,x->reducer));
            uint64_t leading=tb_read(lean_sarray_cptr(support),4);
            leaf[found]=(struct tb_leaf){node,(uint32_t)found,lean_sarray_size(support)/4,
                tb_read(metadata+leading*24,8)};
            ++found;
        }
        for(uint32_t k=x->head;k!=TB_NONE;k=st->edges[k].next) pending[sp++]=st->edges[k].child;
    }
    qsort(leaf,found,sizeof(struct tb_leaf),tb_leaf_order);
    for(size_t i=0;i<found;++i) ranks[leaf[i].node]=(uint32_t)(i+1);
    /* Lower bounds and, as `newestKeys`, the largest key below each node. */
    newest=malloc((n?n:1)*sizeof(uint64_t));
    if(!newest) goto done;
    for(size_t k=0;k<n;++k) {
        size_t i=n-1-k;
        const struct tb_node *x=&st->nodes[i];
        if(x->reducer!=TB_NONE) {newest[i]=(uint64_t)x->reducer+1; continue;}
        uint32_t lower=0;
        uint64_t top=0;
        for(uint32_t j=x->head;j!=TB_NONE;j=st->edges[j].next) {
            uint32_t child=st->edges[j].child;
            if(child<=i || child>=n) goto done;
            uint32_t bound=ranks[child];
            if(!bound) goto done;
            lower=(!lower || bound<lower)?bound:lower;
            if(newest[child]>top) top=newest[child];
        }
        ranks[i]=lower;
        newest[i]=top;
    }
    lean_object *data=lean_alloc_sarray(1,n*24,n*24),*links=lean_alloc_sarray(1,st->e*8,st->e*8);
    uint8_t *d=lean_sarray_cptr(data),*l=lean_sarray_cptr(links);
    uint64_t maximum=0,cursor=0;
    for(size_t i=0;i<n;++i) {
        const struct tb_node *x=&st->nodes[i];
        uint64_t key=0,priority=ranks[i],leading=newest[i];
        if(x->reducer!=TB_NONE) {
            if(x->reducer>=nb) {lean_dec(data); lean_dec(links); goto done;}
            lean_object *support=tb_support(lean_array_get_core(basis,x->reducer));
            leading=tb_read(lean_sarray_cptr(support),4);
            if(!priority) {lean_dec(data); lean_dec(links); goto done;}
            key=(uint64_t)x->reducer+1;
            if(leading>maximum) maximum=leading;
        }
        if(leading>UINT32_MAX) {lean_dec(data); lean_dec(links); goto done;}
        uint8_t *r=d+i*24;
        tb_write32(r,x->depth); tb_write32(r+4,cursor); tb_write32(r+8,x->count);
        tb_write32(r+12,key); tb_write32(r+16,priority); tb_write32(r+20,leading);
        /* Edges in increasing exponent order (insertion sort; exponents are distinct). */
        uint64_t first=cursor;
        for(uint32_t j=x->head;j!=TB_NONE;j=st->edges[j].next) {
            uint32_t ex=st->edges[j].exponent,ch=st->edges[j].child;
            uint64_t b=cursor;
            while(b>first && (uint32_t)tb_read(l+(b-1)*8,4)>ex) {memcpy(l+b*8,l+(b-1)*8,8); --b;}
            tb_write32(l+b*8,ex); tb_write32(l+b*8+4,ch);
            ++cursor;
        }
    }
    *data_out=data; *links_out=links; *maximum_out=maximum;
    ok=1;
done:
    free(ranks); free(pending); free(leaf); free(newest);
    return ok;
}

LEAN_EXPORT lean_obj_res lean_hex_groebner_build_trie(b_lean_obj_arg context, b_lean_obj_arg limits,
        b_lean_obj_arg basis, lean_obj_arg s) {
    lean_inc(context); lean_inc(limits); lean_inc(s);
    lean_object *inputs=lean_hex_groebner_build_inputs(context,limits,s);
    struct tb_state st={0};
    lean_object *array=NULL;
    if(!tb_layout(inputs)) goto portable;
    uint64_t variables=lean_unbox(lean_ctor_get(inputs,0)),arity=lean_unbox(lean_ctor_get(inputs,1));
    uint64_t count=lean_unbox(lean_ctor_get(inputs,2)),width64=lean_unbox(lean_ctor_get(inputs,3));
    lean_object *exponents_obj=lean_ctor_get(inputs,4),*metadata_obj=lean_ctor_get(inputs,5);
    uint64_t work=lean_unbox(lean_ctor_get(inputs,6)),allocated=lean_unbox(lean_ctor_get(inputs,7));
    uint64_t table_bytes=lean_unbox(lean_ctor_get(inputs,8)),work_limit=lean_unbox(lean_ctor_get(inputs,9));
    uint64_t byte_limit=lean_unbox(lean_ctor_get(inputs,10));
    if(width64!=1 && width64!=2 && width64!=4) goto portable;
    unsigned width=(unsigned)width64;
    size_t exponent_bytes,metadata_bytes;
    if(__builtin_mul_overflow((size_t)count,(size_t)arity,&exponent_bytes) ||
       __builtin_mul_overflow(exponent_bytes,(size_t)width,&exponent_bytes) ||
       __builtin_mul_overflow((size_t)count,(size_t)24,&metadata_bytes) ||
       exponent_bytes!=lean_sarray_size(exponents_obj) ||
       metadata_bytes!=lean_sarray_size(metadata_obj) || variables>arity) goto portable;
    /* Counters are below 2^63 and each step adds below 2^33, so no sum wraps. */
    const uint8_t *exponents=lean_sarray_cptr(exponents_obj),*metadata=lean_sarray_cptr(metadata_obj);
    size_t nb=lean_array_size(basis),row_bytes=(size_t)arity*width;
    /* Reducers are stored as u32 basis positions below TB_NONE. */
    if(nb>=UINT32_MAX) goto portable;
    if(!tb_grow((void**)&st.nodes,&st.node_cap,1,sizeof(struct tb_node))) goto portable;
    st.nodes[0]=(struct tb_node){TB_NONE,TB_NONE,0,0,TB_NONE};
    st.n=1;
    uint64_t leaves=0,leaf_words=0;
    for(size_t r=0;r<nb;++r) {
        lean_object *support=tb_support(lean_array_get_core(basis,r));
        size_t size=lean_sarray_size(support)/4;
        if(!size) continue;
        uint64_t leading=tb_read(lean_sarray_cptr(support),4);
        if(leading>=count) goto portable;
        const uint8_t *row=exponents+leading*row_bytes;
        uint32_t node=0;
        for(uint64_t coordinate=0;coordinate<variables;++coordinate) {
            uint32_t exponent=(uint32_t)tb_read(row+coordinate*width,width);
            struct tb_node *x=&st.nodes[node];
            work+=(uint64_t)x->count+1;
            if(work>work_limit) goto portable;
            uint32_t j=x->head;
            while(j!=TB_NONE && st.edges[j].exponent!=exponent) j=st.edges[j].next;
            if(j!=TB_NONE) {node=st.edges[j].child; continue;}
            allocated+=8;
            if(allocated+table_bytes>byte_limit || st.n>=UINT32_MAX ||
               !tb_grow((void**)&st.nodes,&st.node_cap,st.n+1,sizeof(struct tb_node)) ||
               !tb_grow((void**)&st.edges,&st.edge_cap,st.e+1,sizeof(struct tb_edge))) goto portable;
            uint32_t id=(uint32_t)st.n++,edge=(uint32_t)st.e++;
            x=&st.nodes[node];
            st.edges[edge]=(struct tb_edge){exponent,id,TB_NONE};
            if(x->tail==TB_NONE) x->head=edge; else st.edges[x->tail].next=edge;
            x->tail=edge; ++x->count;
            st.nodes[id]=(struct tb_node){TB_NONE,TB_NONE,0,(uint32_t)(coordinate+1),TB_NONE};
            node=id;
        }
        if(++work>work_limit) goto portable;
        struct tb_node *x=&st.nodes[node];
        if(x->reducer==TB_NONE) {x->reducer=(uint32_t)r; ++leaves;}
        else if(size<lean_sarray_size(tb_support(lean_array_get_core(basis,x->reducer)))/4)
            x->reducer=(uint32_t)r;
        /* Reducers ascend with r, so the last one held is the largest. */
        if(x->reducer==(uint32_t)r) leaf_words=r+1;
    }
    uint8_t encoded=0;
    lean_object *data=NULL,*links=NULL;
    uint64_t maximum=0;
    size_t n=st.n,e=st.e;
    if(variables<=4096 && n<=TB_FORMAT_NODES) {
        uint64_t bytes=n*24+e*8,charge=16*(n+e+1)+leaves*tb_log2(leaves+1);
        if(work+charge<=work_limit && allocated+table_bytes+bytes<=byte_limit) {
            work+=charge; allocated+=bytes;
            encoded=(uint8_t)tb_encode(&st,basis,metadata,leaves,&data,&links,&maximum);
        }
    }
    if(!encoded) {data=lean_alloc_sarray(1,0,0); links=lean_alloc_sarray(1,0,0); maximum=0;}
    array=lean_alloc_array(n,n);
    lean_object **out=lean_array_cptr(array);
    lean_object *leaf_map=lean_alloc_sarray(1,(size_t)leaf_words*4,(size_t)leaf_words*4);
    uint8_t *words=lean_sarray_cptr(leaf_map);
    memset(words,0,(size_t)leaf_words*4);
    for(size_t i=0;i<n;++i) {
        const struct tb_node *x=&st.nodes[i];
        lean_object *edges=lean_alloc_sarray(1,(size_t)x->count*8,(size_t)x->count*8);
        uint8_t *p=lean_sarray_cptr(edges);
        for(uint32_t j=x->head;j!=TB_NONE;j=st.edges[j].next,p+=8) {
            tb_write32(p,st.edges[j].exponent); tb_write32(p+4,st.edges[j].child);
        }
        lean_object *reducer=lean_box(0);
        if(x->reducer!=TB_NONE) {
            reducer=lean_alloc_ctor(1,1,0); lean_ctor_set(reducer,0,lean_box(x->reducer));
            tb_write32(words+4*(size_t)x->reducer,(uint32_t)i);
        }
        lean_object *node=lean_alloc_ctor(0,3,0);
        lean_ctor_set(node,0,edges); lean_ctor_set(node,1,reducer); lean_ctor_set(node,2,lean_box(x->depth));
        out[i]=node;
    }
    free(st.nodes); free(st.edges);
    lean_dec(inputs);
    return lean_hex_groebner_build_commit(lean_box(variables),array,encoded,data,links,maximum,leaf_map,
        lean_uint64_to_nat(work),lean_uint64_to_nat(allocated),s);
portable:
    free(st.nodes); free(st.edges);
    lean_dec(inputs);
    lean_inc(context); lean_inc(limits); lean_inc(basis);
    return lean_hex_groebner_build_portable(context,limits,basis,s);
}

/* Native `ReducerIndex.collectPortable`: the depth-first divisor enumeration of
   `divisors`, read straight from the borrowed `index.nodes`.

   Fast range: scalar variables, monomial, maxWork and work; a scalar arity
   and a width of 1, 2 or 4 bytes from the exported `collectTable`; every
   visited node below `nodes.size` with a scalar depth; every branch's
   exponent read `(monomial*arity+depth)*width` inside the arena; and no visit
   or edge charge exceeding maxWork. Everywhere else, including every run that
   would exhaust (the reference then keeps its exact prefix) or reach an
   out-of-range `!` read, it passes all of its arguments to the exported
   `collectPortable`. Within the range this is `collect` with fuel
   `nodes.size`, stack `#[0]` and no result: pop, charge one visit, collect a
   leaf's reducer when `depth = variables`, otherwise charge the node's edge
   count and push in order every child whose label is at most the query's
   exponent at that depth. Counters are below 2^63 and each step adds below
   2^61, so no sum wraps. */
#define TC_INLINE 256
__attribute__((noinline))
LEAN_EXPORT lean_obj_res lean_hex_groebner_collect_divisors(b_lean_obj_arg variables_obj,
        b_lean_obj_arg index, b_lean_obj_arg table, b_lean_obj_arg monomial_obj,
        b_lean_obj_arg max_obj, b_lean_obj_arg work_obj) {
    uint32_t inline_stack[TC_INLINE];
    lean_object *inline_found[TC_INLINE];
    uint32_t *stack=inline_stack;
    lean_object **found=inline_found;
    size_t stack_cap=TC_INLINE,found_cap=TC_INLINE,sp=0,k=0;
    lean_inc(table);
    lean_object *shape=lean_hex_groebner_collect_table(table);
    if(!lean_is_scalar(variables_obj) || !lean_is_scalar(monomial_obj) || !lean_is_scalar(max_obj) ||
       !lean_is_scalar(work_obj)) goto portable;
    lean_object *arity_obj=lean_ctor_get(shape,0),*rest=lean_ctor_get(shape,1);
    lean_object *width_obj=lean_ctor_get(rest,0),*exponents_obj=lean_ctor_get(rest,1);
    if(!lean_is_scalar(arity_obj) || !lean_is_scalar(width_obj)) goto portable;
    uint64_t variables=lean_unbox(variables_obj),monomial=lean_unbox(monomial_obj);
    uint64_t max_work=lean_unbox(max_obj),work=lean_unbox(work_obj);
    uint64_t arity=lean_unbox(arity_obj),width=lean_unbox(width_obj);
    if(width!=1 && width!=2 && width!=4) goto portable;
    const uint8_t *exponents=lean_sarray_cptr(exponents_obj);
    /* Exponent indices below `slots` read whole words inside the arena. */
    uint64_t slots=lean_sarray_size(exponents_obj)/width;
    int based=!arity || monomial<=slots/arity;
    uint64_t base=based?monomial*arity:0;
    lean_object *nodes=lean_ctor_get(index,0);
    size_t n=lean_array_size(nodes);
    stack[sp++]=0;
    for(size_t fuel=n;fuel && sp;--fuel) {
        uint32_t node=stack[--sp];
        if(work+1>max_work) goto portable;
        ++work;
        if(node>=n) goto portable;
        lean_object *x=lean_array_get_core(nodes,node);
        lean_object *depth_obj=lean_ctor_get(x,2);
        if(!lean_is_scalar(depth_obj)) goto portable;
        uint64_t depth=lean_unbox(depth_obj);
        if(depth==variables) {
            lean_object *reducer=lean_ctor_get(x,1);
            if(lean_is_scalar(reducer)) continue;
            if(k==found_cap) {
                lean_object **next=malloc(2*found_cap*sizeof(lean_object*));
                if(!next) goto portable;
                memcpy(next,found,k*sizeof(lean_object*));
                if(found!=inline_found) free(found);
                found=next; found_cap*=2;
            }
            found[k++]=lean_ctor_get(reducer,0);
            continue;
        }
        if(!based || depth>=slots-base) goto portable;
        uint64_t exponent=tb_read(exponents+(base+depth)*width,(unsigned)width);
        lean_object *edges=lean_ctor_get(x,0);
        size_t count=lean_sarray_size(edges)/8;
        if(work+count>max_work) goto portable;
        work+=count;
        if(sp+count>stack_cap) {
            size_t cap=2*stack_cap;
            while(cap<sp+count) cap*=2;
            uint32_t *next=malloc(cap*sizeof(uint32_t));
            if(!next) goto portable;
            memcpy(next,stack,sp*sizeof(uint32_t));
            if(stack!=inline_stack) free(stack);
            stack=next; stack_cap=cap;
        }
        const uint8_t *edge=lean_sarray_cptr(edges);
        for(size_t i=0;i<count;++i,edge+=8)
            if(tb_read(edge,4)<=exponent) stack[sp++]=(uint32_t)tb_read(edge+4,4);
    }
    lean_object *array=lean_alloc_array(k,k);
    lean_object **out=lean_array_cptr(array);
    for(size_t i=0;i<k;++i) {lean_inc(found[i]); out[i]=found[i];}
    if(stack!=inline_stack) free(stack);
    if(found!=inline_found) free(found);
    lean_dec(shape);
    lean_object *ok=lean_alloc_ctor(1,1,0);
    lean_ctor_set(ok,0,array);
    lean_object *pair=lean_alloc_ctor(0,2,0);
    lean_ctor_set(pair,0,ok); lean_ctor_set(pair,1,lean_uint64_to_nat(work));
    return pair;
portable:
    if(stack!=inline_stack) free(stack);
    if(found!=inline_found) free(found);
    lean_dec(shape);
    lean_inc(variables_obj); lean_inc(index); lean_inc(table);
    lean_inc(monomial_obj); lean_inc(max_obj); lean_inc(work_obj);
    return lean_hex_groebner_collect_portable(variables_obj,index,table,monomial_obj,max_obj,work_obj);
}

/* Native `ReducerIndex.leafMap`: the little-endian u32 word `leaves[r]` is the
   last node whose reducer is `r`, or zero, for every `r` up to the largest
   reducer. One pass over the borrowed nodes finds that size, a zeroed
   ByteArray of four bytes per identifier is allocated, and a second pass
   writes each reducer's node, in node order so a later node wins as in
   `leafMapFrom`. Node identifiers are written modulo 2^32, as `Packed.set .u32`
   does. Every reducer below 2^32 is in range; any other reducer (a larger or
   big natural) passes the nodes to the exported `leafMap` reference.
   Layouts (object fields): DivisorNode (edges, reducer, depth); Option Nat is
   `lean_box(0)` or a one-field constructor. */
__attribute__((noinline))
LEAN_EXPORT lean_obj_res lean_hex_groebner_leaf_map(b_lean_obj_arg nodes) {
    size_t n=lean_array_size(nodes);
    lean_object **cell=lean_array_cptr(nodes);
    uint64_t size=0;
    for(size_t i=0;i<n;++i) {
        lean_object *reducer=lean_ctor_get(cell[i],1);
        if(lean_is_scalar(reducer)) continue;
        lean_object *value=lean_ctor_get(reducer,0);
        if(!lean_is_scalar(value) || lean_unbox(value)>=((uint64_t)1<<32)) {
            lean_inc(nodes);
            return lean_hex_groebner_leaf_map_portable(nodes);
        }
        uint64_t r=lean_unbox(value);
        if(r>=size) size=r+1;
    }
    lean_object *words=lean_alloc_sarray(1,(size_t)size*4,(size_t)size*4);
    uint8_t *p=lean_sarray_cptr(words);
    memset(p,0,(size_t)size*4);
    for(size_t i=0;i<n;++i) {
        lean_object *reducer=lean_ctor_get(cell[i],1);
        if(!lean_is_scalar(reducer)) tb_write32(p+4*lean_unbox(lean_ctor_get(reducer,0)),(uint32_t)i);
    }
    return words;
}
