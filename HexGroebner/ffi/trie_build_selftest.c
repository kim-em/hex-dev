/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the reducer-index build (`trie_build.c`) against an independent
   model of `ReducerIndex.build`: the insertion loop with its per-coordinate
   and per-element work and per-edge bytes, `priorities` (LIFO leaf order and a
   stable sort by size, then degree descending), `encode`'s lower bounds,
   the largest key below each branch, node records and edges sorted by exponent, and its no-view conditions (more than 4096 variables, more
   than 2^20 nodes, a charge one unit or byte too large). Every width, zero and
   partial-word supports, duplicate leading monomials, cached degrees that
   disagree with the exponents, and every input outside the fast range, which
   must reach the portable definition (stubbed here) with all of its arguments.
   The exported `buildInputs` and `buildCommit` are stubbed too: the first
   returns the case's inputs, the second records what the build returns,
   including the nodes' leaf map.

   The divisor enumeration `lean_hex_groebner_collect_divisors` is checked
   against an independent model of `collect` over random node arrays: random
   depths, labels, children (including out-of-range and repeated ones, so
   fuel matters), reducers (including big naturals), widths, arenas (including
   short ones) and work allowances on both sides of the exact charge. Every
   input outside its fast range, every exhaustion and every out-of-range read
   must reach the stubbed `collectPortable` with all of its arguments.

   The leaf map `lean_hex_groebner_leaf_map` is checked against an independent
   model of `leafMap` over random node arrays: no reducer, repeated reducers
   (the last node wins), a reducer at the root and at the last node, and
   reducers of exactly 2^32 or big naturals, which must reach the stubbed
   `leafMap` reference with the borrowed nodes. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
#include "trie_build.c"

static uint64_t state=0x9e3779b97f4a7c15ULL;
static uint64_t next_random(void) {
    state^=state<<13; state^=state>>7; state^=state<<17;
    return state;
}
static uint64_t below(uint64_t n) {return n?next_random()%n:0;}

static void require(int condition, const char *message) {
    if(!condition) {fprintf(stderr,"trie_build_selftest: %s\n",message); exit(1);}
}

/* ---- One case: the table, the basis and the counters. ---- */
struct item {uint64_t leading; size_t support_bytes;};
struct table {
    uint64_t variables,arity,count; unsigned width;
    uint8_t *exponents,*metadata; size_t exponent_bytes,metadata_bytes;
};
struct counters {uint64_t work,allocated,table_bytes,work_limit,byte_limit;};

static lean_object *the_inputs,*the_context,*the_limits,*the_basis,*the_workspace;
static unsigned input_calls,portable_calls,commit_calls;
/* Outcome totals: portable runs, views and committed runs without a view. */
static unsigned total_portable,total_views,total_plain;
static lean_object *committed_nodes,*committed_data,*committed_links,*committed_leaves;
static uint8_t committed_encoded;
static uint64_t committed_maximum,committed_work,committed_allocated,committed_variables;

lean_object *lean_hex_groebner_build_inputs(lean_obj_arg context, lean_obj_arg limits, lean_obj_arg s) {
    require(context==the_context && limits==the_limits && s==the_workspace,"inputs arguments");
    ++input_calls;
    lean_dec(context); lean_dec(limits); lean_dec(s);
    lean_inc(the_inputs);
    return the_inputs;
}

lean_object *lean_hex_groebner_build_portable(lean_obj_arg context, lean_obj_arg limits,
        lean_obj_arg basis, lean_obj_arg s) {
    require(context==the_context && limits==the_limits && basis==the_basis && s==the_workspace,
        "portable arguments");
    ++portable_calls;
    lean_dec(context); lean_dec(limits); lean_dec(basis); lean_dec(s);
    return lean_box(7);
}

lean_object *lean_hex_groebner_build_commit(lean_obj_arg variables, lean_obj_arg nodes, uint8_t encoded,
        lean_obj_arg data, lean_obj_arg links, uint64_t maximum, lean_obj_arg leaves, lean_obj_arg work,
        lean_obj_arg allocated, lean_obj_arg s) {
    require(s==the_workspace && lean_is_scalar(variables) && lean_is_scalar(work) && lean_is_scalar(allocated),
        "commit arguments");
    ++commit_calls;
    committed_variables=lean_unbox(variables); committed_nodes=nodes; committed_encoded=encoded;
    committed_data=data; committed_links=links; committed_maximum=maximum; committed_leaves=leaves;
    committed_work=lean_unbox(work); committed_allocated=lean_unbox(allocated);
    lean_dec(s);
    return lean_box(9);
}

static lean_object *bytes_of(const uint8_t *data, size_t size) {
    lean_object *out=lean_alloc_sarray(1,size,size);
    if(size) memcpy(lean_sarray_cptr(out),data,size);
    return out;
}

static uint64_t get_le(const uint8_t *p, unsigned width) {
    uint64_t v=0;
    for(unsigned k=0;k<width;++k) v|=(uint64_t)p[k]<<(8*k);
    return v;
}
static void put_le(uint8_t *p, unsigned width, uint64_t v) {
    for(unsigned k=0;k<width;++k) p[k]=(uint8_t)(v>>(8*k));
}

/* ---- Independent model of the reference. ---- */
struct mnode {uint64_t *exponent,*child; size_t count,cap; uint64_t depth; int64_t reducer;};
struct model {
    int portable; struct mnode *node; size_t n,cap;
    int encoded; uint8_t *data,*links; size_t data_bytes,link_bytes; uint64_t maximum,work,allocated;
};

static uint64_t size_of(const struct item *items, size_t r) {return items[r].support_bytes/4;}

static void model_free(struct model *m) {
    for(size_t i=0;i<m->n;++i) {free(m->node[i].exponent); free(m->node[i].child);}
    free(m->node); free(m->data); free(m->links);
    memset(m,0,sizeof *m);
}

static size_t model_push(struct model *m, uint64_t depth) {
    if(m->n==m->cap) {
        m->cap=m->cap?2*m->cap:16;
        m->node=realloc(m->node,m->cap*sizeof(struct mnode));
        require(m->node!=NULL,"model allocation");
    }
    m->node[m->n]=(struct mnode){NULL,NULL,0,0,depth,-1};
    return m->n++;
}

static void edge_push(struct mnode *x, uint64_t exponent, uint64_t child) {
    if(x->count==x->cap) {
        x->cap=x->cap?2*x->cap:2;
        x->exponent=realloc(x->exponent,x->cap*8); x->child=realloc(x->child,x->cap*8);
        require(x->exponent && x->child,"model edge allocation");
    }
    x->exponent[x->count]=exponent; x->child[x->count]=child; ++x->count;
}

struct mleaf {uint64_t node,size,degree;};
/* `a` goes before `b` exactly when the reference comparator holds. */
static int before(const struct mleaf *a, const struct mleaf *b) {
    return a->size<b->size || (a->size==b->size && a->degree>=b->degree);
}
/* Stable top-down merge sort over the reference comparator. */
static void merge_sort(struct mleaf *a, struct mleaf *scratch, size_t n) {
    if(n<2) return;
    size_t h=n/2;
    merge_sort(a,scratch,h); merge_sort(a+h,scratch,n-h);
    size_t i=0,j=h,k=0;
    while(i<h && j<n) scratch[k++]=before(&a[i],&a[j])?a[i++]:a[j++];
    while(i<h) scratch[k++]=a[i++];
    while(j<n) scratch[k++]=a[j++];
    memcpy(a,scratch,n*sizeof *a);
}

static unsigned floor_log2(uint64_t x) {unsigned k=0; while(x>1) {x/=2; ++k;} return k;}

/* A branch's leading word: the largest reducer key (reducer plus one) of a leaf
   below it, or zero. */
static uint64_t model_newest(const struct model *m, size_t i) {
    const struct mnode *x=&m->node[i];
    if(x->reducer>=0) return (uint64_t)x->reducer+1;
    uint64_t top=0;
    for(size_t j=0;j<x->count;++j) {uint64_t k=model_newest(m,x->child[j]); if(k>top) top=k;}
    return top;
}
static void model_encode(struct model *m, const struct table *t, const struct item *items, size_t nb) {
    size_t n=m->n;
    uint64_t *rank=calloc(n,8);
    uint64_t *pending=malloc((n+1)*8);
    struct mleaf *leaves=malloc((n+1)*sizeof(struct mleaf)),*scratch=malloc((n+1)*sizeof(struct mleaf));
    require(rank && pending && leaves && scratch,"model encode allocation");
    size_t sp=0,count=0;
    pending[sp++]=0;
    for(size_t step=0;step<n;++step) {
        if(!sp) break;
        uint64_t node=pending[--sp];
        struct mnode *x=&m->node[node];
        if(x->reducer>=0) {
            uint64_t leading=items[x->reducer].leading;
            leaves[count++]=(struct mleaf){node,size_of(items,(size_t)x->reducer),
                get_le(t->metadata+24*leading,8)};
        }
        for(size_t k=0;k<x->count;++k) pending[sp++]=x->child[k];
    }
    merge_sort(leaves,scratch,count);
    for(size_t i=0;i<count;++i) rank[leaves[i].node]=i+1;
    int none=0;
    for(size_t k=0;k<n && !none;++k) {
        size_t i=n-1-k;
        if(m->node[i].reducer>=0) continue;
        uint64_t lower=0;
        for(size_t j=0;j<m->node[i].count;++j) {
            uint64_t child=m->node[i].child[j];
            if(child<=i || child>=n || !rank[child]) {none=1; break;}
            if(!lower || rank[child]<lower) lower=rank[child];
        }
        rank[i]=lower;
    }
    if(!none) {
        size_t e=0;
        for(size_t i=0;i<n;++i) e+=m->node[i].count;
        m->data=malloc(n*24+1); m->links=malloc(e*8+1);
        m->data_bytes=0; m->link_bytes=0; m->maximum=0;
        for(size_t i=0;i<n && !none;++i) {
            struct mnode *x=&m->node[i];
            uint64_t key=0,priority=rank[i],leading=model_newest(m,i);
            if(x->reducer>=0) {
                if((size_t)x->reducer>=nb || priority==0) {none=1; break;}
                leading=items[x->reducer].leading;
                key=(uint64_t)x->reducer+1;
                if(leading>m->maximum) m->maximum=leading;
            }
            uint64_t words[6]={x->depth,m->link_bytes/8,x->count,key,priority,leading};
            for(unsigned w=0;w<6;++w) {put_le(m->data+m->data_bytes,4,words[w]); m->data_bytes+=4;}
            /* Edges by increasing exponent: emit the least exponent above the last. */
            uint64_t last=0;
            for(size_t emitted=0;emitted<x->count;++emitted) {
                size_t pick=x->count;
                for(size_t j=0;j<x->count;++j)
                    if((!emitted || x->exponent[j]>last) && (pick==x->count || x->exponent[j]<x->exponent[pick])) pick=j;
                put_le(m->links+m->link_bytes,4,x->exponent[pick]); put_le(m->links+m->link_bytes+4,4,x->child[pick]);
                m->link_bytes+=8; last=x->exponent[pick];
            }
        }
    }
    m->encoded=!none;
    free(rank); free(pending); free(leaves); free(scratch);
}

/* The reference run; `portable` marks every run the native build hands back. */
static void model_run(struct model *m, const struct table *t, const struct item *items, size_t nb,
        struct counters c) {
    memset(m,0,sizeof *m);
    unsigned w=t->width;
    if((w!=1 && w!=2 && w!=4) || t->exponent_bytes!=t->count*t->arity*w ||
       t->metadata_bytes!=t->count*24 || t->variables>t->arity) {m->portable=1; return;}
    model_push(m,0);
    uint64_t work=c.work,allocated=c.allocated;
    for(size_t r=0;r<nb;++r) {
        uint64_t size=size_of(items,r);
        if(!size) continue;
        uint64_t leading=items[r].leading;
        if(leading>=t->count) {m->portable=1; return;}
        size_t node=0;
        for(uint64_t coordinate=0;coordinate<t->variables;++coordinate) {
            uint64_t exponent=get_le(t->exponents+(leading*t->arity+coordinate)*w,w);
            size_t count=m->node[node].count;
            work+=count+1;
            if(work>c.work_limit) {m->portable=1; return;}
            size_t child=count;
            for(size_t k=0;k<count;++k) if(m->node[node].exponent[k]==exponent) {child=k; break;}
            if(child<count) {node=m->node[node].child[child]; continue;}
            allocated+=8;
            if(allocated+c.table_bytes>c.byte_limit) {m->portable=1; return;}
            size_t id=m->n;
            edge_push(&m->node[node],exponent,id);
            model_push(m,coordinate+1);
            node=id;
        }
        work+=1;
        if(work>c.work_limit) {m->portable=1; return;}
        int64_t old=m->node[node].reducer;
        if(old<0 || size<size_of(items,(size_t)old)) m->node[node].reducer=(int64_t)r;
    }
    size_t n=m->n,e=0,leaves=0;
    for(size_t i=0;i<n;++i) {e+=m->node[i].count; leaves+=m->node[i].reducer>=0;}
    if(t->variables<=4096 && n<=1048576 && e+1==n) {
        uint64_t charge=16*(n+e+1)+leaves*floor_log2(leaves+1),bytes=n*24+e*8;
        if(!(work+charge>c.work_limit || allocated+c.table_bytes+bytes>c.byte_limit)) {
            work+=charge; allocated+=bytes;
            model_encode(m,t,items,nb);
        }
    }
    m->work=work; m->allocated=allocated;
}

/* ---- Running the native build on Lean objects. ---- */
static lean_object *make_basis(const struct item *items, size_t nb) {
    lean_object *basis=lean_alloc_array(nb,nb);
    for(size_t r=0;r<nb;++r) {
        uint8_t *support=calloc(items[r].support_bytes+1,1);
        require(support!=NULL,"support allocation");
        if(items[r].support_bytes>=4) put_le(support,4,items[r].leading);
        for(size_t k=4;k<items[r].support_bytes;++k) support[k]=(uint8_t)next_random();
        lean_object *polynomial=lean_alloc_ctor(0,2,0);
        lean_ctor_set(polynomial,0,bytes_of(support,items[r].support_bytes));
        lean_ctor_set(polynomial,1,bytes_of(support,0));
        lean_object *element=lean_alloc_ctor(0,2,0);
        lean_ctor_set(element,0,polynomial); lean_ctor_set(element,1,lean_box(r));
        lean_array_cptr(basis)[r]=element;
        free(support);
    }
    return basis;
}

static lean_object *nat_of(uint64_t v, int big) {
    return big?lean_cstr_to_nat("100000000000000000000000"):lean_uint64_to_nat(v);
}

/* `big` selects one input field to replace by a non-scalar natural. */
static lean_object *make_inputs(const struct table *t, struct counters c, int big) {
    lean_object *in=lean_alloc_ctor(0,11,0);
    lean_ctor_set(in,0,nat_of(t->variables,big==0)); lean_ctor_set(in,1,nat_of(t->arity,big==1));
    lean_ctor_set(in,2,nat_of(t->count,big==2)); lean_ctor_set(in,3,nat_of(t->width,big==3));
    lean_ctor_set(in,4,bytes_of(t->exponents,t->exponent_bytes));
    lean_ctor_set(in,5,bytes_of(t->metadata,t->metadata_bytes));
    lean_ctor_set(in,6,nat_of(c.work,big==6)); lean_ctor_set(in,7,nat_of(c.allocated,big==7));
    lean_ctor_set(in,8,nat_of(c.table_bytes,big==8)); lean_ctor_set(in,9,nat_of(c.work_limit,big==9));
    lean_ctor_set(in,10,nat_of(c.byte_limit,big==10));
    return in;
}

static void compare(const struct model *m, const char *label) {
    if(m->portable) {
        require(portable_calls==1 && commit_calls==0,label);
        return;
    }
    require(portable_calls==0 && commit_calls==1,label);
    require(committed_work==m->work && committed_allocated==m->allocated,"committed counters");
    require(lean_array_size(committed_nodes)==m->n,"node count");
    for(size_t i=0;i<m->n;++i) {
        lean_object *node=lean_array_get_core(committed_nodes,i);
        require(lean_ctor_num_objs(node)==3,"node layout");
        lean_object *edges=lean_ctor_get(node,0),*reducer=lean_ctor_get(node,1),*depth=lean_ctor_get(node,2);
        const struct mnode *x=&m->node[i];
        require(lean_sarray_size(edges)==x->count*8,"edge bytes");
        for(size_t k=0;k<x->count;++k) {
            const uint8_t *p=lean_sarray_cptr(edges)+8*k;
            require(get_le(p,4)==x->exponent[k] && get_le(p+4,4)==x->child[k],"edge record");
        }
        require(lean_unbox(depth)==x->depth,"depth");
        if(x->reducer<0) require(lean_is_scalar(reducer) && lean_unbox(reducer)==0,"reducer none");
        else require(!lean_is_scalar(reducer) && lean_ptr_tag(reducer)==1 &&
            lean_unbox(lean_ctor_get(reducer,0))==(uint64_t)x->reducer,"reducer some");
    }
    /* `leafMap`: for each identifier up to the largest reducer, its last node or zero. */
    size_t words=0;
    for(size_t i=0;i<m->n;++i) if(m->node[i].reducer>=0 && (size_t)m->node[i].reducer+1>words)
        words=(size_t)m->node[i].reducer+1;
    require(lean_sarray_size(committed_leaves)==4*words,"leaf map bytes");
    uint64_t *leaf=calloc(words?words:1,sizeof(uint64_t));
    require(leaf!=NULL,"leaf model allocation");
    for(size_t i=0;i<m->n;++i) if(m->node[i].reducer>=0) leaf[m->node[i].reducer]=i;
    for(size_t r=0;r<words;++r)
        require(get_le(lean_sarray_cptr(committed_leaves)+4*r,4)==leaf[r],"leaf map record");
    free(leaf);
    require(committed_encoded==(uint8_t)m->encoded,"encoded flag");
    if(m->encoded) {
        require(lean_sarray_size(committed_data)==m->data_bytes &&
            !memcmp(lean_sarray_cptr(committed_data),m->data,m->data_bytes),"node records");
        require(lean_sarray_size(committed_links)==m->link_bytes &&
            !memcmp(lean_sarray_cptr(committed_links),m->links,m->link_bytes),"edge payload");
        require(committed_maximum==m->maximum,"maximum leading");
    }
}

/* Run one case natively and against the model. Returns the model's run. */
static void run_case(const struct table *t, const struct item *items, size_t nb, struct counters c,
        int big, struct model *m, const char *label) {
    the_inputs=make_inputs(t,c,big);
    the_basis=make_basis(items,nb);
    the_context=lean_alloc_ctor(0,0,1); the_limits=lean_alloc_ctor(0,0,1);
    the_workspace=lean_alloc_ctor(0,0,1);
    lean_inc(the_workspace);
    input_calls=portable_calls=commit_calls=0;
    lean_object *out=lean_hex_groebner_build_trie(the_context,the_limits,the_basis,the_workspace);
    require(input_calls==1,"inputs read once");
    require(lean_is_exclusive(the_context) && lean_is_exclusive(the_limits) && lean_is_exclusive(the_basis),
        "borrowed arguments released");
    require(lean_is_exclusive(the_workspace),"workspace consumed");
    require(lean_is_exclusive(the_inputs),"inputs released");
    if(big>=0) {
        struct model skip={0}; skip.portable=1; *m=skip;
    } else model_run(m,t,items,nb,c);
    compare(m,label);
    if(m->portable) ++total_portable; else if(m->encoded) ++total_views; else ++total_plain;
    require(lean_unbox(out)==(m->portable?7u:9u),"returned outcome");
    if(commit_calls) {
        lean_dec(committed_nodes); lean_dec(committed_data); lean_dec(committed_links); lean_dec(committed_leaves);
    }
    lean_dec(the_inputs); lean_dec(the_basis); lean_dec(the_context); lean_dec(the_limits);
    lean_dec(the_workspace);
}

static void table_new(struct table *t, uint64_t variables, uint64_t arity, uint64_t count, unsigned width,
        uint64_t spread) {
    t->variables=variables; t->arity=arity; t->count=count; t->width=width;
    t->exponent_bytes=count*arity*width; t->metadata_bytes=count*24;
    t->exponents=calloc(t->exponent_bytes+1,1); t->metadata=calloc(t->metadata_bytes+1,1);
    require(t->exponents && t->metadata,"table allocation");
    uint64_t top=width==1?0xff:width==2?0xffff:0xffffffffULL;
    for(uint64_t i=0;i<count*arity;++i) {
        uint64_t v=below(spread);
        if(!below(17)) v=top-below(2);
        put_le(t->exponents+i*width,width,v);
    }
    /* Cached degrees are data: only a few agree with the exponents. */
    for(uint64_t i=0;i<count;++i) {
        put_le(t->metadata+24*i,8,below(6));
        put_le(t->metadata+24*i+8,8,next_random());
        put_le(t->metadata+24*i+16,8,next_random());
    }
}
static void table_free(struct table *t) {free(t->exponents); free(t->metadata);}

static struct item *items_new(size_t nb, uint64_t count, int outside) {
    struct item *items=malloc((nb+1)*sizeof(struct item));
    require(items!=NULL,"item allocation");
    for(size_t r=0;r<nb;++r) {
        static const size_t sizes[]={0,1,2,3,4,5,7,8,9,12,16,17,20};
        items[r].support_bytes=sizes[below(sizeof sizes/sizeof sizes[0])];
        items[r].leading=below(count);
    }
    if(outside && nb) {items[below(nb)].leading=count+below(3); items[0].support_bytes=8;}
    return items;
}

/* Random tables, bases and limits around every exhaustion boundary. */
static void random_cases(void) {
    static const unsigned widths[]={1,2,4};
    for(unsigned iter=0;iter<4000;++iter) {
        unsigned width=widths[below(3)];
        uint64_t arity=below(7),variables=below(5)?arity:below(arity+1),count=1+below(14);
        if(!below(50)) variables=arity+1;
        struct table t;
        table_new(&t,variables,arity,count,width,1+below(4));
        if(!below(60)) t.exponent_bytes-=t.exponent_bytes?1:0;
        if(!below(60)) t.metadata_bytes-=1;
        if(!below(60)) t.width=3;
        size_t nb=below(12);
        struct item *items=items_new(nb,count,!below(25));
        struct counters c={below(1000),below(1000),below(5000),UINT64_C(1)<<62,UINT64_C(1)<<62};
        struct model full;
        model_run(&full,&t,items,nb,c);
        if(!full.portable) {
            /* The build's own total, with and without the encode charge. */
            uint64_t total=full.work,bytes=full.allocated;
            switch(below(6)) {
            case 0: c.work_limit=total; break;
            case 1: c.work_limit=total-1; break;
            case 2: c.byte_limit=bytes+c.table_bytes; break;
            case 3: c.byte_limit=bytes+c.table_bytes-1; break;
            case 4: c.work_limit=c.work+below(total-c.work+1); break;
            default: c.byte_limit=c.allocated+c.table_bytes+below(bytes-c.allocated+1); break;
            }
        }
        model_free(&full);
        struct model m;
        run_case(&t,items,nb,c,-1,&m,"random case");
        model_free(&m);
        if(!below(20)) {
            static const int fields[]={0,1,2,3,6,7,8,9,10};
            run_case(&t,items,nb,c,fields[below(9)],&m,"non-scalar input");
            model_free(&m);
        }
        free(items); table_free(&t);
    }
}

/* Too many variables and too many nodes give no view without charging. */
static void format_limits(void) {
    struct model m;
    struct table t;
    table_new(&t,4097,4097,3,1,2);
    struct item items[3]={{0,4},{1,8},{2,4}};
    struct counters c={0,0,0,UINT64_C(1)<<62,UINT64_C(1)<<62};
    run_case(&t,items,3,c,-1,&m,"4097 variables");
    require(!m.encoded && !committed_encoded,"no view beyond 4096 variables");
    model_free(&m);
    table_free(&t);
    table_new(&t,4096,4096,2,2,3);
    run_case(&t,items,2,c,-1,&m,"4096 variables");
    require(m.encoded,"view at 4096 variables");
    model_free(&m);
    table_free(&t);
    /* 2^18 leaves on 18 binary columns and two zero columns give 2^20-1
       nodes. One more leaf differing in the last column reaches exactly 2^20
       nodes; one differing in the column before passes it by one. */
    for(unsigned extra=1;extra<=2;++extra) {
        uint64_t base=UINT64_C(1)<<18,leaves=base+1,arity=20;
        table_new(&t,arity,arity,leaves,1,1);
        for(uint64_t i=0;i<leaves;++i)
            for(uint64_t k=0;k<arity;++k) t.exponents[i*arity+k]=(uint8_t)(k<18 && i<base?(i>>k)&1:0);
        t.exponents[base*arity+(extra==1?19:18)]=1;
        struct item *many=malloc(leaves*sizeof(struct item));
        require(many!=NULL,"item allocation");
        for(uint64_t i=0;i<leaves;++i) many[i]=(struct item){i,4};
        run_case(&t,many,leaves,c,-1,&m,"format node cap");
        require(m.n==(UINT64_C(1)<<20)+(extra==1?0:1),"node count");
        require(m.encoded==(extra==1) && committed_encoded==(extra==1),"no view beyond 2^20 nodes");
        model_free(&m);
        free(many); table_free(&t);
    }
}

/* ---- Divisor enumeration. ---- */
static lean_object *the_shape,*the_collect_args[6];
static unsigned shape_calls,collect_portable_calls;

lean_object *lean_hex_groebner_collect_table(lean_obj_arg table) {
    require(table==the_collect_args[2],"table argument");
    ++shape_calls;
    lean_dec(table);
    lean_inc(the_shape);
    return the_shape;
}

lean_object *lean_hex_groebner_collect_portable(lean_obj_arg variables, lean_obj_arg index,
        lean_obj_arg table, lean_obj_arg monomial, lean_obj_arg max_work, lean_obj_arg work) {
    lean_object *args[6]={variables,index,table,monomial,max_work,work};
    for(int i=0;i<6;++i) {
        require(args[i]==the_collect_args[i],"collect portable arguments");
        lean_dec(args[i]);
    }
    ++collect_portable_calls;
    return lean_box(11);
}

struct cnode {uint64_t depth; int big_depth; uint32_t *label,*child; size_t count; int has; uint64_t reducer; int big_reducer;};

/* The model: 1 and the result on completion, 0 where `collectPortable` must run. */
static int model_collect(const struct cnode *node, size_t n, uint64_t variables, uint64_t arity,
        unsigned width, const uint8_t *arena, size_t arena_bytes, uint64_t monomial,
        uint64_t max_work, uint64_t *work, size_t **result, size_t *k) {
    size_t cap=1,sp=1,rcap=1;
    uint64_t *stack=malloc(sizeof(uint64_t)),w=*work;
    *result=malloc(sizeof(size_t)); *k=0;
    require(stack && *result,"model allocation");
    stack[0]=0;
    int ok=1;
    for(size_t visit=0;visit<n;++visit) {
        if(!sp) break;
        uint64_t id=stack[--sp];
        if(w+1>max_work || id>=n || node[id].big_depth) {ok=0; break;}
        w+=1;
        const struct cnode *x=&node[id];
        if(x->depth==variables) {
            if(x->has) {
                if(*k==rcap) {rcap*=2; *result=realloc(*result,rcap*sizeof(size_t)); require(*result!=NULL,"model");}
                (*result)[(*k)++]=(size_t)id;
            }
            continue;
        }
        unsigned __int128 offset=((unsigned __int128)monomial*arity+x->depth)*width;
        if(offset+width>arena_bytes) {ok=0; break;}
        uint64_t exponent=get_le(arena+(size_t)offset,width);
        if(w+x->count>max_work) {ok=0; break;}
        w+=x->count;
        for(size_t i=0;i<x->count;++i) if(x->label[i]<=exponent) {
            if(sp==cap) {cap*=2; stack=realloc(stack,cap*sizeof(uint64_t)); require(stack!=NULL,"model");}
            stack[sp++]=x->child[i];
        }
    }
    free(stack);
    *work=w;
    return ok;
}

static unsigned collect_complete,collect_fallback,collect_found;

static void collect_case(void) {
    size_t n=1+below(below(4)?40:300);
    uint64_t variables=below(6),arity=variables+below(3);
    unsigned width=1u<<below(3);
    uint64_t count=1+below(8);
    struct cnode *node=calloc(n,sizeof(struct cnode));
    require(node!=NULL,"case allocation");
    int malformed=below(6)==0;
    /* A trie: node i>0 hangs below a random earlier branch, one level deeper.
       Malformed cases then perturb depths, edge counts and children. */
    for(size_t i=0;i<n;++i) {
        node[i].label=malloc(n*4); node[i].child=malloc(n*4);
        require(node[i].label && node[i].child,"case allocation");
    }
    for(size_t i=1;i<n;++i) {
        size_t parent=below(i);
        for(int tries=0;tries<8 && node[parent].depth>=variables;++tries) parent=below(i);
        struct cnode *p=&node[parent];
        node[i].depth=p->depth+1;
        p->label[p->count]=(uint32_t)(below(5)?below(4):below(UINT64_C(1)<<(8*width)));
        p->child[p->count++]=(uint32_t)i;
    }
    for(size_t i=0;i<n;++i) {
        struct cnode *x=&node[i];
        if(malformed && below(30)==0) x->depth=below(arity+3);
        x->big_depth=malformed && below(60)==0;
        if(malformed && below(10)==0) {
            x->label[x->count]=(uint32_t)below(3);
            x->child[x->count++]=(uint32_t)(below(3)?below(n):n+below(2));
        }
        if(below(300)==0 && x->count) x->child[below(x->count)]=UINT32_MAX-(uint32_t)below(2);
        x->has=x->depth==variables && below(4)!=0;
        x->reducer=below(1000); x->big_reducer=below(25)==0;
    }
    size_t arena_bytes=(size_t)(count*arity*width);
    if(below(10)==0 && arena_bytes) arena_bytes-=1+below(arena_bytes);
    uint8_t *arena=malloc(arena_bytes?arena_bytes:1);
    require(arena!=NULL,"case allocation");
    for(size_t i=0;i<arena_bytes;++i) arena[i]=(uint8_t)(below(3)?below(5):below(256));
    uint64_t monomial=below(4)?below(count):below(count+3);
    uint64_t work=below(3)?below(100):below(UINT64_C(1)<<40);
    /* The exact charge of a complete run, to place allowances around it. */
    size_t *expected,k;
    uint64_t probe=work;
    model_collect(node,n,variables,arity,width,arena,arena_bytes,monomial,UINT64_C(1)<<62,&probe,&expected,&k);
    free(expected);
    uint64_t charge=probe-work,max_work;
    switch(below(6)) {
    case 0: max_work=work+charge; break;
    case 1: max_work=work+charge-(charge?1:0); break;
    case 2: max_work=work+below(charge+1); break;
    case 3: max_work=work; break;
    default: max_work=work+charge+below(1000); break;
    }
    int big=below(30)==0?(int)below(4)+1:0;   /* which scalar argument is big */
    /* The objects. */
    lean_object *nodes=lean_alloc_array(n,n);
    lean_object **reducers=malloc(n*sizeof(lean_object*));
    require(reducers!=NULL,"case allocation");
    for(size_t i=0;i<n;++i) {
        const struct cnode *x=&node[i];
        lean_object *edges=lean_alloc_sarray(1,x->count*8,x->count*8);
        for(size_t j=0;j<x->count;++j) {
            put_le(lean_sarray_cptr(edges)+8*j,4,x->label[j]);
            put_le(lean_sarray_cptr(edges)+8*j+4,4,x->child[j]);
        }
        lean_object *reducer=lean_box(0);
        reducers[i]=NULL;
        if(x->has) {
            reducers[i]=nat_of(x->reducer,x->big_reducer);
            reducer=lean_alloc_ctor(1,1,0); lean_ctor_set(reducer,0,reducers[i]);
        }
        lean_object *o=lean_alloc_ctor(0,3,0);
        lean_ctor_set(o,0,edges); lean_ctor_set(o,1,reducer); lean_ctor_set(o,2,nat_of(x->depth,x->big_depth));
        lean_array_cptr(nodes)[i]=o;
    }
    lean_object *index=lean_alloc_ctor(0,2,0);
    lean_ctor_set(index,0,nodes); lean_ctor_set(index,1,lean_box(0));
    lean_object *table=lean_alloc_ctor(0,1,0);
    lean_ctor_set(table,0,lean_box(0));
    int big_arity=below(40)==0,big_width=below(40)==0;
    lean_object *rest=lean_alloc_ctor(0,2,0);
    lean_ctor_set(rest,0,nat_of(width,big_width)); lean_ctor_set(rest,1,bytes_of(arena,arena_bytes));
    the_shape=lean_alloc_ctor(0,2,0);
    lean_ctor_set(the_shape,0,nat_of(arity,big_arity)); lean_ctor_set(the_shape,1,rest);
    the_collect_args[0]=nat_of(variables,big==1); the_collect_args[1]=index; the_collect_args[2]=table;
    the_collect_args[3]=nat_of(monomial,big==2); the_collect_args[4]=nat_of(max_work,big==3);
    the_collect_args[5]=nat_of(work,big==4);
    unsigned before=collect_portable_calls,shapes=shape_calls;
    lean_object *out=lean_hex_groebner_collect_divisors(the_collect_args[0],the_collect_args[1],
        the_collect_args[2],the_collect_args[3],the_collect_args[4],the_collect_args[5]);
    require(shape_calls==shapes+1,"one table read");
    uint64_t model_work=work;
    int complete=!big && !big_arity && !big_width &&
        model_collect(node,n,variables,arity,width,arena,arena_bytes,monomial,max_work,&model_work,&expected,&k);
    if(big || big_arity || big_width) {expected=NULL; k=0;}
    if(!complete) {
        require(collect_portable_calls==before+1 && out==lean_box(11),"collect fallback");
        ++collect_fallback;
    } else {
        require(collect_portable_calls==before,"collect completes natively");
        require(!lean_is_scalar(out) && lean_obj_tag(out)==0,"collect pair");
        lean_object *ok=lean_ctor_get(out,0),*w=lean_ctor_get(out,1);
        require(lean_obj_tag(ok)==1 && lean_is_scalar(w) && lean_unbox(w)==model_work,"collect work");
        lean_object *array=lean_ctor_get(ok,0);
        require(lean_array_size(array)==k,"collect size");
        for(size_t i=0;i<k;++i) require(lean_array_get_core(array,i)==reducers[expected[i]],"collect order");
        ++collect_complete; collect_found+=(unsigned)k;
        lean_dec(out);
    }
    free(expected);
    for(int i=0;i<6;++i) lean_dec(the_collect_args[i]);
    lean_dec(the_shape);
    for(size_t i=0;i<n;++i) {free(node[i].label); free(node[i].child);}
    free(node); free(arena); free(reducers);
}

/* ---- Leaf map. ---- */
static lean_object *the_leaf_nodes;
static unsigned leaf_portable_calls,leaf_native,leaf_fallback;

lean_object *lean_hex_groebner_leaf_map_portable(lean_obj_arg nodes) {
    require(nodes==the_leaf_nodes,"leaf map portable argument");
    ++leaf_portable_calls;
    lean_dec(nodes);
    return lean_box(13);
}

/* Reducers: -1 for none, otherwise the value; `big` marks a big natural. */
static void leaf_case(void) {
    size_t n=below(5)==0?below(3):1+below(64);
    int64_t *reducer=malloc((n?n:1)*sizeof(int64_t));
    int *big=calloc(n?n:1,sizeof(int));
    require(reducer && big,"leaf allocation");
    uint64_t range=below(4)==0?2:1+below(3*n+2);
    int fallback=0;
    for(size_t i=0;i<n;++i) {
        reducer[i]=below(3)==0?-1:(int64_t)below(range);
        if(below(400)==0) reducer[i]=(int64_t)1<<32;
        if(below(400)==0) {big[i]=1; reducer[i]=0;}
    }
    if(n && below(4)==0) {reducer[0]=(int64_t)below(range); big[0]=0;}
    if(n && below(4)==0) {reducer[n-1]=(int64_t)below(range); big[n-1]=0;}
    for(size_t i=0;i<n;++i) if(big[i] || reducer[i]>=((int64_t)1<<32)) fallback=1;
    lean_object *nodes=lean_alloc_array(n,n);
    for(size_t i=0;i<n;++i) {
        lean_object *r=lean_box(0);
        if(reducer[i]>=0) {
            r=lean_alloc_ctor(1,1,0);
            lean_ctor_set(r,0,big[i]?lean_cstr_to_nat("123456789012345678901234567890"):
                lean_uint64_to_nat((uint64_t)reducer[i]));
        }
        lean_object *node=lean_alloc_ctor(0,3,0);
        lean_ctor_set(node,0,lean_alloc_sarray(1,0,0)); lean_ctor_set(node,1,r);
        lean_ctor_set(node,2,lean_box(below(5)));
        lean_array_cptr(nodes)[i]=node;
    }
    the_leaf_nodes=nodes; leaf_portable_calls=0;
    lean_object *out=lean_hex_groebner_leaf_map(nodes);
    require(lean_is_exclusive(nodes),"leaf nodes borrowed");
    if(fallback) {
        require(leaf_portable_calls==1 && lean_is_scalar(out) && lean_unbox(out)==13,"leaf map fallback");
        ++leaf_fallback;
    } else {
        require(leaf_portable_calls==0 && !lean_is_scalar(out),"leaf map native");
        uint64_t size=0;
        for(size_t i=0;i<n;++i) if(reducer[i]>=0 && (uint64_t)reducer[i]+1>size) size=(uint64_t)reducer[i]+1;
        uint32_t *expected=calloc(size?size:1,sizeof(uint32_t));
        require(expected!=NULL,"leaf model allocation");
        for(size_t i=0;i<n;++i) if(reducer[i]>=0) expected[reducer[i]]=(uint32_t)i;
        require(lean_sarray_size(out)==4*size,"leaf map size");
        for(uint64_t r=0;r<size;++r)
            require(get_le(lean_sarray_cptr(out)+4*r,4)==expected[r],"leaf map word");
        free(expected);
        lean_dec(out);
        ++leaf_native;
    }
    lean_dec(nodes);
    free(reducer); free(big);
}

int main(void) {
    lean_initialize_runtime_module();
    random_cases();
    format_limits();
    require(total_portable>500 && total_views>500 && total_plain>500,"outcome coverage");
    for(int i=0;i<40000;++i) collect_case();
    require(collect_complete>10000 && collect_fallback>5000 && collect_found>10000,"collect coverage");
    for(int i=0;i<40000;++i) leaf_case();
    require(leaf_native>20000 && leaf_fallback>1000,"leaf map coverage");
    printf("trie_build_selftest: ok (%u portable, %u views, %u without a view; "
        "collect %u complete, %u fallback; leaf map %u native, %u fallback)\n",
        total_portable,total_views,total_plain,collect_complete,collect_fallback,leaf_native,leaf_fallback);
    return 0;
}
