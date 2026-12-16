/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Kim Morrison */
/* Self-test of the reducer-index build (`trie_build.c`) against an independent
   model of `ReducerIndex.build`: the insertion loop with its per-coordinate
   and per-element work and per-edge bytes, `priorities` (LIFO leaf order and a
   stable sort by size, then degree descending), `encode`'s lower bounds and
   node records, and its no-view conditions (more than 4096 variables, more
   than 2^20 nodes, a charge one unit or byte too large). Every width, zero and
   partial-word supports, duplicate leading monomials, cached degrees that
   disagree with the exponents, and every input outside the fast range, which
   must reach the portable definition (stubbed here) with all of its arguments.
   The exported `buildInputs` and `buildCommit` are stubbed too: the first
   returns the case's inputs, the second records what the build returns. */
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
static lean_object *committed_nodes,*committed_data,*committed_links;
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
        lean_obj_arg data, lean_obj_arg links, uint64_t maximum, lean_obj_arg work, lean_obj_arg allocated,
        lean_obj_arg s) {
    require(s==the_workspace && lean_is_scalar(variables) && lean_is_scalar(work) && lean_is_scalar(allocated),
        "commit arguments");
    ++commit_calls;
    committed_variables=lean_unbox(variables); committed_nodes=nodes; committed_encoded=encoded;
    committed_data=data; committed_links=links; committed_maximum=maximum;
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
            uint64_t key=0,priority=rank[i],leading=0;
            if(x->reducer>=0) {
                if((size_t)x->reducer>=nb || priority==0) {none=1; break;}
                leading=items[x->reducer].leading;
                key=(uint64_t)x->reducer+1;
                if(leading>m->maximum) m->maximum=leading;
            }
            uint64_t words[6]={x->depth,m->link_bytes/8,x->count,key,priority,leading};
            for(unsigned w=0;w<6;++w) {put_le(m->data+m->data_bytes,4,words[w]); m->data_bytes+=4;}
            for(size_t j=0;j<x->count;++j) {
                put_le(m->links+m->link_bytes,4,x->exponent[j]); put_le(m->links+m->link_bytes+4,4,x->child[j]);
                m->link_bytes+=8;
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
    if(commit_calls) {lean_dec(committed_nodes); lean_dec(committed_data); lean_dec(committed_links);}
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

int main(void) {
    lean_initialize_runtime_module();
    random_cases();
    format_limits();
    require(total_portable>500 && total_views>500 && total_plain>500,"outcome coverage");
    printf("trie_build_selftest: ok (%u portable, %u views, %u without a view)\n",
        total_portable,total_views,total_plain);
    return 0;
}
