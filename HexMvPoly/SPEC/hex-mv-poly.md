# hex-mv-poly (computable multivariate polynomials, depends on hex-poly + hex-basic + hex-mod-arith)

Multivariate polynomials in a fixed number of variables, with a
distributed representation keyed on exponent vectors, canonical form,
and arithmetic that reduces in the kernel. It is Mathlib-free. The companion
`hex-mv-poly-theory` supplies `aeval` and the ring equivalence with
`MvPolynomial (Fin n) R`.

## Why this library exists

A Mathlib-free multivariate polynomial type, with a theory companion
supplying the correspondence. Two consumers drive the design. A third
input, the public surface of the existing implementations under
"Relationship to existing implementations", sets the capability bar the
API has to clear.

**The `sos` tactic.** [leanprover/sos](https://github.com/leanprover/sos)
implements Harrison's sum-of-squares decision procedure. Its
multivariate polynomial substrate depends on Mathlib, so `sos` inherits
a Mathlib dependency it does not otherwise need. This library removes
that.

Worth being precise about what that does and does not buy, because the
two steps are easy to conflate. It makes `sos` Mathlib-free apart from
its own statement layer, which is worth having on its own. It does not
by itself make `sos` admissible in Mathlib, since Mathlib cannot depend
on Hex either. The path is: migrate `sos` externally first, then either
upstream the core representation and the correspondence layer, or vendor
them as part of upstreaming `sos`. This SPEC serves the first step and
keeps the second possible.

The polynomial surface `sos` needs is small and entirely within scope:
ordered monomial iteration (`monomials`, `toList`, `support`, all used
as `for` sources), `coeff`, `totalDegree`, `monomial`, `C`, `X`, the
ring operations, `bind₁`, `BEq`, `Inhabited` on monomials, and `aeval`
with its homomorphism lemmas. The certificate check is a polynomial
identity on canonical forms, decided in the kernel. Everything except
`aeval` and the homomorphism lemmas belongs in the Mathlib-free layer.

The audited surface, with use counts, is under "Consumer surfaces"
below. Acceptance is two separate criteria: the `sos` search and
certificate code builds against the core, and the `sos` verifier builds
against the companion with its existing kernel certificate checks
passing unchanged.

**Later Hex work.** Multivariate gcd and squarefree decomposition,
multivariate factorization, Gröbner bases, rational-expression tactics,
and cylindrical algebraic decomposition all sit on this type. See
[future work](https://github.com/kim-em/hex-dev/blob/main/SPEC/future-work.md).

## Representation

```lean
namespace Hex

/-- Exponent vector for `n` variables. -/
abbrev Mono (n : Nat) := Vector Nat n

/-- A multivariate polynomial in `n` variables over `R`, as an array of
terms with nonzero coefficients, strictly increasing under `cmp`. -/
structure MvPoly (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [TransCmp cmp] [LawfulEqCmp cmp] where
  terms : Array (Mono n × R)
  sorted : MvPoly.Terms.Sorted cmp terms.toList
  nonzero : ∀ t ∈ terms.toList, t.2 ≠ 0
```

`Vector Nat n` has a `TransCmp`
instance for `compare`, so that comparator remains available for
ordinary compiled use. The named `lex` order below deliberately uses
the exposed list route instead, because direct `Vector.compare` does not
reduce in downstream kernel replay.

Fixed arity `n : Nat` with `Fin n`-indexed variables, matching what
every identified consumer uses. The Mathlib equivalence is therefore
`MvPoly n R cmp ≃+* MvPolynomial (Fin n) R`. A general index type would
have to carry an ordered finite encoding of itself through every
algorithm, and no consumer wants it.

A sorted term array rather than a search tree, because the tree's
per-term cost dominated the multivariate factorizer; see "Flat term
arrays" below. Ordered iteration gives the leading term in the monomial
order (the last entry), which every algorithm above the ring operations
needs. Strict sortedness and nonzero coefficients make the representation
canonical: every polynomial has exactly one, so two polynomials with equal
coefficient functions are equal (`ext`). The reference representation
remains the compiled-computation interface. Kernel certificate replay uses
the canonical list form specified below, exercised directly by the closed
certificate in `KernelTests.lean`. The Phase 4 reference/proxy probes are
separate benchmarks.

The strictly sorted term-list algorithms (lookup, insertion, merge,
sort-and-combine, binary search) and their laws live in
`HexMvPoly/Terms.lean`, in the `Hex.MvPoly.Terms` namespace, stated on
lists so that every law is proved once. Operations restore the canonical
form by construction, deleting a term whose coefficient cancels rather
than storing an explicit zero.

Equality does not come for free. `deriving DecidableEq` fails on a
structure with a proof field, so the instance compares `termsList`
under `[DecidableEq R]` and recovers structure equality by proof
irrelevance. Do not delegate to the derived `Array` equality: it routes
through an implementation whose module-boundary reduction must not
become part of the certificate path.

This matters because `HexPoly/Dense.lean` already documents that
`Array.instDecidableEq` delegates its nonempty case to a
non-`@[expose]` implementation whose body is unavailable downstream, so
`decide` and `rfl` on `DensePoly` equalities got stuck until the
instance was rerouted through `List` equality (see
`progress/lean4-array-decidableeq-module-repro.md`). `Mono n` is
`Vector Nat n`, which wraps an `Array`, so this library is exposed to
exactly the same hazard and the chosen instance has to be benchmarked
under module mode rather than assumed to reduce.

## The monomial order is an explicit argument

`cmp` is a parameter of the type, not a typeclass. A monomial admits
many orders and none of them is canonical, so a typeclass would be
resolving something that has no canonical answer, and instances would
have to be kept local to stop callers losing track of which order is in
scope. Algorithms need to change order on the same underlying type
anyway: grevlex for Gröbner-basis computation, lex for elimination.

The comparator is an explicit argument of every term-list algorithm,
so this costs nothing at the container level. It does mean that `+`,
`*`, and the ring instances are stated for a fixed `cmp`, and that a
change of order is a function `reorder : MvPoly n R cmp → MvPoly n R
cmp'` with a proof that it preserves `coeff`.

**Comparator laws come in three strengths, and the SPEC needs all
three.**

`TransCmp cmp` is what strict sortedness needs to determine a map at all.

`LawfulEqCmp cmp` is what makes it the *right* map. The term-list
algorithms treat `cmp a b = .eq` as key identity, so a merely transitive comparator may
identify distinct exponent vectors, silently merging `coeff a p` and
`coeff b p` and falsifying the equivalence with
`MvPolynomial (Fin n) R`. Every comparator appearing anywhere in this
library, including the target comparators of `reorder`, `rename`, and
`toUnivariate`, carries it. `Std` supplies both classes for
`List.compareLex compare`; the named vector comparators still need
instances, proved by transporting those laws through `Vector.toList`.

`IsMonomialOrder cmp` is what leading-term algorithms need, and it is
strictly more than a faithful total order:

```lean
class IsMonomialOrder {n : Nat} (cmp : Mono n → Mono n → Ordering) : Prop
    extends Std.TransCmp cmp, Std.LawfulEqCmp cmp where
  zero_le  : ∀ m, cmp Mono.zero m ≠ .gt
  mul_mono : ∀ a b c,
    cmp a b = cmp (Mono.mul a c) (Mono.mul b c)
  wf       : WellFounded (fun a b => cmp a b = .lt)
```

Multiplication compatibility and well-foundedness are what make
multivariate division terminate and normal forms unique, so Gröbner
work and `leadingTerm` require this class while storage-only operations
require only the first two. Supply named `lex`, `grlex`, and `grevlex`
comparators with their orientation documented, each with an
`IsMonomialOrder` instance. The Mathlib-free layer must prove the three
named instances: lex is a finite lexicographic product of the
well-founded order on `Nat`, and the graded orders use the degree order
followed by their tie-breaker. The well-foundedness field is
mathematically derivable in greater generality from Dickson's lemma, but
keeping it in the class makes termination available to algorithms
without reproving it at each use.

Block (product) orders are built from the same laws. `IsMonomialPreorder`
keeps transitivity, multiplication compatibility, minimality of the constant
monomial and well-foundedness but not antisymmetry; `Mono.onBlock start size
cmp` compares the restriction to one variable block by a lawful order and is
such a preorder, and `compareLex` of a monomial preorder with a monomial order
is a monomial order. Consecutive blocks therefore compose into lawful
elimination orders, and `Mono.FreeOf.of_block_le` records the
elimination property of a leading block.

## The monomial API

`Mono n` is not just a key type: Gröbner work, factorization, and the
recursive view all compute with exponent vectors directly, and those
operations should be specified here rather than improvised downstream.

```lean
namespace Hex.Mono

def zero : Mono n                                   -- the constant monomial
def unit (i : Fin n) : Mono n                       -- xᵢ
def mul (a b : Mono n) : Mono n                     -- pointwise addition
def scale (k : Nat) (m : Mono n) : Mono n           -- pointwise scaling
def dvd (a b : Mono n) : Bool                       -- pointwise ≤
def div (a b : Mono n) : Option (Mono n)            -- exact quotient, none if ¬ dvd
def lcm (a b : Mono n) : Mono n                     -- pointwise max
def gcd (a b : Mono n) : Mono n                     -- pointwise min
def degree (m : Mono n) : Nat                       -- total degree
def degreeOf (i : Fin n) (m : Mono n) : Nat
def support (m : Mono n) : List (Fin n)
def rename (f : Fin n → Fin k) (m : Mono n) : Mono k -- sum exponents in each fibre
def succAt (i : Fin n) (m : Mono n) : Mono n        -- mul m (unit i)
def splits (m : Mono n) : List (Mono n × Mono n)    -- pairs whose product is m
def prod [One R] [Mul R] (x : Fin n → R) (m : Mono n) : R
```

`mul` is the monoid operation the `mul_mono` field of `IsMonomialOrder`
refers to, so the class and this API have to agree on it. State
`IsMonomialOrder` in terms of `Mono.mul` rather than a bare `+`. The
laws worth naming are that `dvd` agrees with the existence of an exact
quotient, that `div` is a left inverse of `mul` on the divisible case,
`mul_assoc`, `mul_comm`, the scale/unit decomposition, `degree_mul`,
`rename_mul`, `splits_mem_iff`, `splits_nodup`, and the `lcm`/`gcd` lattice
laws, all of which the S-polynomial construction uses.

## Kernel reduction

Certificate-producing tactics use the reference `MvPoly` for compiled
computation and quote their results into `Hex.MvPoly.Kernel.PolyList` for
`decide +kernel` replay. The two representations have deliberately separate
jobs: the sorted-array representation remains the fast executable source
of truth, while the list form keeps `Vector`, `Fin`, arrays, dependent
conditionals, and well-founded recursion off the certificate path.

`Kernel.Term κ` is `List Nat × κ`, and `Kernel.PolyList κ` is a list of
terms. A list is `Canonical n` when every exponent has length `n`, exponent
lists are strictly decreasing in ordinary lexicographic order, and every
coefficient is nonzero. The arity condition is part of the invariant: without
it, distinct lists can denote the same fixed-arity monomial through padding.
The list order is fixed and does not depend on the reference polynomial's
storage comparator.

The exposed computational API is structural recursion on `List` or `Nat`:

```lean
normalize, add, sub, mul, neg, smul : PolyList κ → ... → PolyList κ
one : Nat → PolyList κ
isZero : PolyList κ → Bool
beq : PolyList κ → PolyList κ → Bool
evalAt : List κ → PolyList κ → κ
```

Exponent equality and ordering use `Nat.beq` and `Nat.blt`; exponent addition
uses `Nat.add`. Their kernel definitions use `List.rec` directly, avoiding
the `below` tuples generated by course-of-values recursion, as do term-list
equality and multiplication by a single term. Proved `@[csimp]`
equalities retain the ordinary recursive implementations for compiled callers,
including the total behavior on exponent lists of unequal lengths.
Coefficient computation uses the representation's ordinary
primitive operations. Thus `Int` replay reduces through `Int.add`, `Int.mul`,
and `Int.neg`; Lean's `Rat` supplies its reduced numerator-denominator
representation. Positive-characteristic replay uses the separate natural-residue
form described below. The small rational fixtures establish reduction and
correctness, not a general rational certificate performance budget; consumers
that clear denominators can continue replaying entirely over `Int`.

Addition is a linear merge, structurally recursive on a budget equal to the
sum of the input lengths. Multiplication translates one row per left term
and combines adjacent rows in balanced merge rounds. The row-count budget
makes those rounds structurally recursive as well. Both workers have total
fallbacks with unconditional denotation laws; the public budgets suffice to
reach the empty or singleton cases without using those fallbacks.

`denote` reads exact-length exponent lists as `Mono n` and sums their
monomials in the Mathlib-free reference type; compiled code builds the sum in
bulk through `MvPoly.ofTerms` (`denote_eq_ofTerms`). The public laws are
`denote_one`, `denote_add`, `denote_sub`, `denote_mul`, `denote_neg`, `denote_smul`, and
`evalAt_denote`. Every arithmetic operation preserves `Canonical`; on
canonical inputs:

```lean
isZero p = true ↔ denote p = 0
beq p q = true ↔ denote p = denote q
```

Structural `beq` is reflexive, symmetric, and transitive. These results make
dropping zeros and duplicate polynomials transport without asking the kernel
to compare reference trees.

### Positive-characteristic residue form

`HexMvPoly/KernelResidue.lean` owns the positive-characteristic encoding:
`PolyList Nat` with an explicit modulus `p`. `CanonicalMod p n` requires
`Canonical n` and every coefficient strictly below `p`; `isCanonicalMod p n`
checks both conditions. Thus unreduced inputs such as coefficient `3` modulo
`3` are rejected. The arithmetic dictionaries carry modular operations only;
no ring-law instance is installed on `Nat`.

`oneMod p n` is the multiplicative identity, with the empty list for the
trivial ring modulo `1`. It is canonical for every modulus, as are the results
of `addMod p`, `mulMod p`, `negMod p`, `smulMod p`, and `subMod p` on
canonical inputs. These preservation laws are proved directly on natural
coefficients and carry no `Bounds` hypothesis. Denotation through `ZMod64`
still requires its positive, bounded modulus. Addition and multiplication
reuse the structural merge and balanced-row algorithms, reducing collisions
and products modulo `p`.
Negation multiplies by `p - 1`, obtained by a structural split on `p`, and
filters zero coefficients. Scalar multiplication accepts any natural scalar,
including an unreduced one. The existing `isZero` and `beq` apply directly.
Coefficient computation uses `Nat.add`, `Nat.mul`, `Nat.mod`, and natural
number equality; exponent comparison and the residue-bound check use
`Nat.blt`. The replay path contains no machine-word or dependent residue
values. All replay definitions are exposed across module boundaries.

`HexMvPoly/KernelResidue/Denote.lean` owns the producer and semantic
conversions, importing the residue carrier separately from replay:

- `ofResidues p` reads each producer `ZMod64 p` coefficient through
  `ZMod64.toNat` (`val.toNat`), retaining the support and its order;
- `toResidues p` interprets natural coefficients using `ZMod64.ofNat`;
- `denoteMod p` composes `toResidues p` with reference-polynomial denotation.

`CanonicalMod` describes coefficient and exponent shape: for modulus zero,
only the empty list is canonical. Semantic denotation requires `Bounds p`,
which separately certifies positivity and the machine-word limit.

These conversions are semantic or producer-side work. The kernel receives
quoted natural-residue literals. Under `ZMod64.Bounds p`, `denoteMod_nil` and
`denoteMod_oneMod` identify zero and one. The arithmetic laws
`denoteMod_addMod`, `denoteMod_mulMod`, `denoteMod_negMod`,
`denoteMod_smulMod`, and `denoteMod_subMod` hold on canonical residue inputs.
The executable ring needs no primality hypothesis, so composite positive
moduli are supported too. On canonical inputs, `isZero_mod_iff` and
`beq_mod_iff` identify the structural checks with zero and equality of
`denoteMod`. Producer conversion satisfies the complete round trip
`denoteMod p (ofResidues p (toList P)) = P`, and its output is canonical.
`KernelMap.lean` proves that coefficient embeddings commute with the list
operations, and that these operations preserve coefficient predicates.
The residue proofs use these laws without requiring ring laws on unreduced
naturals. A generic list-matrix checker can install local `Add Nat` and
`Mul Nat` dictionaries with `residueAdd p` and `residueMul p`; these are the
same dictionaries used by `addMod p` and `mulMod p`. Such a consumer must
also validate every entry and certificate scalar polynomial with
`isCanonicalMod p n`: the generic `isCanonical n` does not establish the
residue bounds required by the semantic laws. The consumer takes its modulus
from `Bounds p` or explicitly checks positivity at its Boolean entry point.

`HexMvPolyTheory/KernelResidue.lean` owns transport to
`MvPolynomial (Fin n) (ZMod p)`. Its `residueEquiv` composes
`HexMvPolyTheory.equiv` with coefficient transport through
`HexModArithTheory.ZMod64.equiv`. Its `denoteMod` and matching arithmetic,
zero, equality, and producer-round-trip laws expose that semantics to tactics.

`KernelResidueTests.lean` checks both adjugate identities for a `4 × 4`
tridiagonal polynomial matrix modulo `5`, using independent certificate
literals and `decide +kernel`. It rejects a corrupted determinant and
unreduced coefficients, and checks zero-product filtering modulo `4`.
Concrete applications exercise every arithmetic denotation law, both in this
module and in `HexMvPolyTheory/KernelResidueTests.lean`; the latter transports
a supplied square certificate to a Mathlib polynomial identity.

### Producer list conversion

`toList : MvPoly n κ cmp → PolyList κ` is producer-side only. It emits a
canonical list and satisfies `denote_toList`; conversely `toList_denote`
recovers every canonical list. Reversing the reference term stream and
checking canonicality gives a linear path for the default lexicographic
comparator; other orders fall back to normalization when necessary.
In particular the symbolic-rank consumer's grevlex storage can take the
quadratic fallback; that sorting is compiled producer work, outside replay.
`toRows` quotes nested reference polynomial lists, and `denote_toRows`
proves entrywise denotation recovers those lists. The matrix-owning consumer
defines its polymorphic `rowLists P := P.rows.toList.map Vector.toList`
(the current Bareiss `rowLists` is specialized to integers). Applying
`denote_toRows` to those rows supplies the matrix identification:
`L.map (·.map denote) = rowLists P`, in the same way that the shared matrix
literal layer identifies scalar row lists with `ofLists`. Certificate replay
uses `L`, never the reference matrix or `toList` computation.

`KernelTests.lean` exercises `Int` and `Rat`, canonicality, zero and equality
fixtures, evaluation, and a `4 × 4` tridiagonal polynomial adjugate identity.
The adjugate and determinant are independent coefficient literals, both
multiplication orders are checked, and a corrupted determinant is rejected.
The main identity retains a scoped `trace.profiler` on its `decide +kernel`
proof so builds report its timing. Its kernel check measured 77 ms on the
shared host; the target is well under one second. This records an observation,
not an automatically enforced wall-clock limit or a general size-scaling claim.

## Kernel exposure

`hex-mv-poly` is a kernel-facing library, so exposure is part of the
design rather than an afterthought. Two concrete constraints follow from
`Mono n = Vector Nat n`, both discovered the hard way elsewhere in this
tree and recorded in
`progress/lean4-array-decidableeq-module-repro.md`.

**Equality.** `Vector`'s `DecidableEq` is derived, and derived instances
are opaque across a module boundary under the module system, so
`decide` on monomial or polynomial equality stalls. `HexBasic.ArrayDecEq`
supplies replacement instances that route through `List`. This library
imports it, which means **hex-mv-poly depends on hex-basic**.

**Construction.** `X i` naturally builds its exponent vector with
`Vector.ofFn`, which delegates through the unexposed `Array.ofFn.go` and
does not reduce. Use `Hex.Vector.ofFn'` from `HexBasic.OfFn` instead.
This is exactly the trap CompPoly's `X` falls into, since it is defined
with `Vector.ofFn`.

**Comparison.** `Vector.compareLex compare` has the relevant Std laws,
but direct `Vector.compare` is not the chosen kernel path because it
delegates to `Array.compareLex`, whose body is unavailable downstream
under the module system. Define the named lexicographic comparator
through the exposed `List.compareLex compare a.toList b.toList`.
Transport the Std laws with `Vector.compareLex_eq_compareLex_toList`;
graded lex and graded reverse lex use that comparator and the same
exposed list machinery.

The equality and construction constraints are shims for
[leanprover/lean4#14270](https://github.com/leanprover/lean4/pull/14270)
and disappear when it lands. The comparison shim remains until
`Array.compareLex` itself is exposed upstream.

The certificate replay closure is the API of `Kernel.lean`: list comparison,
insertion and normalization, arithmetic, equality and zero checks, and list
evaluation. The enclosing public section exposes each of these definitions,
and a downstream module carries `decide +kernel` tests that fail if any stops
reducing. The reference `Mono` comparators and `MvPoly` operations remain
exposed for their smaller direct users, but symbolic matrix certificates do
not place the term array, `Vector`, or `Fin` in the replay closure. Storage-order
and reporting queries such as `totalDegree`, `vars`, and pretty-printing stay
outside that closure and expose their behavior through characterizing lemmas.

Operations whose kernel-friendly shape differs from the fast shape carry
a `@[csimp]` pair, as `Hex.Array.ofFn'` does.

The named comparators are such pairs. `lex` and `revlex` compare
`toList` images, which the compiled code would allocate on every
comparison, so `lex_eq_fast` and `revlex_eq_fast` compile them as in-place
array scans (`lexFast`, `revlexFast`), and `degree_eq_fast` compiles
`degree` as one array fold. Each fast form sits directly after its
reference definition, so `grlex`, `grevlex` and every later term-array operation
compile against it.

Multiplication is such a pair. The reference `mul` adds every term product
in turn to one accumulator, and `mul_eq_fast` compiles it as `mulFast`. Its dense branch, `DenseMul.mulDense`
(`HexMvPoly/DenseMul.lean`), works over the product's exponent box, of side
`maxᵢ p + maxᵢ q + 1` in variable `i`, with `B` cells. It indexes the box in
mixed radix, so a monomial product is an addition of indices, accumulates
every term product into one coefficient array, and then writes the nonzero
cells into the term array. The index has the first variable most
significant, so under `lex` the cells are already in order; under another
order they are sorted once. This is the dense and array multiplication of
FLINT's `fmpz_mpoly_mul`. Each cell receives its products in the reference
order, starting from `0`, so `mulDense_eq` needs no ring laws.

`mulFast` takes the dense branch when there are at least `32` term products,
neither factor is a single term, `B < s·t` and `B ≤ 2^22`. Then at least
`s·t - B` products land on a monomial already present. Below `32` term
products, or with a single-term factor, the term products are sorted and
combined once (`ofTerms`, compiled as `ofTermsImpl`): on small sparse
products such as `(x + y)(x + z)`, and on scalings `C c * p`, the encoding
costs more than it saves, and a scaling's products are already in order. The
remaining sparse products go through heap multiplication,
`HeapMul.mulHeap` (`HexMvPoly/HeapMul.lean`, Johnson's algorithm in the form
of Monagan and Pearce). It reads the term products in rows over the factor
with fewer terms, from a binary max-heap in an array holding each row's next
product (the root is replaced in place by the next product of its row), and sums
the products at each monomial as they come out in decreasing order, so it
never sorts the `s·t` products. The heap pops equal monomials in increasing
order of the index into `p`, whichever factor the rows run over, which is the
reference order. The loop checks that
order, and that successive monomials strictly decrease, as it reads, and
falls back to `ofTerms` if a check fails, so `mulHeap_eq` holds for every
comparator and needs no ring laws. Under a monomial order the checks always
pass (other comparators may pass them too). `mulHeapM` is its ticked twin; it
ticks before each batch of `1024` products, so it may tick once more after
the last product is read. The term-count tests come first, because
`B ≥ max s t` and computing the box costs a pass over both supports; `mulFast`
is inlined so that a single-term product pays only those tests, and
`mulBox` holds the box test.

`leadingTerm` is such a pair. `leadingTerm` is the last entry of the
increasing term list, which the kernel reduces structurally, and
`leadingTerm_eq_impl` swaps in the constant-time last-array-entry read
(`leadingTermImpl`) for compiled code. Certificate checkers that normalize
by the leading coefficient, such as `polyNormalize` in hex-mv-gcd, therefore
replay by `decide +kernel` without rewriting.

## Algorithms and complexity

Complexity is in terms of the term counts `s = p.termCount` and
`t = q.termCount`, arity `n`, the maximum exponent `d`, and the cost of
one coefficient operation. Monomial comparison is `O(n)`, which is not
constant and shows up in every comparison-based operation.
The `Kernel` arithmetic bounds below assume canonical input lists; in
particular translating a canonical product row makes each insertion a
constant number of comparisons.

| operation | algorithm | cost |
|---|---|---|
| `coeff` | binary search of the term array (compiled); linear scan (kernel) | `O(n log s)` compiled, `O(n · s)` kernel |
| `monomial`, `C`, `X` | single insert | `O(n)` |
| `add` | linear merge of the sorted term arrays | `O(n · (s+t))` |
| `neg` | map over values | `O(s)` |
| `mul` | Gustavson-style: for each term of `p`, translate every term of `q`, then one stable sort and combine | `O(n · s · t · log (s·t))` |
| `mul` (compiled, sparse, at least `32` products, no single-term factor) | heap merge of the `min s t` rows | `O(n · s · t · log (min s t))` when the order checks pass (always under a monomial order), plus the sort otherwise |
| `mul` (compiled, box of `B` cells, `k` output terms) | dense accumulation over the exponent box | `O(n · (s + t + k) + s · t + B)` when the cells come out in order (always under `lex`), `O(n · (s + t) + s · t + B + n · k log k)` otherwise |
| `leadingTerm` | last array entry (compiled); last term-list entry (kernel) | `O(1)` compiled, `O(s)` kernel |
| `reorder` | rebuild under the new comparator | `O(n · s log s)` |
| `rename`, `derivative`, `partialEval`, `ofUnivariate` | map the terms, then one combining pass, sorting first only when the mapped terms are out of order | `O(n · s)` when the map keeps the order, `O(n · s log s)` otherwise |
| `eval` | Horner over the recursive view, or direct term sum with repeated-squaring powers | `O(s · n · log d)` coefficient operations in the direct form |
| `toUnivariate` | insert each term into its exponent bucket in place | `O(n · s log s)` comparisons; `O(s)` term moves per insertion when the projection reorders a bucket |
| `Kernel.add` | linear merge of descending term lists | `O(n · (s+t))` |
| `Kernel.mul` | translate rows, then balanced merge rounds | `O(n · s · t · log(s+1))` |
| `Kernel.neg`, `Kernel.smul` | map coefficients and drop zeros | `O(s)` coefficient operations |
| `Kernel.normalize` | insert arbitrary terms into descending order (kernel); return strictly descending input unchanged, insert input of at most 16 terms, otherwise stably sort the reversed input and combine each run of equal exponents (compiled) | `O(n · s²)` kernel, `O(n · s log s)` compiled with `O(log s)` stack, `O(n · s)` compiled on strictly descending input |
| `Kernel.toList` | check reversed stream, otherwise normalize | `O(n · s)` for `Mono.lex`; otherwise `O(n · s²)` kernel, `O(n · s log s)` compiled |
| `Kernel.denote` | sum of monomials (definition); bulk `MvPoly.ofTerms` (compiled) | `O(n · s log s)` compiled |
| `Kernel.evalAt` | structural linear powers and term sum | `O(s · n · (d+1))` coefficient operations |

Multiplication is the one to fix now rather than defer, per design
principle 7. The reference is the sort-and-combine form above rather than
repeated pairwise `add`, because the latter rebuilds intermediate arrays `s`
times. Compiled sparse multiplication is the heap merge over translated rows,
which holds `min s t` entries rather than sorting all `s · t` products.

## API

The Mathlib-free layer:

```lean
-- Construction
def C (c : R) : MvPoly n R cmp
def X (i : Fin n) : MvPoly n R cmp
def monomial (m : Mono n) (c : R) : MvPoly n R cmp
def ofTerms (ts : List (Mono n × R)) : MvPoly n R cmp

-- Ring operations (instances: Zero, One, Add, Sub, Neg, Mul, Pow)
-- with `nonzero` restored by construction

-- Queries
def coeff (m : Mono n) (p : MvPoly n R cmp) : R
def support (p : MvPoly n R cmp) : List (Mono n)
def termsList (p : MvPoly n R cmp) : List (Mono n × R)
def monomials (p : MvPoly n R cmp) : List (Mono n)
def foldTerms (f : α → Mono n → R → α) (init : α) (p : MvPoly n R cmp) : α
def termCount (p : MvPoly n R cmp) : Nat
def totalDegree (p : MvPoly n R cmp) : Nat
def degreeOf (i : Fin n) (p : MvPoly n R cmp) : Nat
def degrees (p : MvPoly n R cmp) : Mono n
def vars (p : MvPoly n R cmp) : List (Fin n)
def leadingMono (p : MvPoly n R cmp) : Option (Mono n)
def leadingCoeff (p : MvPoly n R cmp) : R
def leadingTerm (p : MvPoly n R cmp) : Option (Mono n × R)
def restrictBy (keep : Mono n → Bool) (p : MvPoly n R cmp) : MvPoly n R cmp
def restrictDegree (i : Fin n) (bound : Nat) (p : MvPoly n R cmp) :
    MvPoly n R cmp
def restrictTotalDegree (bound : Nat) (p : MvPoly n R cmp) : MvPoly n R cmp

-- Evaluation
def eval [Lean.Grind.Semiring R]
    (x : Fin n → R) (p : MvPoly n R cmp) : R
def evalHorner [Lean.Grind.CommSemiring R]
    (x : Fin n → R) (p : MvPoly n R cmp) : R
def eval₂ [Zero R] [Lean.Grind.Semiring S]
    (f : R → S) (x : Fin n → S) (p : MvPoly n R cmp) : S
def eval₂Horner [Zero R] [Lean.Grind.CommSemiring S]
    (f : R → S) (x : Fin n → S) (p : MvPoly n R cmp) : S
def partialEval (s : Fin n → Option R) (p : MvPoly n R cmp) : MvPoly n R cmp

-- Structural
def derivative [Zero R] [NatCast R] [Add R] [Mul R] [DecidableEq R]
    (i : Fin n) (p : MvPoly n R cmp) : MvPoly n R cmp
def homogeneousComponent (d : Nat) (p : MvPoly n R cmp) : MvPoly n R cmp
def rename (cmp' : Mono k → Mono k → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (f : Fin n → Fin k) (p : MvPoly n R cmp) : MvPoly k R cmp'
def reorder (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (p : MvPoly n R cmp) : MvPoly n R cmp'
def subst (f : Fin n → MvPoly k R cmp') (p : MvPoly n R cmp) : MvPoly k R cmp'
def bind (f : R → S) (g : Fin n → MvPoly k S cmp')
    (p : MvPoly n R cmp) : MvPoly k S cmp'
def bind₁ (f : Fin n → MvPoly k R cmp')
    (p : MvPoly n R cmp) : MvPoly k R cmp'
```

The signatures above elide their typeclass bounds, and the elision
hides a real requirement: `[Zero R]` alone is not enough for any
operation that has to drop a cancelled term. The primitive canonical
layer (`C`, `monomial`, `ofTerms`, addition, negation, multiplication,
subtraction, and powers) carries `[BEq R] [LawfulBEq R]` alongside only
the operational classes it needs. It derives a local `DecidableEq` for
proof-relevant branches, so the executable operation does not depend on
which larger algebraic law bundle happened to supply equality. Negation
uses one deletion-capable `filterMap` pass rather than assuming
that an arbitrary `Neg` operation preserves nonzero coefficients.
The polynomial equality instance remains the explicit
`[DecidableEq R]` ordered-term-list path described above.

Canonical arithmetic laws and semantic transformations use the
Mathlib-free `Lean.Grind.Semiring` / `Lean.Grind.Ring` classes;
representation helpers keep narrower `Zero`/`Add`/`Mul` bounds where
those suffice. Higher collision-producing structural transformations
currently state `[DecidableEq R]`, which coherently supplies the
primitive layer's lawful boolean equality. Write the real bounds per
declaration rather than a single blanket variable block. Direct
evaluation keeps the order `c * x₀^a₀ * x₁^a₁ * ⋯` and therefore needs
only a `Lean.Grind.Semiring`; fixed-order Horner nesting can move an
outer variable factor past inner-variable factors, so `evalHorner` and
`eval₂Horner` require a `Lean.Grind.CommSemiring`. `subst` keeps the
target comparator implicit because the codomain of `f` determines it;
that codomain carries the same `TransCmp` and `LawfulEqCmp` obligations
as every `MvPoly`.
In particular, the computational `derivative` states the narrower
`[Zero R] [NatCast R] [Add R] [Mul R] [DecidableEq R]` bounds directly,
matching the shape of `Hex.DensePoly.derivative` while retaining
canonical zero deletion. Its coefficient law uses
`[Lean.Grind.Semiring R] [DecidableEq R]`; the theorem module may expose
`Lean.Grind.Semiring.natCast` as a default-priority local instance.
That law concerns the semiring’s own natural cast, not an arbitrary
caller-selected `NatCast`. Consumers that need mathematical differentiation
must bind the computational cast to the coefficient semiring’s cast.
Mathlib's `CommSemiring` already supplies `Zero`, `NatCast`, `Add`, and
`Mul`, so the companion needs no Mathlib-to-Grind adapter merely to call
the definition.

Constructor and query contracts are explicit. `ofTerms` sums duplicate
monomials and drops zeros. `support` and every term iteration is ordered
by `cmp`. `totalDegree`, `degreeOf`, `vars`, and `leadingCoeff` have
stated values on the zero polynomial. `rename`, `partialEval`, and
`subst` may merge terms, so all three combine coefficients and
renormalise.

Content and primitive part are deliberately *not* in this SPEC. The
coefficients in the recursive view are themselves multivariate
polynomials, so a gcd-domain hypothesis on `R` does not determine the
executable algorithm, and the operation belongs with the multivariate
gcd layer in
[future work](https://github.com/kim-em/hex-dev/blob/main/SPEC/future-work.md).

The backing map should not be public. Exposing `terms` invites exactly
the `p.1.toList` coupling that appears in SOS against CompPoly today
and would make any later representation change unrealistic. Export
`termsList`, `foldTerms`, `monomials`, and `termCount` with documented
ordering and complexity instead.

The recursive view is a separate face on the same data:

```lean
/-- Coefficients of `p` as a univariate polynomial in variable `i`,
with coefficients in the remaining `n` variables. -/
def toUnivariate (i : Fin (n+1)) (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (p : MvPoly (n+1) R cmp) :
    DensePoly (MvPoly n R cmp')

/-- Inverse of `toUnivariate`, reinserting variable `i`. -/
def ofUnivariate (i : Fin (n+1)) (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (q : DensePoly (MvPoly n R cmp')) :
    MvPoly (n+1) R cmp
```

The main variable is `i : Fin (n+1)`, not `Fin n`: a polynomial in
`n+1` variables has `n+1` variables to choose from, and `Fin n` both
excludes the last one and makes the one-variable case `n = 0` have no
admissible index at all. The reindexing between the remaining `n`
variables and the original `n+1` is `Fin.succAbove i` and its partial
inverse, and the comparator on the remaining variables is an explicit
argument since nothing determines it from `cmp`. These conversions only
store and traverse terms, so they require the map comparator laws rather
than the stronger `IsMonomialOrder` laws used by leading-term algorithms.

Required theorems: coefficient characterisations in both directions,
both round trips (`ofUnivariate i cmp' (toUnivariate i cmp' p) = p` and
its converse). The theory companion packages the round trips and ring
laws as equivalences, including the degenerate one-variable case.

This is what multivariate gcd, resultants, and factorization recurse
on, and it is where hex-mv-poly meets hex-poly. Supply both directions
rather than making one view primary.

## Correctness theorems

`coeff` is the specification function: every operation is characterised
by what it does to coefficients, and the theory companion transports
those characterisations rather than reproving anything.

```lean
theorem ext (h : ∀ m, coeff m p = coeff m q) : p = q
theorem coeff_zero      : coeff m 0 = 0
theorem coeff_C         : coeff m (C c) = if m = Mono.zero then c else 0
theorem coeff_X         : coeff m (X i) = if m = Mono.unit i then 1 else 0
theorem coeff_monomial  : coeff m (monomial m' c) = if m = m' then c else 0
theorem degreeOf_monomial : degreeOf i (monomial m c) =
    if c = 0 then 0 else m[i]
theorem degreeOf_monomial_le (hm : m ∈ p.monomials) :
    Mono.degreeOf i m ≤ degreeOf i p
theorem eq_C_of_vars_eq_nil (hvars : p.vars = []) :
    p = C (coeff Mono.zero p)
theorem leadingTerm_monomial (hc : c ≠ 0) :
    leadingTerm (monomial m c) = some (m, c)
theorem coeff_one       : coeff m 1 = if m = Mono.zero then 1 else 0
theorem coeff_ofTerms   : coeff m (ofTerms ts) =
    ((ts.filter fun t => t.1 == m).map fun t => t.2).sum
theorem coeff_add       : coeff m (p + q) = coeff m p + coeff m q
theorem coeff_sub       : coeff m (p - q) = coeff m p - coeff m q
theorem coeff_neg       : coeff m (-p) = -coeff m p
theorem coeff_mul       : coeff m (p * q)
    = (m.splits.map fun ab => coeff ab.1 p * coeff ab.2 q).sum
theorem pow_succ        : p ^ (k + 1) = p ^ k * p
theorem coeff_pow_succ  : coeff m (p ^ (k + 1)) = coeff m (p ^ k * p)
theorem coeff_reorder   : coeff m (reorder cmp' p) = coeff m p
theorem coeff_rename    : coeff m (rename cmp' f p)
    = ((p.termsList.filter fun t => Mono.rename f t.1 == m).map
        fun t => t.2).sum
theorem coeff_derivative : coeff m (derivative i p)
    = (((m.degreeOf i + 1 : Nat) : R) * coeff (m.succAt i) p)
theorem coeff_homogeneousComponent :
    coeff m (homogeneousComponent d p) =
      if m.degree == d then coeff m p else 0
theorem coeff_restrictBy :
    coeff m (restrictBy keep p) = if keep m then coeff m p else 0
theorem subst_eq :
    subst f p = (p.termsList.map fun t => C t.2 * t.1.prod f).sum
theorem partialEval_eq_subst :
    partialEval s p =
      subst (fun i => match s i with | some x => C x | none => X i) p
theorem eval_eq         :
    eval x p = (p.termsList.map fun t => t.2 * t.1.prod x).sum
theorem evalHorner_eq   : evalHorner x p = eval x p
theorem eval₂_eq        :
    eval₂ g x p = (p.termsList.map fun t => g t.2 * t.1.prod x).sum
theorem eval₂_zero      (hg0 : g 0 = 0) : eval₂ g x 0 = 0
theorem eval₂_addMonomial (hg0 : g 0 = 0) (hgadd : ∀ a b, g (a + b) = g a + g b) :
    eval₂ g x (p.addMonomial m c) = eval₂ g x p + g c * m.prod x
theorem eval₂_ofTerms   (hg0 : g 0 = 0) (hgadd : ∀ a b, g (a + b) = g a + g b) :
    eval₂ g x (ofTerms ts) = (ts.map fun t => g t.2 * t.1.prod x).sum
theorem eval₂_add       (hg0 : g 0 = 0) (hgadd : ∀ a b, g (a + b) = g a + g b) :
    eval₂ g x (p + q) = eval₂ g x p + eval₂ g x q
theorem eval₂Horner_eq  : eval₂Horner g x p = eval₂ g x p
theorem toUnivariate_coeff, ofUnivariate_coeff
theorem toUnivariate_ofUnivariate, ofUnivariate_toUnivariate
```

`coeff_mul` is the convolution: `m.splits` enumerates the pairs
`(a, b)` with `Mono.mul a b = m`, which is finite because exponents are
bounded componentwise by `m`. Stating it this way keeps it decidable and
avoids a `Finsupp.antidiagonal` detour in the Mathlib-free layer.

Two invariant families are separate obligations and easy to forget.
Every constructor and operation preserves `nonzero`, and every operation
that can merge terms (`rename`, `subst`, `partialEval`, and `mul`)
combines coefficients rather than dropping one. `subst_eq` and
`partialEval_eq_subst` make that second obligation explicit. All
coefficient laws quantify over every monomial, including monomials
outside the stored support.

## The theory layer

`hex-mv-poly-theory` proves the following. As in the computational API
block, signatures here show the mathematical bounds and elide the
primitive `[BEq R] [LawfulBEq R]` arguments that maintain coherent
executable equality:

```lean
def equiv [CommSemiring R] [DecidableEq R] :
    MvPoly n R cmp ≃+* MvPolynomial (Fin n) R

/-- Arity zero: the only monomial is `Mono.zero`. -/
def isEmptyRingEquiv [CommSemiring R] [DecidableEq R] :
    MvPoly 0 R cmp ≃+* R

/-- The recursive view as a ring equivalence, at the first variable. -/
def finSuccEquiv [CommSemiring R] [DecidableEq R]
    (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp'] :
    MvPoly (n+1) R cmp ≃+* DensePoly (MvPoly n R cmp')

def oneVarEquiv [CommSemiring R] [DecidableEq R] :
    MvPoly 1 R cmp ≃+* DensePoly R

def aeval [CommSemiring R] [DecidableEq R]
    [CommSemiring S] [Algebra R S]
    (x : Fin n → S) :
    MvPoly n R cmp →ₐ[R] S
```

plus the homomorphism lemmas `aeval_add`, `aeval_mul`, `aeval_sub`,
`aeval_neg`, `aeval_pow`, `aeval_zero`, `aeval_one`, `aeval_C`, and
`aeval_X`. That list is what `sos`'s verifier uses today.

The `neg` and `sub` lemmas require ring assumptions, so the lemma set
splits by its real hypotheses. `aeval_eq_eval₂` states the general
coefficient-map correspondence, while `aeval_eq_eval` is the
compatibility specialization used by `sos`. Core `eval` only evaluates
into the coefficient type itself. The companion also owns the
transported `CommSemiring`, `CommRing`, and `Algebra R` instances on
`MvPoly`.

Those transported instances are parameterized by the ambient explicit
`[DecidableEq R]`; they do not bake in `Classical.decEq`. Results are
independent of that choice because equality decisions are subsingleton
and the canonical operations branch only on the proposition they
decide.

Following the project split, no *mathematical* theorems about `MvPoly`
belong in the theory layer. What does belong, beyond the bare ring
equivalence, is a correspondence lemma for each public semantic
operation: coefficients, evaluation, degree, derivative, rename,
substitution, and both directions of the recursive view. Without those
a caller cannot transport anything except a ring identity.

`finSuccEquiv` is `toUnivariate` at `i = 0`, bundled using the core
round-trip and ring laws. The general-position functions remain the
Mathlib-free API. `isEmptyRingEquiv`, `finSuccEquiv`, and
`oneVarEquiv` live here because `≃+*` is a Mathlib structure. They are
also the declarations needed by CompPoly's two recursive-view
consumers.

## Relationship to existing implementations

Three implementations exist, and this SPEC is written knowing all three.

**CompPoly** (`CMvPolynomial n R`, Verified-zkEVM) is the closest:
`ExtTreeMap` keyed on `Vector ℕ n`, wrapped in a `Lawful` nonzero
invariant. Differences here are that the monomial order is an explicit
argument rather than `class MonomialOrder (n : ℕ)`, and that the
computational layer carries no Mathlib dependency.

Its public surface is the useful thing to take from it: a mature
multivariate library's declaration list is a better capability
checklist than anything derived from first principles, so this SPEC
treats matching it as a requirement and records the audit under
"Consumer surfaces". Whether CompPoly then retires its own module is
their call, not a goal of this SPEC. Two points of scope are worth
knowing when weighing that: ArkLib, CompPoly's principal downstream,
does not use the multivariate module at all (zero imports of
`CompPoly.Multivariate` and zero occurrences of `CMvPolynomial`). Its
dependency runs through univariate `CPolynomial`, the multilinear `MLE`,
and the finite-field modules. Within CompPoly the multivariate module has
exactly two consumers, `Bivariate/CMvEquiv.lean` and
`Univariate/CMvEquiv.lean`, both reaching it only through
`finSuccEquiv` and `isEmptyRingEquiv`. So the capability bar is real but
the downstream footprint is small, and nothing here is on ArkLib's path.
Anything aimed at ArkLib would target univariate and multilinear
polynomials, which is a different library.

**`MvSparsePoly R nvars`** (Michail Karatarakis, Mathlib PRs
[#41339](https://github.com/leanprover-community/mathlib4/pull/41339),
[#41348](https://github.com/leanprover-community/mathlib4/pull/41348),
[#41350](https://github.com/leanprover-community/mathlib4/pull/41350),
split from closed #41282/#41283) is a sorted list of
`(exponent-vector, coefficient)` pairs, canonical, with an `AlgEquiv` to
`MvPolynomial (Fin nvars) R` and the tactics `mv_decide`, `mv_compute`,
and `mv_mem`. Definitions by Mario Carneiro, prototype by James
Davenport. It is axiom-free and targets kernel reduction specifically.
The design agrees with this one on arity, canonicality, and the shape of
the equivalence, and differs on the container. `mv_mem` decides ideal
membership by multi-divisor normal form, which is the shape the Gröbner
item in
[future work](https://github.com/kim-em/hex-dev/blob/main/SPEC/future-work.md)
wants.

**`MonomialOrderedPolynomial`** (WuProver) builds
`SortedAddMonoidAlgebra` on `SortedFinsupp σ R cmp`, generic in the
index type and with the comparator explicit, aimed at identity testing
and at Gröbner bases in `WuProver/groebner_proj`. It agrees with this
SPEC that the comparator is an argument, and differs on the index type.

Reflection onto a computable polynomial type only computes when the
coefficient type is itself computable. A tactic can therefore restrict
itself to coefficients it can normalise, or prove
`p : ℝ[X] = algebraMap ℚ[X] ℝ[X] p'` and compute in the `ℚ` model. The
Mathlib-free representation and its companion support the second route
without making the computational library depend on Mathlib. Certificate consumers use the `Kernel.PolyList` API specified above;
CI-built examples and `KernelTests.lean` check ordinary kernel reduction.

## Conformance

Fixtures follow the layout in [SPEC/testing.md](../testing.md). The
Lean drivers are `conformance/HexMvPoly/Conformance.lean` and
`conformance/HexMvPoly/EmitFixtures.lean`, with the latter exposed as
`lean_exe hexmvpoly_emit_fixtures`. The committed snapshot is
`conformance-fixtures/HexMvPoly/mvpoly.jsonl`, and the oracle driver is
`scripts/oracle/mvpoly_sympy.py`. Adding it extends the existing
conformance job. It requires all three of:

- append one tuple to `ORACLES` in `scripts/ci/run_oracles.sh`.
- add SymPy to the existing pip install line in `.github/workflows/ci.yml`.
- add a SymPy import to the `HEX_REQUIRE_ORACLES=1` dependency preflight
  in `scripts/ci/run_oracles.sh`, so a missing oracle dependency fails
  rather than producing a green skip.

It also requires the two Lean target registrations that make the
drivers build:

- append `HexMvPoly.Conformance` to the existing `HexConformance` globs
  in `lakefile.lean`.
- declare `lean_lib HexMvPolyTheoryProofProbe` with `srcDir := "bench"`
  and explicit `HexMvPolyTheory.ProofProbe.*` globs, then append that
  target to `HEX_LIB_TARGETS` in the existing CI job.

The oracle tuple is:

```
"HexMvPoly|hexmvpoly_emit_fixtures|scripts/oracle/mvpoly_sympy.py|conformance-fixtures/HexMvPoly/mvpoly.jsonl"
```

A new fixture kind `mvpoly` carries the arity, the comparator name, and
the term list as `(exponent vector, coefficient)` pairs, so a record is
self-describing and records at different arities share one stream.

**Oracle choice.** SymPy's `Poly` covers arithmetic, degrees, evaluation,
substitution, and content over `ℚ` and `ℤ`, and is the right default
because its term enumeration is order-explicit. SymPy is a new CI
dependency for this project, which is why both the install step and
oracle preflight must change. Its mode is `if_available`; release CI
sets `HEX_REQUIRE_ORACLES=1`, making the preflight the hard gate without
misclassifying a third-party pip dependency as an `always` oracle.
Singular becomes the oracle when the
Gröbner layer arrives. It is not needed for this library. python-flint
covers multivariate polynomials only partially, so it is not the choice
here even though the rest of the polynomial libraries use it.

**Cases that must be present**, since these are what a plausible
implementation gets wrong:

- cancellation to zero, both in `add` and in `mul`, checking that no
  explicit zero coefficient survives.
- duplicate monomials passed to `ofTerms`, which must sum rather than
  overwrite.
- the zero polynomial and constants through every query
  (`totalDegree`, `degreeOf`, `vars`, `leadingCoeff`, `leadingTerm`).
- arity zero, where the only monomial is `Mono.zero`.
- non-injective `rename`, where distinct monomials collide and their
  coefficients must combine, including to zero.
- `subst` and `partialEval` producing collisions.
- `toUnivariate` and `ofUnivariate` at every main-variable position
  `i : Fin (n+1)`, including the first and last, with round trips.
- `reorder` between lex, grlex, and grevlex, checked by `coeff`
  agreement rather than by term order.
- monomial operations: `div` on the non-divisible case, `lcm` and `gcd`
  against pointwise max and min.

The companion adds theorem-level transport and instance-coherence checks
against Mathlib's `MvPolynomial (Fin n) R` through `equiv`. These check
that the public correspondence API applies under lex, grlex, and grevlex
and that importing the bridge does not replace executable notation with a
noncomputable path. They are deliberately not described as an independent
randomized oracle: Mathlib's representation is noncomputable. The core
fixture stream and SymPy comparison provide the independent randomized
coverage.

## Benchmarking

Two suites, per [SPEC/benchmarking.md](../benchmarking.md), because the
two consumers stress different things and a single number would hide
both.

**Kernel suite.** `decide +kernel` on identities, reported as
elaboration wallclock. `HexMvPoly/KernelTests.lean` covers the mandatory
small list-form replay, while larger build-only `HexMvPolyTheory` proof
probes are not LeanBench targets. They run both `Int` and `Rat` from a
downstream module under the module system. Workload families are disjoint
and interleaved addition,
low-collision and high-collision multiplication, cancellation-heavy
identities, sparse random supports, `rename` and `subst` collisions, and
real `sos` certificates. They vary arity, degree, term count, and
reference comparator; the canonical list order itself is fixed.

**Native suite.** Compiled throughput on the same families, which is
what CompPoly's consumers care about and what would justify retiring
their module.

**Comparators.** CompPoly and the existing sorted-list proxy remain
compiled-throughput comparators, recorded for orientation. SymPy is not a performance
comparator. The kernel representation decision is no longer conditional:
symbolic matrix certificates require the canonical `PolyList` path under
`SPEC/matrix-tactics.md`'s prohibition on `Vector`/`Fin` in replay. The
integer matrix timing cited there motivates this discipline; it is not a
measurement of reference `MvPoly` arithmetic. `KernelTests.lean` measures
the actual list-form certificate path on a small closed identity.

Representative example files under `bench/HexMvPolyTheory/ProofProbe` exercise
ordinary kernel polynomial cancellation, powers and coefficient lookup. CI
builds them through `HexMvPolyTheoryProofProbe` on every PR. These examples and
the ordinary library/conformance tests establish correctness; this proof surface
has no paired timing decision, timing ladder, absolute build-time limit or
profile requirement. The computational owner's LeanBench obligations
remain separate.

The five comparator plots under
`reports/figures/hex-mv-poly-comparator-<family>.svg` are generated by
`scripts/plots/hex-mv-poly-comparator.py --family <family>`.

## File organisation

```
HexMvPoly/
  Mono.lean          -- Mono n, the monomial API, comparators, IsMonomialOrder
  Basic.lean         -- MvPoly, canonical form, BEq/DecidableEq, C/X/monomial
  DenseMul.lean      -- dense-array multiplication over the exponent box
  HeapMul.lean       -- heap multiplication of sparse products
  Operations.lean    -- ring operations, coeff laws
  Query.lean         -- support, degrees, vars, leading term
  Eval.lean          -- eval, eval₂, Horner, partialEval
  Structural.lean    -- rename, reorder, subst, derivative, homogeneous parts
  Recursive.lean     -- toUnivariate, ofUnivariate, round trips
  Kernel.lean        -- canonical list arithmetic and reference denotation
HexMvPoly.lean       -- umbrella
HexMvPolyTheory/
  Equiv.lean         -- MvPoly n R cmp ≃+* MvPolynomial (Fin n) R
  Kernel.lean        -- term-list denotation into MvPolynomial
  Recursive.lean     -- zero-arity, one-variable, and finSucc ring equivalences
  Aeval.lean         -- aeval and its homomorphism lemmas
  Correspondence.lean-- coeff/eval/degree/rename/subst/recursive-view transport
HexMvPolyTheory.lean
```

`libraries.yml` gains:

```yaml
  HexMvPoly:
    deps: [HexPoly, HexBasic, HexModArith]
    mathlib: false
    done_through: 7
    status: active
  HexMvPolyTheory:
    deps: [HexMvPoly, HexPolyTheory, HexModArithTheory]
    mathlib: true
    done_through: 7
    status: active
    proof_probes: [bench/HexMvPolyTheory/ProofProbe]
```

`HexBasic` is a dependency for the reasons under "Kernel exposure", and
drops out when the upstream fix lands. `HexPoly` is needed for
`DensePoly` in the recursive view. The `HexMvPolyTheory` root and this
active registry entry land atomically; the active status is required
because the consumer-compile acceptance milestone depends on that root.

## Consumer surfaces

Acceptance includes the public declarations used by `sos` and the two
CompPoly recursive-view consumers.

**`sos`** (`leanprover/sos` at the revision cloned for this SPEC), by
use count: `aeval` 66, `C` 25, `coeff` 22, `totalDegree` 21,
`monomials` 18, `toList` 15, `aeval_eq_eval` 9, `aeval_mul` 8,
`monomial` 7, `aeval_neg` 7, `X` 6, `eval` 5, `aeval_zero` 5,
`aeval_one` 5, `aeval_add` 5, `aeval_pow` 4, `aeval_sub` 3, `aeval_C` 3,
`support` 2, `bind₁` 1, `aeval_X` 1. Plus `Inhabited (CMvMonomial n)`,
which `SOS/EqElim.lean` and `SOS/Symmetry.lean` both declare locally, so
this library should provide `Inhabited (Mono n)` itself.

`totalDegree`, `monomials`, `toList`, and `support` together are the
iteration and query surface, and they are used in `for` loops rather
than incidentally, which is why term iteration needs a documented order
and complexity rather than being an afterthought.

Core `bind` is CompPoly's coefficient-and-variable mapping operation;
`bind₁` is the same-coefficient compatibility name for `subst`. Both
are present in the API block above rather than left as unstated consumer
renames.

**CompPoly's public multivariate surface**, taken as the capability
checklist: `C`, `X`, `monomial`, `coeff`, `ext`, `eval`,
`eval₂`, `evalHorner`, `aeval`, `bind`, `rename`, `support`,
`totalDegree`, `degreeOf`, `degrees`, `vars`, `leadingCoeff`,
`leadingMonomial`, `leadingTerm`, `restrictBy`, `restrictDegree`,
`restrictTotalDegree`, `npowBySq`, and the Horner-grouping machinery
(`HornerGroup`, `HornerTerm`, `hornerGroups`, `collectHornerGroups`,
`insertHornerGroupDesc`, `insertHornerTerm`, `sortHornerGroups`,
`evalSparseHornerGroups`, `hornerExponent`, `sumToIter`).

The `restrict*` family is part of the public query API above. CompPoly's
Horner-grouping declarations are an evaluation strategy rather than a
compatibility surface. The native benchmarks determine whether to port
them. The theory companion supplies `isEmptyRingEquiv` and
`finSuccEquiv`, which are the declarations used by
`Bivariate/CMvEquiv.lean` and `Univariate/CMvEquiv.lean`.

The first implementation milestone is an API stub that makes the `sos`
search and verifier plus the two CompPoly equivalence files build. The
stub may use `sorry` for proofs, but it must use the final signatures and
instance requirements. Algorithm work starts only after that compile
check, because it is the acceptance test for the surface listed here.

## Implementation order

1. Define `Mono`, the comparator classes, `MvPoly`, canonical
   construction, and the exact consumer-facing signatures. At this
   point add a minimal downstream `decide +kernel` probe for production
   monomial comparison, polynomial equality, addition, and
   multiplication over both `Int` and `Rat`; do not defer representation
   viability until after the semantic layers are built.
2. Compile `sos` and the two CompPoly recursive-view consumers against
   the API stub.
3. Implement arithmetic, structural operations, coefficient laws, and
   the recursive view.
4. Add conformance fixtures and the Mathlib correspondence.
5. Run the module-boundary kernel probes and native benchmarks. Use
   `Kernel.PolyList` as the mandatory quoted representation for symbolic
   matrix certificate replay.
6. Replace the `ExtTreeMap` carrier by the sorted term array, in the
   migration steps under "Flat term arrays".

## Flat term arrays

The compiled representation is a sorted array of terms, replacing the
`Std.ExtTreeMap` carrier. This section
specifies that representation, the operations it must provide, what it
changes in the proof surface, and the order in which it lands.

### Why

On the dense 4, 2, 3 polynomials of hex-mv-factor (the 1774-term input in
four variables, and two 256-term dense factors of the same family, one of
which divides the input), the `MvPoly` operations take these multiples of
the time of python-flint's `fmpz_mpoly` operations on the same inputs. The FLINT figures include one Python call each, so the multiples
are lower bounds.

| operation | Hex / FLINT |
|---|---:|
| product of the two factors | 23× |
| input plus a factor | 22× |
| subtraction `f - f` | 37× |
| derivative in `x₀` | 65× |
| exact division of the input by its factor | 64× |
| evaluation of every variable but `x₀` | 27× |

These are the operations the multivariate factorizer is made of. Its
squarefree decomposition, point scouting, Hensel lift and final product
check spend almost all of their time in them, and its whole-factorization
ratio against `fmpz_mpoly_factor` is of the same size: 32× on 4, 2, 3
(`reports/hex-mv-factor-performance.md`). The factorizer's remaining
distance from FLINT is mostly the per-term cost of the representation:

- Every term of every result is a tree node. A linear pass such as
  addition, negation, the derivative, a truncation or a coefficient
  reduction allocates one node per output term and rebalances, where a
  merge into an array writes one slot.
- A monomial is a `Vector Nat n`, an array of boxed naturals behind a
  pointer. Each comparison reads two heap objects and loops over `n`
  entries. FLINT packs a monomial into one machine word, and compares
  monomials, tests divisibility, and multiplies monomials with one word
  operation each.
- Dense multiplication (`DenseMul`) already accumulates into one array,
  and then inserts every nonzero cell into the tree.

### Representation

```lean
structure MvPoly (n : Nat) (R : Type u) [Zero R]
    (cmp : Mono n → Mono n → Ordering)
    [TransCmp cmp] [LawfulEqCmp cmp] where
  terms : Array (Mono n × R)
  sorted : terms.toList.Pairwise fun a b => cmp a.1 b.1 = .lt
  nonzero : ∀ t ∈ terms, t.2 ≠ 0
```

The array is strictly increasing in `cmp` and holds no zero coefficient,
so every polynomial has exactly one representation, as before. This is
the representation of `HexSparsePoly`, with `Mono n` in place of `Nat`.
Strict increase gives extensionality: two canonical arrays with the same
coefficient function are equal, by induction on the merged term list.

`Mono n` stays `Vector Nat n` as the semantic monomial, so that the
Gröbner, CAD and Kronecker libraries, which take monomials apart, keep
their statements.

### No packed exponents

Monomials are not packed into machine words. A packed comparison is a
compiled form of one fixed order, but the order of an `MvPoly` is the
parameter `cmp`, an arbitrary function, and neither an `@[csimp]` form
nor a runtime test can tell which order it is. The factorizer's largest
multiplications, in the final `checkDecomp`, the product test
`MvFactor.productIs` of every lift, and `MvHensel.errorUpdate`, run at
the caller's order. On the dense 4, 2, 3 rung of hex-mv-factor, all
multiplication takes about 11% of the time, and monomial comparison
under `cmp`, the part a packed word would reduce to one instruction,
about 3%.

The larger costs of that rung are outside the term representation:

- The modular product test of `productIs` (`evalModTest` and
  `productTestPoint`), about a quarter of the rung. It reduces `Nat`
  residue products modulo `2^61 - 1`, and recomputes each point
  coordinate and its power, through a fresh Montgomery context, for
  every term and variable. It must compute the points once, keep one
  table of powers per variable, and multiply in machine words modulo the
  Mersenne prime.
- The degree bounds of the lift, about 9%. `MvHensel.liftShiftedFastM`
  passes the stage loop and every truncation a closure that calls
  `degreeOf` on the shifted target, so each truncation rescans the
  target. The bounds must be tabulated once per lift and shared.

Each is an `@[csimp]` form, or a local rewrite proved equal to the code
it replaces. `DenseMul` decodes each nonzero cell index into a digit list
and reverses it; writing the digits straight into the exponent vector
was measured with no change in two A B B A runs, so the list decoding
stays.

### Coefficients

Coefficients stay `R`. For `R = Int`, Lean stores an integer of absolute
value below `2^31` without allocating, and a larger one as a heap object.
The Hensel lift works modulo `p^l`, whose residues routinely exceed `2^31`
while staying below `2^63`.

There are no `Int64` accumulator paths. The compiled multiplication is
the `@[csimp]` equality `mul_eq_fast`, which is polymorphic in `R`, so its
right-hand side, and the dense accumulation in `DenseMul` under it, cannot
switch to `Int64` when `R = Int`. An integer fast path would have to be an
`Int`-specific helper that each caller invokes with a proof that it agrees
with `mul`, or an `Int`-specific `Mul` instance on `MvPoly n Int cmp`. On the
dense 4, 2, 3 rung of hex-mv-factor, samples inside `mulBox` are about 21% of
the main thread's samples, and integer arithmetic is only part of that.
`MvHensel.reduceMod`, the symmetric reduction modulo its argument `m` (the
modulus `p^l` in the lift), is specific to `Int` and could take an `Int64`
path as an `@[csimp]` form. Together with `symMod`, though, it shows up in
at most one of the 200–320 main-thread samples of each dense rung
(4, 2, 3; 3, 2, 4; 4, 2, 2; 2, 3, 4), at most 0.5%.

### Operations

Each operation below must be one pass over its inputs, or the stated
algorithm, and must write the result array in order without a separate
sort.

| operation | algorithm |
|---|---|
| `add`, `sub` | linear merge, dropping cancelled terms |
| `neg`, `smul`, `mapCoeffs` | map, dropping zero results |
| `derivative`, `restrictBy` | map or filter, which keeps the term order because a monomial order is preserved by dividing both sides by the same variable |
| `mul` | dense box accumulation when the box is small (as now, writing cells in order), otherwise a heap merge of the `s` translated rows of the smaller operand, as in FLINT's `fmpz_mpoly_mul_johnson` |
| `divExact?` | heap division by the divisor's rows, as in `fmpz_mpoly_divides_monagan_pearce` |
| `eval`, `imageAt` | one pass with a table of variable powers per exponent |
| `toUnivariate` | one stable partition by the main variable's exponent |
| `coeff` | binary search |
| `leadingTerm` | last entry |

Kernel replay is unaffected. It runs on `Kernel.PolyList`, which already
is a sorted term list, and the conversion between the two becomes
`Array.toList` plus an order change.

### Expected gains

The operation costs above are what FLINT does, with the same asymptotic
work. What separates them is the constant: FLINT works on words in
contiguous memory, and the tree works on boxed vectors in nodes. On the
linear passes (addition, subtraction, the derivative, and the truncation
and coefficient reduction that hex-mv-hensel builds on `restrictBy` and
`mapCoeffs`) the flat array removes the tree insertion and the
per-node allocation. Those
passes should land within a small constant factor of FLINT. The six
operations measured above must run within 4× of FLINT on the same inputs.
Multiplication and exact division gain the same per-term savings, and
dense multiplication loses its final tree insertion.

The acceptance test is the hex-mv-factor target itself,
measured with the protocol of `SPEC/benchmarking.md`.

### Proof surface

The public Mathlib-free API keeps its signatures and its laws:
`coeff`, `ext`, `termsList`, `foldTerms`, the coefficient laws of the ring
operations, and the structural and recursive-view laws. Everything that
mentions the carrier changes:

- In `HexMvPoly`, the canonical-form construction and the operation
  definitions and their coefficient laws in `Basic.lean`, `Query.lean`,
  `Operations.lean`, `Structural.lean` and `DenseMul.lean`, about
  130 theorems. The laws are restated on sorted arrays. Merge, map and
  filter lemmas on strictly sorted lists, as in `HexSparsePoly`, carry
  most of them.
- Outside `HexMvPoly`, about twenty proofs read the carrier directly,
  all through `Std.ExtTreeMap.foldl_eq_foldl_toList` or
  `Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some`: in hex-mv-hensel
  (`Frame`, `Hom`, `Diophantine`, `Unique`), `HexMvHenselTheory/Bound`,
  hex-mv-gcd (`Squarefree`, `Squarefree/Basic`, `Gauss`), hex-mv-factor
  (`Decomp`, `KronLaws`), `HexMvPolyTheory/Correspondence` and the HexRCF
  adapters. Each is an instance of `foldTerms_eq_foldl_termsList` or
  `mem_termsList_iff`. Five hex-mv-hensel test files import
  `HexBasic.ExtTreeMap` at meta level to evaluate their checks, and
  import the array lemmas instead.
- `HexMvPolyTheory/Equiv.lean` builds `MvPoly n R cmp ≃+* MvPolynomial
  (Fin n) R` from `coeff`, `ext` and the coefficient laws, and does not
  read the carrier. Neither do `Aeval.lean` and `Recursive.lean`.
- The kernel list form and its `denote` laws do not change.

No statement outside `HexMvPoly` changes. A proof that does change is
one that read the tree.

### Migration

Each step is one PR that builds the whole graph.

1. Add `foldTerms_eq_foldl_termsList` and `mem_termsList_iff` to
   `HexMvPoly`, and rewrite every proof outside `HexMvPoly` that reads
   `Std.ExtTreeMap` to use them. After this step only `HexMvPoly` names the
   carrier.
2. Replace the carrier with the sorted array, keeping every public
   signature and law. Each operation is first defined in the simplest
   array form, building its result by sorting and combining a term list,
   so that the laws are proved once against simple definitions. Results
   do not change, and the emitted fixtures stay byte-identical.
3. Give each operation the algorithm of the table above as an
   `@[csimp]` form proved equal to its step-2 definition: merges, maps,
   ordered writes from dense multiplication, heap multiplication and
   division, binary-search `coeff`. Merges, maps, ordered dense writes,
   binary-search `coeff` and heap division are in place. Heap division
   (`HexMvPoly/HeapDiv.lean`, with the loops of `divExact?` and `divMod`
   in hex-mv-gcd's `Divide.lean`) keeps a leftist heap holding the next
   unread product `q_i * g_j` of each non-leading divisor row, at most one
   entry per row; a row waiting for a quotient term not yet found is
   suspended and reinserted when that term arrives. The unread dividend
   terms minus the heap's pending products equal the reference loop's
   running remainder at every step (`f - q*g` in exact division, and
   `f - q*g - s` in division with remainder, where `s` is the output
   remainder so far), so both loops see the same sequence of leading
   terms, and the `@[csimp]` equalities follow. Heap multiplication
   (`HexMvPoly/HeapMul.lean`) is in place: the products read so far,
   grouped by monomial, plus the heap's pending products are all `s · t`
   index pairs, so the output is the reference sum whenever the loop's
   order checks pass.
4. Remove the costs listed under "No packed exponents": the
   word-arithmetic product test and the tabulated degree bounds of the
   lift.

Each step from 2 on is measured with adjacent A B B A arms on the
hex-mv-poly, hex-mv-gcd, hex-mv-hensel and hex-mv-factor fixed targets,
and on the Gröbner and CAD targets that use `MvPoly`.

## Open questions

- **Coefficient types.** The library is generic in `R`. CompPoly
  compatibility and later Hex work both require that. Kernel certificates
  use representation types with primitive arithmetic: `Int`, reduced `Rat`,
  or canonical `Nat` residues supplied by the reflection layer.
- **Sparse coefficients versus sparse exponents.** `Mono n` as a dense
  `Vector Nat n` is right for small `n`. Whether large `n` with few
  active variables wants a sparse exponent vector should be settled by
  the Gröbner and factorization benchmarks, not now.
- **Horner grouping.** `evalHorner` is required, but CompPoly's public
  intermediate grouping types are not. Add them only if native
  benchmarks show that callers need to construct or reuse groups.
- **Relationship to `hex-poly`.** `toUnivariate` makes hex-mv-poly
  depend on hex-poly. Whether the dependency should instead run the
  other way, with `DensePoly R` a special case of the multivariate type,
  is worth a look, though the answer is probably no: the dense
  univariate representation is the right one for Berlekamp-Zassenhaus
  and should not pay for generality.
