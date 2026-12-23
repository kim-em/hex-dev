# hex-reflect (shared algebraic reflection, depends on hex-mv-poly + hex-basic)

`hex-reflect` is the only Hex library which imports
`Lean.Meta.Sym.Arith`. It turns a batch of commutative-ring expressions into
`Hex.MvPoly` values over one sealed variable environment and proves that the
conversion preserves interpretation. It also defines the provider outcomes,
conditions, result records, budgets, and decline reasons used by symbolic Hex
frontends.

The implementation lives in `HexReflect`; release entries are added separately
at publication.

## Boundary

Lean owns the source language. `Lean.Meta.Sym.Arith` canonicalizes Lean
expressions, classifies their algebraic structures, caches the corresponding
operation expressions, recognizes the fixed ring and semiring languages, and
denotes reflected expressions. Hex does not copy those functions and does not
add a second parser for the same language.

Hex owns the invocation-local variable environment, conversion to executable
Hex values, interpretation proofs for those conversions, provider selection,
conditions, and resource accounting. Every direct reference to
`Lean.Meta.Sym.Arith` is confined to this library. Consumers use
`Hex.Reflect` types and functions, so a later Lean API change affects this
adapter rather than every tactic.

The fixed ring language currently recognizes addition, multiplication,
subtraction, negation, natural and integer casts, numerals, and powers with a
literal natural exponent. A subexpression outside that language is one atom.
Importing a Hex provider cannot change this decision.

## H0 scope

This specification extracts H0, "Adopt current `Sym.Arith`", from the draft
shared-tactics plan. H0 consists of the first five items in that draft's
"Work which does not wait for Lean changes" list:

1. Define the Hex session state, provider protocol, conditions, and budgets.
2. Implement `MonadMkVar` and `MonadGetVar` for a standalone batch.
3. Reify ring and semiring expressions with the current Lean functions.
4. Seal one batch environment and convert a reflected commutative-ring
   expression directly to `Hex.MvPoly`.
5. Prove that conversion commutes with interpretation.

The remaining items from that list are consumers of this library, not H0.
Standard scalar providers and closed matrix frontends come later. Symbolic
determinant and characteristic-polynomial frontends belong in
the matrix tactics of [SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md). Factorization dispatch and typed polynomial translations
remain with the factorization libraries.

H0 does not wait for the planned copy-switch-delete migration of Grind's
remaining arithmetic implementation. Nothing in Hex is a prerequisite for
that migration. When Lean changes its API, only the private adapter in this
library changes.

## Dependencies

The computational library has exactly these immediate Hex dependencies:

- `hex-mv-poly`, for `Hex.MvPoly`, its constructors, and evaluation;
- `hex-basic`, for the shared collection utilities used by the session.

It does not depend on determinant, row reduction, characteristic polynomial,
gcd, or factorization libraries. `Lean.Meta.Sym.Arith` is part of the pinned
Lean toolchain rather than a Hex library dependency.

```text
hex-basic ────┐
              ├── hex-reflect ──> symbolic consumers
hex-mv-poly ──┘
```

The direction is deliberate. For example, the future `HexMatrixReflect`
symbolic extension of
the symbolic arms of the matrix tactics ([SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md)) depend on `hex-reflect`, while the
numeric frontend remains independent of reflection. `hex-reflect` does not
know about matrices.

## Module and test layout

The Lake library is `HexReflect`, its public namespace is `Hex.Reflect`, and
`HexReflect.lean` is its umbrella. The modules are
`Budget.lean`, `Result.lean`, `Convert.lean`, `Provider.lean`, `Proof.lean`,
`State.lean`, `Session.lean`, `Kernel.lean`, and `KernelResidue.lean`. This is
a support library: it owns no tactic syntax and no user-facing algebraic
algorithm.

Mathlib-free conformance belongs in
`conformance/HexReflect/Conformance.lean`, with its test provider
registrations in `conformance/HexReflect/TestProviders.lean`; the
exact-instance scope check, which needs the `HexMvPolyTheory` scope, is
`conformance/HexReflect/ScopeConformance.lean`; kernel replay is checked in
`conformance/HexReflect/KernelConformance.lean`. These checks run at
elaboration time; no operation is emitted as a fixture, so no external oracle
applies. Performance checks belong in
`bench/HexReflect/Bench.lean`; the families exercise batch sharing through
the real session, including proof reconstruction from each entry's sparse
normal form, characteristic-aware normalization, dense term-list quotation,
and condition deduplication. The proof-probe examples in
`bench/HexReflect/ProofProbe/` run the proof-producing batch on representative
inputs and kernel-check every proof. The companion layout and ownership are
specified in `hex-reflect-theory`.

## Session and monad

The standalone form is conceptually:

```lean
abbrev ReflectM := StateRefT Hex.Reflect.State Lean.Meta.Sym.SymM
```

A public operation is polymorphic over the capabilities it uses. It must not
fix a transformer order that prevents a future adapter from running the same
operation over Grind's existing `GoalM`. A standalone invocation calls
`SymM.run` exactly once around the whole batch. A Grind caller uses the
`SymM` already below `GoalM` and never starts a nested `SymM.run`.

The Hex state stores:

- the current growing or sealed atom environment;
- the selected `Sym.Arith` classification identity for each active view;
- reflected-view and converted-value caches;
- provider selections and their exact instance expressions;
- conditions and their provenance;
- the guard limits, the largest amounts the session has charged, and the largest amounts the current entry point has charged;
- structured declines and failures.

Its public shape separates allocation from sealed results, so illegal
post-sealing allocation is not represented by an unchecked Boolean:

```lean
inductive Vars
  | growing (atoms : Array Lean.Expr) (index : AtomMap)
  | sealed (n : Nat) (atoms : Array Lean.Expr) (size_eq : atoms.size = n)

structure State where
  vars : Vars
  views : ViewCache
  converted : ConversionCache
  providers : ProviderCache
  conditions : Array Condition
  budget : BudgetState
```

Operations that require `Fin n` take a sealed value, while `MonadMkVar` is
available only through the growing-session API.

It does not copy `Sym.Arith.State` records. In particular, an active
commutative-ring view stores the ring ID returned by `classify?`. Its
`MonadRing` and `MonadCommRing` implementations read and update the
corresponding entry in `Sym.Arith.State`. The cached operation expressions in
`Functions.lean` therefore remain authoritative in `SymM`.

The same rule applies to semiring views. Hex supplies the monad instances
needed to call the current reifier, but the instances refer to Lean's
classification state rather than maintaining a second classification cache.

### Lifetime and metavariables

A session belongs to one tactic invocation or one programmatic batch. It may
contain free variables and other expressions valid only in the current local
context. It is never stored in a process-global cache, and a result containing
Meta expressions is not reused after that local context ends.

Before cache lookup or pointer-based operation recognition, an entry point:

1. applies `Sym.instantiateMVarsS` to the source expression, carrier, and
   requested structure data so assignment and expression sharing happen
   together;
2. declines if any relevant metavariable remains unresolved;
3. canonicalizes the carrier and source expression with `Sym.canon`;
4. calls `Sym.Arith.classify?` on the canonical carrier;
5. uses the exact instances recorded in that classification.

This ordering is required because the current reifier compares operation
instances with cached canonical expressions using pointer equality. Calling
it on raw syntax is not supported. A cache entry may not survive a later
metavariable assignment by treating the old expression as a stable key.

## Atom allocation

The standalone `MonadMkVar` implementation canonicalizes the proposed atom in
the same `SymM`, interns it in the growing environment, and assigns consecutive
`Nat` identifiers. The environment contains both an array from identifier to
canonical source expression and a map from canonical expression identity to
identifier. Repeated canonical atoms receive the same identifier.

`MonadGetVar` reads the same array and reports an internal failure for an
invalid identifier. The proof-producing runner always installs this lawful
pair. The monad classes are storage interfaces, not proof assumptions and not
syntax-extension points.

Atom identity in a standalone session is identity of the canonical Lean
expression under `SymM` sharing. It is not pretty-printed text, a user-facing
name, or definitional equality tested independently for every lookup. A future
Grind adapter may use an e-graph representative, provided it retains the proof
which relates that representative to the source expression.

## Batch reification and sealing

A batch has two phases.

1. While the environment is growing, canonicalize and reify every input with
   the selected view. `reifyRing? e (skipVar := false)` enables top-level ring
   variables; the current `reifySemiring? e` enables its top-level variable
   case except for a top-level power with a symbolic exponent, where it
   returns `none`. Hex treats that `none` as the whole application being one
   atom. Thus an otherwise unrecognized value becomes one atom.
2. Seal the environment once at size `n`. Convert every stored variable index
   to the corresponding `Fin n` and convert every reflected input against that
   same environment.

No `Hex.MvPoly` conversion is available before sealing. No new atom may be
allocated after sealing. A variable identifier outside `n` is an internal
failure, not a value reduced modulo `n`.

A matrix frontend passes all entries as one batch. It must not invoke the
single-expression runner once per entry, because that would give equal atoms
different numberings and make polynomial matrix operations meaningless. An
empty batch seals at `n = 0`.

The sealed result retains the ordered atom array. This is both presentation
data and the valuation used by the interpretation theorem. Reordering or
dropping unused atoms requires an explicit renaming and its proof. It is not a
cache optimization.

## Recognition details

### Exact instances

The reifier accepts an operation only when its instance argument is the cached
canonical operation instance for the classified domain. A different addition,
multiplication, cast, or power instance on the same carrier is not silently
accepted. Provider lookup uses the same exact instance expressions, and a
session reuses a cached selection only under the same ordered local-instance
entries (class name and instance expression), so
evidence that a local instance added later supplies, such as Mathlib
`IsDomain` for the residue provider, is seen. Other context a recognizer may
read, such as options or hypotheses that are not local instances, is not part
of the key: a caller that changes it starts a new session. The local-instance
entries are compared exactly, binder annotations included. The classification
of a carrier is reused while its recorded instance is in scope and
definitionally equal to the re-synthesized `Lean.Grind.CommRing` or
`Lean.Grind.CommSemiring` instance and, for a commutative ring, its recorded
`Ring.charInst?` is current: the evidence is in scope, and the re-synthesized
`Lean.Grind.IsCharP` evidence (`Sym.Arith.getCharInfo`) agrees with it, both
absent with the same symbolic flag or both with the same characteristic.
Otherwise the carrier is classified again, so a newly reified view sees
characteristic evidence that a local instance supplies later in the session
and does not use evidence that has left scope. The ring envelope
`Lean.Grind.Ring.OfSemiring.Q base (Lean.Grind.CommSemiring.toSemiring base _)`
of a commutative semiring, whose evidence Lean derives from premises on the
base, is only checked for scope: evidence that the base gains later is not
seen. Once the session's environment has sealed, a cached commutative-ring
classification keeps its recorded characteristic evidence while that evidence
is in scope, without synthesizing it again, since no atom may be allocated
after sealing: characteristic evidence a local instance supplies after sealing
does not change that classification, and views with matching keys are reused.
A carrier first classified after sealing, or classified again, has its
evidence synthesized as usual. A view already returned keeps the
classification it was reified with. A classification that changes after
sealing, because a recorded instance or characteristic evidence has left scope
or a different `Lean.Grind.CommRing` or `Lean.Grind.CommSemiring` instance is
selected, gives a new view, and reifying it is an internal failure if the
reifier requests an atom, even one already interned.

### Casts and coefficients

Natural and integer casts are recognized only through the exact cached cast
functions and only when the source value has the literal form accepted by the
pinned reifier. Other casts become atoms. `RingExpr` preserves the distinction
between `.num`, `.natCast`, and `.intCast`; `toPoly` and `toPolyC`
then normalize those nodes to integer coefficients. Their denotation theorems,
rather than an independent Hex rewrite, justify that collapse.

A coefficient provider supplies an executable coefficient type, a map from
reflected integer coefficients, an interpretation into the source carrier,
and the laws needed by `Hex.MvPoly.eval₂`. Providers may also return
type-checked auxiliary coefficient instances for downstream consumers to introduce locally. There is no universal rational
coefficient type.

| Provider | Owner | Coefficient carrier | Selection |
| --- | --- | --- | --- |
| `intCoeffProvider` | `hex-reflect` | `Int` | Universal, priority 0 |
| `residueCoeffProvider p` | `hex-reflect-theory` | `ZMod64 p` | Known prime characteristic `0 < p < 2^31`, compatible Mathlib `CommRing`, `IsDomain`, and `CharP`; priority 5 |

The residue provider uses `Bounds p` and `PrimeModulus p`, and interprets
coefficients injectively through `ZMod p`. Recognized composite
characteristic, out-of-bounds moduli, or missing domain or characteristic
evidence for recognized Mathlib rings decline with a provider condition
diagnostic. Unknown and zero characteristic keep the integer provider, as do
supported prime-characteristic carriers without Mathlib ring evidence. Polynomial rings over
finite fields use residue coefficients. See the companion SPEC for the scoped
ring transport and the factorisation through constant polynomials.

Consumers with an independent soundness route may pass an explicit coefficient
provider to `convert`. The session validates its evidence against the classified
ring and includes its identity and instance expressions in the conversion cache
key. This does not change registered selection or its cached outcome. The
determinant consumer uses this facility to retain universal integer transport
when residue capability conditions fail.

The pinned ring reifier recognizes nested `BitVec.ofNat` inside its recursive
worker, but its top-level match has no `BitVec.ofNat` arm. Consequently a
top-level bit-vector numeral is accepted only through the enabled atom case;
Hex does not add a special case to make the two positions agree.

### Characteristic

`Sym.Arith.Ring.charInst?` contains the exact `IsCharP` proof and
characteristic when Lean can synthesize them. When the characteristic is
positive, conversion uses `toPolyC` and its `denote_toPolyC` theorem. In
characteristic `0`, or without evidence, it uses `toPoly` and `denote_toPoly`.
These are core's `Lean.Grind.CommRing.Expr.toPolyC` and `Expr.toPoly` with
powers computed as described under "Powers". Reducing modulo `0` changes no coefficient,
and the kernel reduces `Expr.toPolyC` (and core's `Expr.toPolyC_k`) poorly on
large coefficients. Measured as one kernel check of the conversion of
`x ^ 2 + 3 ^ k` over `ℝ`: `Expr.toPolyC` takes about 100 ms at `k = 500` and
exceeds the kernel's recursion limit at `k = 2000` (3170 bits), while
`Expr.toPoly` takes about 3 ms at every `k` up to 41348. The two modes treat
literal powers differently: both evaluate a power of a numeral natively
(`natPow`), charged to the coefficient-bits guard, and `toPoly` does the same for
a power of an `Int` or `Nat` cast literal, which `toPolyC` reduces modulo the
characteristic and squares as a one-term base. A conversion's key therefore records the characteristic and its
evidence only when the characteristic is positive (`Conversion.char?` is
`none` over `Int`, `Rat` or `Real`, and `some p` over a ring of characteristic
`p`); the classification's `Ring.charInst?`, and the reified view's copy of
it, still record the exact evidence, including `0`.

The characteristic, the proof expression, the coefficient provider, and the
coefficient interpretation are part of conversion identity. A polynomial
normalized modulo one characteristic is never reused for another carrier or
another `IsCharP` instance.

### Powers

Only literal natural exponents recognized by `reifyRing?` are polynomial
powers. A symbolic exponent makes the whole power application an atom. A power of a
variable is one monomial at any exponent; a power of a numeral is one bignum
power, checked against the coefficient-bit guard before it runs, and so is a
power of an `Int` or `Nat` cast literal under `toPoly`. A power of `0`, `1` or
`-1` is computed without `Int.pow` (`litPow`): at a nonzero exponent a power of
`0` or `1` is the base itself, and a power of `-1` follows the parity of the
exponent. Any other literal base uses `Nat.pow` up to the exponent `2 ^ 24` and
squaring by `Nat.mul` above it (`natPow`). The kernel, which replays the power,
evaluates `Nat.pow` of a base above `1` only while the base's size in bytes
times the exponent is at most `2 ^ 27` (the exponent `2 ^ 24` for a one-word base; the guard below keeps a
larger base within it) and refuses it from `2 ^ 32` even at base `1`, and
Lean's native `Nat.pow` aborts the process from the exponent `2 ^ 32` at a base
above `1`; `Nat.mul` has neither limit
([probes](../../reports/bench-results/hex-reflect-kernel-limits/)). The guard
charges a power of `0`, `1` or `-1` one bit at every nonzero exponent. Any
other power `a ^ k`,
including a cast-literal power under `toPolyC`, is computed by `powPoly` from
the normal form `p` of `a`:

- when `p` has one term, a constant or one monomial with its coefficient, by
  squaring on the bits of `k`, `O(log k)` products of single terms;
  normalization runs it as a loop over the bits that polls at every bit. For
  `k ≥ 2` the coefficient's power is checked against the coefficient-bit
  guard first, since the last product of the squaring (a square, or the
  product by the base after it) is one bignum product whose result has that
  size, except modulo a positive characteristic, where the coefficients stay
  reduced;
- otherwise by the `k - 1` products of core's `Poly.pow`, `p` times the
  previous power, in core's order, so the result is `Poly.pow p k` (or
  `Poly.powC`; `mulRuns_eq_pow`, `mulRuns_eq_powC`). Normalization computes
  them by a loop that polls `Core.checkSystem` at every step.

The proof replays `normalize` in the kernel, which evaluates lazily: core's
recursive `Poly.pow` nests one unevaluated product per unit of the exponent
and stops with `(kernel) deep recursion detected` at the default
`maxRecDepth` once the exponent passes a few hundred (`(x * y) ^ 400` over
`Int`, `(1 + x) ^ 512` over `ZMod64 2`). Squaring nests one level per bit of
the exponent. The kernel form of the products,
`mulRuns`, groups them in runs of `powRun = 64` and reduces a sum over every
coefficient, variable and exponent of the accumulator (`weight`) to a numeral
between runs, which evaluates it in full, so at most one run of unevaluated
products is ever nested and the nesting of products does not grow with the
exponent. Recursion over the terms of one polynomial remains, in `weight` as in
every product, so a power whose normal form has very many terms can still
reach the limit. Its
kernel time is that of core's `Poly.pow` within the spread of the measurement
([data](../../reports/hex-reflect-performance.md#kernel-replay-of-powers-in-normalization)).
Squaring is not used for a base with several terms: on bases with
several terms it costs 1.2 to 4 times as much in the kernel as repeated
multiplication by the base.

### Division and other operations

The current ring reifier has no division or inverse node. Division,
inversion, transcendental functions, and any other unrecognized operation
become atoms. For example, `x / y` is one atom rather than a rational
expression and is not assigned a nonzero hypothesis.

Hex does not parse inside such an atom. A later conditional rational view must
come from a fixed Lean view. H0 does not implement a temporary rational,
additive, module, or symbolic-exponent parser.

## Direct conversion to `Hex.MvPoly`

The conversion consumes the reflected value directly. It never denotes a
`Lean.Expr` and submits that expression to another parser.

For a sealed environment of size `n`, the initial conversion path is:

1. normalize `RingExpr` as `toPolyC c` when evidence of a positive
   characteristic `c` is available, and as `toPoly` otherwise, computed
   by `normalizeM` (see "Budgets and declines");
2. traverse the resulting `Lean.Grind.CommRing.Poly`;
3. translate each ordered `Nat` variable and exponent to a `Hex.Mono n`;
4. map each integer coefficient through the selected coefficient provider;
5. construct `Hex.MvPoly n C cmp` with `Hex.MvPoly.ofTerms`.

The monomial comparator is an explicit requested parameter and is part of the
cache key. It carries `Std.TransCmp cmp` and `Std.LawfulEqCmp cmp`. The
coefficient provider supplies `Zero C`, `Add C`, `BEq C`, and `LawfulBEq C`
in addition to its interpretation laws. `ofTerms` orders by the requested
comparator, merges monomials which become equal after translation, and drops
mapped zero coefficients. In the kernel it is an insertion fold
(`foldl addMonomial`); the compiled form sorts once when the input is not
already ordered and then combines adjacent terms (see the HexMvPoly SPEC). The conversion must use that
constructor even when Grind's source terms appear ordered, because its order
is not the requested Hex order. It checks every variable bound even though
lawful batch construction already implies it.

### Semiring boundary

H0 reifies and seals semiring batches, but item 4 of H0 and the conversion
contract in this specification are deliberately limited to commutative rings.
A sealed semiring result retains its reflected expressions and atom array for
future consumers; it does not claim a `Hex.MvPoly` value or conversion proof.
Adding the `Expr.toPolyS` conversion and its denotation theorem is a later
contract amendment, not an implicit part of this one.

The current `CommSemiring.ringId` refers to the `Ring.OfSemiring.Q` envelope
used internally by Lean. Hex treats that detail as part of its private adapter;
it does not expose the envelope as a ring-capability claim or use envelope
injectivity to strengthen this H0 result.

The result retains:

- the source reflected expression;
- the sealed atom environment;
- the characteristic choice;
- the coefficient type and interpretation;
- the resulting `Hex.MvPoly`;
- enough data to request the source interpretation proof.

### Soundness theorem

The Mathlib-free library proves a value-level theorem of this shape, with the
actual typeclass arguments made explicit:

```lean
eval₂ coeffInterpret atomInterpret (convert ringExpr sealed) =
  ringExpr.denote sourceContext
```

The theorem is proved from the public `Lean.Grind.CommRing` denotation
theorems of the `Poly` operations and the evaluation laws of `Hex.MvPoly`. Its
characteristic-aware arm uses `denote_toPolyC`; the other arm uses
`denote_toPoly`. Both follow core's `Expr.denote_toPolyC` and
`Expr.denote_toPoly`, with `denote_powPoly` and `denote_powPolyC` for powers.

The Meta proof returned to a caller is assembled as follows:

1. Quote the concrete reflected syntax, sealed environment, and Grind normal
   form of the converted polynomial.
2. Establish that `normalize` on that concrete syntax gives the quoted normal
   form, and that its variables are below the sealed size. These are kernel
   equalities of finite reflected data, discharged by reduction. The term list
   is `(polyTerms? n p).getD []` of the normal form `p`, so checking the proof
   builds no exponent vector.
3. Apply the general conversion soundness theorem.
4. Use `denoteRingExpr'` (the explicit-atoms form) and definitional equality to relate the
   theorem's denotation of the reflected syntax to the explicit-atoms denotation over the atom
   array.
5. Compose with the definitional equality between the explicit-atoms denotation and the
   caller's instantiated source.

Both definitional equalities are checked by the session before the proof is
returned, independently of any optional full type check. The session tries
`Meta.isDefEq` for each. Along a product or sum spine it uses stack frames in
proportion to the spine's length, which exceed the default `maxRecDepth` for
about a hundred factors; when it reaches `maxRecDepth`, the kernel checks that
equality instead (`kernelVerdict`), from the state before the attempt. Reaching
`maxRecDepth` is the only trigger for the kernel check, and the kernel's own
limits propagate rather than counting as a mismatch. The pinned reifier
accepts a numeral without inspecting its `OfNat` instance, so a nonstandard
instance can make the denoted syntax differ from the source; that case is
reported as an ill-typed-proof failure rather than a success. A
proof-producing batch uses one carrier; mixing carriers is a decline.

Kernel `decide` is not applied to an evaluation equality containing symbolic
atoms. Such atoms can be local variables or opaque terms, so evaluating both
sides is neither an appropriate proof method nor a reliable reduction path.
Only equality of the concrete reflected data is computed. The general
soundness theorem carries the symbolic interpretation.

### Kernel replay

Certificate consumers that check an expanded polynomial by kernel reduction,
rather than through `convert`, replay the reflected syntax directly in the
canonical term-list arithmetic of `HexMvPoly.Kernel`. `Kernel.lean` defines
`ringList k e : PolyList Int`, which maps numerals and casts to constants, a
variable to its unit monomial over `k` variables, and sums, differences,
products, negations and literal powers to the corresponding list operations.
`KernelResidue.lean` defines `ringListMod p k e : PolyList Nat`, the same
replay with every coefficient reduced modulo `p` through
`HexMvPoly.KernelResidue`; exponents are never reduced, and in the trivial
ring `p ≤ 1` a variable replays to the zero polynomial. Both are in the
`Hex.Reflect.Kernel` namespace and use structural recursion only. A producer
supplies the list `a` it computed, and the certificate's only computational
premise is `Hex.MvPoly.Kernel.beq (ringList k e) a = true` (respectively
`ringListMod p k e`), decided by kernel reduction of the concrete syntax. Both
replays are proved canonical here; their interpretation theorems
(`eval_ringList`, `eval_ringListMod`, and the `eval_checked` forms for a
list that passes `beq`) belong to `hex-reflect-theory`.

A zero exponent replays to the identity without evaluating the base. A
literal power of a base that replays to a single term with coefficient one,
such as a variable or a monomial, scales that term's exponent list in one
step, so `x ^ n` costs `O(k)` list work rather than `n` multiplications. Any
other base is powered by squaring on the bits of `n` (`powBySq`,
`powBySqMod`), with structural recursion on fuel so the kernel recursion depth
is the bit length of `n`. Repeated multiplication nests `n` products, which
exceeds the kernel's recursion depth at a few thousand, and in positive
characteristic it does `n` multiplications where squaring does `log n` on
small intermediates (`(1 + x) ^ 1024` modulo 2). For a dense multivariate
base with classical multiplication, repeated multiplication by the small base
can cost less than squaring its large intermediate powers; the measured cost
of `(x + y + 1) ^ 10` modulo 7 is about twice that of repeated multiplication
([data](../../reports/hex-reflect-performance.md#kernel-replay-of-literal-powers)).

The interpretation theorems assume `RingExpr.varBound e ≤ k`; an
out-of-range variable replays to the all-zero exponent, which is canonical but
does not denote that variable. The residue theorems also assume `1 < p` and
interpret into a commutative ring `F` with `[CharP F p]`, with
`[Hex.ZMod64.Bounds p]` for the residue coefficients.

## Cache identity

A view or conversion cache key contains every choice which can change its
meaning:

- canonical source-expression identity;
- requested view;
- canonical carrier expression;
- exact ring, semiring, addition, multiplication, cast, power, and other
  relevant structure instances;
- coefficient representation, coefficient interpretation, and the provider's
  auxiliary instances;
- the positive characteristic and its exact evidence when normalization reduces
  modulo it, and neither in characteristic `0`;
- sealed environment identity, which is unique across sessions, and size;
- target monomial comparator and relevant normalization options.

A conversion cache hit reuses the normalization and returns it with the
provider evidence of the current selection: the evidence's laws proof is not
part of the key, and the cached one may mention a local that has left scope.

The sealed size is required even when two environments currently share an
atom prefix, because their variable types are `Fin n`. A type name alone is
never a key. Cache hits must compare all semantic fields before relying on
pointer identity for the canonical expression fields.

Each view and conversion cache is indexed by canonical source identity, so a
lookup compares only the entries for the same source expression. A batch of
`E` inputs in which each source has a bounded number of entries with distinct
semantic keys therefore performs `O(E)` expected cache operations, not a scan
of every earlier entry per input. Condition deduplication is hashed on the
condition's identity fields, so it is also expected linear in the number of
conditions.

Caches are invocation-local. They may retain local declarations and canonical
expression pointers without imposing a lifetime discipline on callers.

Instance synthesis is repeated after canonicalization at each entry point.
Opening `HexMvPolyTheory` can deliberately select different scoped algebraic
instances from the closed-scope call. Such requests have different exact
instance expressions and therefore different provider and cache keys. A
companion may register both when it proves both sets of laws; lookup must never
merge them merely because the carrier type is the same.

## Provider protocol

A provider supplies executable operations together with the theorems needed
to interpret them. Provider registration is separate from
`Sym.Arith` recognition. It can change which verified computation handles a
request, but it cannot change the fixed source grammar or atom allocation.

There are two levels:

- theorem-level records, used by Mathlib-free computations, containing
  operations, interpretations, and laws;
- Meta registrations, used to recognize a carrier and its exact instances,
  quote values, construct proofs, and select the theorem-level record.

The public data has the following division of responsibility. Field names may
be refined during implementation, but implementations must preserve these
types of information:

```lean
structure Budget where
  coefficientBits : Nat

structure Condition where
  proposition : Lean.Expr
  provider : Lean.Name
  source : Lean.Expr
  operation reason : String

inductive ProviderOutcome (α : Type)
  | notApplicable
  | declined (reason : Decline) (usage : BudgetUsage)
  | success (value : α) (usage : BudgetUsage)
  | failure (error : Failure)

structure ConditionalResult where
  value proof : Lean.Expr
  conditions : Array Condition
  atoms : Array Lean.Expr
```

An unconditional result is a separate record rather than a conditional result
whose conditions happen to be empty. Property and certificate records reuse
the same `Condition`, `BudgetUsage`, and provider provenance types.

There is no proof-node dimension. Proof construction and quotation run in
`MetaM` loops that call `Core.checkSystem` once per step, and kernel checking
is bounded by `maxHeartbeats` and the cancellation token; see
[Budgets and declines](#budgets-and-declines).

Providers are small capability records rather than one all-or-nothing
hierarchy. The shared vocabulary initially distinguishes scalar evaluation,
commutative-ring normalization, decidable zero, field operations, exact
quotient, Euclidean division, gcd, extended gcd, univariate factorization,
multivariate factorization, and source-type translation. Algorithms request
only the capabilities they need.

Registration order and explicit priority determine lookup deterministically.
Provider identity includes its declaration name and versioned configuration,
so diagnostics and condition provenance remain stable.

Provider selection has four outcomes:

- `notApplicable`: the provider does not recognize this request;
- `declined`: it recognizes the request but cannot satisfy a stated condition
  or budget;
- `success`: it returns checked data and proof provenance;
- `failure`: its registration, quoted value, or evidence is malformed.

Dispatch may continue after `notApplicable`. A frontend may continue after
`declined` only when its documented fallback policy permits it. A `failure` is
reported immediately. Search exhaustion is a decline, never a proof that a
mathematical object does not exist.

## Shared results and conditions

All symbolic frontends use the result records from `Hex.Reflect`.

An unconditional equality result contains the source expression, result
expression or quoted value, an equality proof, and presentation data such as
the sealed atom environment. It contains no hidden assumptions.

A conditional equality result contains:

- the transformed expression or quoted value;
- an ordered list of proposition expressions;
- a theorem proving the equality under exactly those propositions;
- provenance for each condition.

Provenance identifies the provider, source subexpression, operation, and
reason that introduced the condition. Deduplication uses provenance together
with canonical proposition identity. It preserves the first occurrence, so
side-goal order and diagnostics are deterministic. Reification into
independent variables never implies that an atom is nonzero. Any consumer
which needs a pivot, denominator, or minor to be nonzero must return that fact
as a condition.

A tactic processes conditions in this order:

1. definitional equality and matching local hypotheses;
2. explicitly configured cheap normalizers;
3. facts already known to the current Grind goal, when applicable;
4. side goals, only if the frontend contract permits them;
5. otherwise, decline without changing the goal.

Term and programmatic interfaces return unresolved conditions instead of
creating goals.

A property result contains the computed display value, the
library-specific property, and either a checked certificate plus its soundness
theorem or a direct correctness theorem. It may also contain conditions. A
failed certificate is never replaced with a weaker claim about the display
value.

Every successful or declined expensive request reports its consumed budget.

## Budgets and declines

Ring normalization is interruptible. `Conversion` normalizes with
`Hex.Reflect.normalizeM`, which computes the same polynomial as `toPoly`, or
`toPolyC c` with evidence of a positive characteristic `c`, step by step:
it runs core's own `Poly` operations (`combine`, `mulConst`, `mulMon` and their
characteristic forms) in core's order, polls `Core.checkSystem` at every term
of every product, at every step of every power (a product by a base with
several terms, or one bit of the exponent of a base with one term) and before
every power it evaluates natively or by squaring, and computes every power of a
polynomial by a loop rather than by recursive descent (a literal power of a
base other than `0`, `1` or `-1` above the exponent `2 ^ 24` squares
recursively, one level per bit of the exponent),
so neither its time nor its stack depth is unbounded between polls. With a pure tick and guard it
is `normalize` (`normalizeM_pure`), and the kernel replays `normalize` on the
quoted result in every proof. Lean's own interruptible mirror,
`Lean.Meta.Sym.Arith.toPoly?`, is not usable here: it recurses with
`withIncRecDepth` once per term and once per exponent step, so `maxRecDepth`
limits the size of polynomial it can build, and with that limit raised its
power descent recurses once per exponent step on the native stack.

Each remaining native call (one `combine`, `mulConst` or `mulMon`, or the
final product of a power step) takes time proportional to its operands, which
earlier polled steps built, so the polls bound it. The exception is a power of
a numeral literal, or under `toPoly` of an `Int` or `Nat` cast literal:
`n ^ k` is one GMP power (or, above the exponent `2 ^ 24`, a squaring chain of
GMP products) whose result is exponentially larger than the syntax
that requests it, computed in full before `toPolyC` reduces it, except at a
base of `0`, `1` or `-1`, which `litPow` computes without exponentiation. The
squaring of a base with one term is the same unless a positive characteristic
reduces it: its last product is one GMP call of the size of its coefficient's
power.
The common budget has one dimension, `coefficientBits`, a named
*uninterruptible-evaluation guard* (decision 21(d), issue #11435) on the size
in bits of such a result, checked on its operands before it runs:

- in normalization, every literal power `n ^ k` evaluated natively, charged
  `bits n * k` bits (one bit when `|n| ≤ 1`). Such a power is also declined by
  name above `kernelNumeralBits = 2 ^ 29` bits, whatever the limit: the kernel
  replays it and, at the default `LEAN_NAT_MAX_SIZE` of Lean 4.37, refuses a
  numeral of `2 ^ 30 + 1` bits, so no proof of it could be checked. The charge
  bounds the result from above, so a power of somewhat fewer bits can be
  declined;
- in normalization, every power `k ≥ 2` of a base with one term and
  coefficient `n`, except modulo a positive characteristic, is not charged: it
  is declined by name, whatever the limit, only when the lower bound
  `(bits n - 1) * k + 1` on the bits of its result (one bit when `|n| ≤ 1`)
  exceeds `kernelMaxBits = 2 ^ 30` bits: the kernel of Lean 4.37 refuses a
  numeral of more bits at its default `LEAN_NAT_MAX_SIZE` (it accepts
  `2 ^ 29 + 1` bits and refuses `2 ^ 30 + 1`). A power whose lower bound is
  within the limit but whose result is not, such as `(3 * x) ^ (2 ^ 30 - 1)`,
  is computed and its proof refused by the kernel.
  The guard declines no power that core's unguarded `Poly.pow` normalizes and
  the kernel can check: `((2 ^ 64) ^ 64) ^ 64`, a power
  of a 4097-bit coefficient with a result of 262145 bits, reaches the methods
  under the default limit. The squaring polls at every bit, but its last
  product is one GMP call of the size of the result, at most `bits n * k` bits,
  which is below `2 ^ 30 + k` when the lower bound is within the limit, and
  runs without a poll;
- in normalization, in every mode, the squaring of a base with one term to an
  exponent `k ≥ 2`, declined by name under the same guard when `k` has more
  than `squaringBits d = d` bits at the current `maxRecDepth` of `d`, whatever
  the limit: the kernel replays the squaring (`powSq`) one level of recursion
  per bit of `k` and one more per set bit, and stops with a deep-recursion error
  past about `1.1 * d` bits when every bit is set, and about `3.2 * d` bits
  with one bit set
  ([probes](../../reports/bench-results/hex-reflect-kernel-limits/)), so the
  bound is conservative for every bit pattern. Raising `maxRecDepth` raises the
  limit, and a `maxRecDepth` of `0`, which is unlimited, disables it. The limit
  is the one in effect at conversion: a proof checked later under a lower
  `maxRecDepth`, or a conversion cached under a higher one, is not checked
  again;
- in a consumer, a rational it evaluates (a scalar, a denominator, or a power of
  either), as the real-formula reifier charges before Lean's `Rat` arithmetic
  runs.

Products, sums and powers of sums are not guarded: their coefficients grow only
through polled steps, and heartbeats and cancellation stop them. The guard is a
limit on one operation, not a running total. Each entry point reports the
largest operation it ran itself (`withRequestUsage`), not earlier requests of
the session, so a reported usage is a limit under which the same request passes
again; the session keeps the largest over all of them. A heartbeat timeout or
cancellation skips the merge: if a caller recovers from one, the enclosing
entry point's report can omit amounts it charged before the interrupted call,
while the session's record keeps every amount. An operation past it is declined by name, with the limit,
the requested size, and the power and its operand sizes, so a tactic front end
goes on to its next method.

The default limit is `coefficientBits := 2 ^ 18`. The limit is meant for what
the methods do with a large numeral after producing it: interval refinement, sign evaluation and certificate
arithmetic run GMP operations on it that heartbeats cannot stop.
Running the full `rcf` front end under `maxHeartbeats 1000` on
`x^2 + c > 0` (G1) and `x^2 + y^2 + c > 0` (G2), with `c = 3 ^ k` the largest power of 3 with at most
the given number of bits, on one leased CPU, wall time of the whole file, medians of three trials
(one at `2 ^ 22`). A file that only imports `HexRealTactic` takes 13.4 s
(13.9 s in the second arm). The second arm raises the default to `2 ^ 40`
(`unguarded.patch`). The two arms ran as separate campaigns, not adjacent
pairs, so the table describes each arm on its own and supports no comparison
between them. Data and drivers: [`reports/bench-results/hex-reflect-fd531344/`](../../reports/bench-results/hex-reflect-fd531344/README.md).

| nominal bits of `c` | G1 (s) | G2 (s) | G1, limit `2 ^ 40` (s) | G2, limit `2 ^ 40` (s) |
|---|---:|---:|---:|---:|
| 16 | 13.3 | 13.7 | 12.7 | 14.0 |
| 2^12 | 12.9 | 13.9 | 12.8 | 13.6 |
| 2^14 | 14.3 | 15.2 | 14.7 | 15.2 |
| 2^16 | 14.8 | 14.3 | 14.9 | 14.7 |
| 2^18 | 16.2 | 16.3 | 16.2 | 16.2 |
| 2^20 | 18.7 | 18.7 | 17.9 | 18.9 |
| 2^22 | 18.7 | 18.6 | 24.1 | not run |

Only G1 below `2 ^ 14` bits and G2 at 16 bits are proved; every other run
stops with an error. At `2 ^ 14` and `2 ^ 16` bits G1 fails with a kernel
deep-recursion error rather than a heartbeat timeout. With the limit raised,
the largest excess of a run over the import-only run of the same trial is
12.4 s (G2 at `2 ^ 20`, first trial). The runs record only the whole-file time
and the first error, so they do not show which operations ran or whether the
limit fired; they do not reproduce a stall at `2 ^ 20` or `2 ^ 22` bits on
these goals.

Measured on one leased CPU of the shared host, with `normalizeM` run as the
session runs it (interpreted, polling `Core.checkSystem`, recording powers),
against core's native `normalize`, medians of six adjacent runs in alternating
`AB`/`BA` order
([`normalize.jsonl`](../../reports/bench-results/hex-reflect-6d2af9c7f/normalize.jsonl),
driver and context beside it):

| input | `normalize` (ms) | `normalizeM` (ms) |
|---|---:|---:|
| `(x^2+1)^1000` | 124 | 127 |
| `(x^2+1)^3000` | 1464 | 1478 |
| `(2x+3)^1500` | 519 | 531 |
| `(x+y+1)^200` | 910 | 938 |
| `(x+y+z+w+1)^30` | 493 | 507 |
| `(x_1+1)⋯(x_12+1)` | 335 | 337 |
| `x_1+⋯+x_10000` | 2.5 | 5.4 |
| `(x+y+1)^200` mod 7 | 32 | 33 |
| `(x^2+1)^1000` mod `2^61-1` | 238 | 242 |

On the sum of 10000 variables `normalizeM` takes 3 ms more than `normalize`,
about 0.3 µs a summand; on `(x+y+z+w+1)^30` it takes 15 ms more. A guard that scanned each operand's coefficients at every product
would cost as much as the product itself, which is why products are not
guarded. `(x^2+1)^6000` stops at `maxHeartbeats` 1000 after 49 ms and at 10000
after 0.58 s, and finishes within 100000 in 7.3 s; `(x+y+1)^400` stops after
48 ms, 0.58 s and 17.4 s at 1000, 10000 and 100000. The power loop runs at
constant stack depth. `(x+0)^(10^7)`, whose base has one term, is squared in
under a millisecond, and a balanced sum of `10^6` variables normalizes in 0.70 s.

A product of two large polynomials is not one native call: `normalizeM` polls
at every term of the left factor, so the longest uninterrupted step is one
`mulMon` and one `combine`, linear in the result so far. For factors that each
take from about a hundred to fifty thousand heartbeats to build, the longest gap
between two polls while `normalizeM` runs on the whole expression `p * q`,
building both factors and then the product, from its start to its last poll
(after the last poll the final `mulConst` and `combine` run). The factors' own
polls are included, so this is an upper bound on the longest gap within the
product:

| `p * q` | non-constant terms | `normalize` (s, one call) | `normalizeM` (s) | longest gap (ms) |
|---|---:|---:|---:|---:|
| `(x+1)^1000 (x+2)^1000` | 2000 | 0.8 | 0.8 | 0.6 |
| `(x+1)^2000 (x+2)^2000` | 4000 | 5.3 | 5.2 | 3.2 |
| `(x+1)^4000 (x+2)^4000` | 8000 | 48.1 | 49.5 | 26.1 |
| `(x+y+z+1)^20 (x+y+z+2)^20` | 12340 | 2.2 | 2.2 | 1.5 |
| `(x+y+z+1)^30 (x+y+z+2)^30` | 39710 | 27.6 | 26.0 | 16.5 |
| `(x+y+z+1)^40 (x+y+z+2)^40` | 91880 | 328.1 | 324.6 | 60.2 |

These are the second of two complete runs (`product-rerun.jsonl`). The first
(`product.jsonl`), on another leased CPU, agrees on the times of the first,
second and fourth products (the fourth's gap was 3.2 ms) and is slower on the
others: 58.2 and 50.8 s on the
degree-8000 product, 57.6 and 51.0 s with a 54 ms gap on the 39710-term one,
and 385 and 598 s with a 70 ms gap on the largest. Core's single call runs each of these to the end;
under `normalizeM` the two largest stop at the default `maxHeartbeats`, after
21 s and 41 s in the second run (58 s and 32 s in the first). The measured gaps
end at the last poll, so they omit the final `mulConst` and `combine`, and no
run sends a cancellation. The poll gap, not a product
of term counts, is what heartbeats and cancellation see, so the product needs
no term-count guard.

The reflected syntax is never larger than the reifier's walk, which polls
`Core.checkSystem` (below), so every other pure pass over it is linear in
work that heartbeats already bound. The number of atoms has no dimension either. Monomials are
dense `Mono n` vectors, so translating the normalized polynomial into a term
list costs O(terms · atoms); `polyTermsM` polls `Core.checkSystem` at every
term, so heartbeats and cancellation stop it. The proof quotes the sparse Grind
normal form instead (`quoteNormalM`, which polls at every term and variable),
so its literal is linear in the normal form's size, not in the atom count. No
goal is declined for its atom count.

Everything else is interruptible and has no budget dimension. Every `MetaM`
loop that builds proofs or quotes values calls `Core.checkSystem` once per
step, so `maxHeartbeats` and cancellation stop it promptly. Kernel
checking is also bounded: `addDecl` and `kernelVerdict` pass the cancellation
token, `maxHeartbeats` and `maxRecDepth` to the kernel, and the kernel reports
`(kernel) deterministic timeout` once it exceeds `maxHeartbeats`. `Lean.Meta.checkWithKernel` passes neither limit to the
kernel. Generated proofs are not checked separately at tactic time: each is
part of the final proof, or of an auxiliary theorem it references, and is
checked once when that declaration is added. A separate check would check the
same term twice, and no caller relies on it failing early. This library's own
test and conformance code that checks a term on its own passes these limits,
either with `Hex.Reflect.kernelCheck` or with a local helper through `addDecl`; so does
`Config.checkProofs`, which only test and benchmark-probe code sets. Some consumers' tests (in
HexRCF and the real-formula reifier conformance) call
`Lean.Meta.checkWithKernel`, which runs without these limits.
Measured with `decide +kernel` on a long `Nat` fold, on one leased CPU
(`kernel-fold-rerun.jsonl`), the kernel stops with `(kernel) deterministic
timeout` after 2.1 s, 3.7 s and 10.4 s at `maxHeartbeats` 1000, 4000 and
16000, and after 31 s and 65 s at 50000 and 100000, wall time of the whole
command: in this run time grows about linearly with the limit, at about
0.65 s per 1000 heartbeats. A first run on another leased CPU
(`kernel-fold.jsonl`) took 2.4 s, 5.3 s, 16.2 s, 95 s and 90 s, not monotone
in the limit. Heartbeats count allocations, not live memory, so a kernel reduction
that retains large terms can hold memory that grows with the limit, as on the
fold below; a proof-node
count would not bound that either, since it measures the proof term rather than
the kernel's reduction state. On that fold the peak resident memory, the same in
both runs, grew from 0.7 GB at 1000 to 5.9 GB at 50000 and 11.4 GB at 100000
(about 110 MB per 1000 heartbeats). At the default 200000 it reached 17.3 GB,
and the kernel stopped after 105 s and 132 s with a deep-recursion error rather
than the heartbeat timeout. Heartbeats bound the kernel's allocation, not its
resident memory, which only a process memory limit bounds.

There is no budget on the size of the source expression. Every walk of a
source expression caches by pointer (or by structural hash where a step
rebuilds its operands), so its cost follows the size of the source as a DAG,
not of its unshared tree; a tree count would charge every type and instance
argument at every operation. Lean's ring and semiring reifiers are the
exception: they walk the source as a tree and return tree-shaped reflected
syntax, so a DAG-shaped source such as repeated squaring has an exponentially
larger walk. Every node they visit reads the classification record through the
session's `getCommRing` or `getCommSemiring`, or allocates an atom through
`mkVar`; each of these calls `Core.checkSystem`, so such a walk stops at
`maxHeartbeats` or on cancellation. The walk is not counted, and no source is
declined for its size. A successful reification charges nothing for its
syntax; its normalization checks every power of a numeral literal against
`coefficientBits`.

Nested operations check the caller's limits rather than starting an unbounded
child budget. A check occurs before the operation it bounds. Exhaustion returns
a decline containing the dimension, limit, largest amount seen, requested
amount and, when the caller names it, the operation and its operand sizes.

Lean's `Sym.Arith.State.exp` and `getExpThreshold`, `setExpThreshold`, and
`withExpThreshold` govern numeral evaluation during classification and
reification. Hex configures that threshold explicitly, at most `2 ^ 24`, since
that evaluation is native `Nat.pow`, which aborts the process from the exponent
`2 ^ 32` at a base above `1`, but does not mistake it for a polynomial-expansion limit. The cap
bounds the exponent only: the kernel, replaying such a power of a base of more
than one word, can still refuse it below `2 ^ 24`. A caller that runs the entry
points inside its own `SymM` keeps its own threshold, whose default `2 ^ 20` is
within the cap, and must not raise it above `2 ^ 24`. Normalization is bounded by heartbeats and by
the coefficient-bit guard on each literal power.

Shared decline reasons distinguish at least unsupported view, unsupported
carrier, unresolved metavariable, missing capability, ambiguous provider,
unsupported source type, and budget exhaustion. An unrecognized operation
inside a valid ring expression is normally an atom, not a decline. Invalid
provider evidence, an out-of-range sealed variable, and an ill-typed generated
proof are failures rather than ordinary declines.

Diagnostics name the requested operation, carrier, exact relevant instances,
provider, unsupported source location, outstanding conditions, and consumed
budget where applicable. A batch consumer adds its own location, such as a
matrix entry index.

## Theory companion

The companion is specified in
[hex-reflect-theory](../../HexReflectTheory/SPEC/hex-reflect-theory.md). It supplies translations for
Mathlib carriers and relates the conversion to
`MvPolynomial (Fin n) R`. It contains no determinant, row-reduction,
characteristic-polynomial, gcd, or factorization algorithm.

## First consumers and parser adoption

The first symbolic consumers are the `det` and `char_poly` providers in
`HexMatrixReflect`, the future downstream symbolic extension of
the matrix tactics ([SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md)). They reify all entries in one batch, run the
existing verified matrix algorithm over `Hex.MvPoly`, and interpret the result
through this library's soundness theorem. The characteristic-polynomial
variable remains the `DensePoly` variable. It is not added to the environment
of matrix-entry atoms.

The three existing structural polynomial parsers have different futures:

- `HexRCF/Reify.lean` contains the duplicate parser for scalar ring syntax.
  Its ring-structural part duplicates this library's reifier. The shared
  reifier has proved rational and closed-divisor preprocessing for its grammar
  (`HexRealFormulaTheory/ReifyProof.lean`, `HexRealFormulaTheory/Reify/Arithmetic.lean`),
  but the grammars differ: `hex-rcf` also accepts closed inverses inside a
  divisor, such as `x / (2 : ℝ)⁻¹`, which the shared walk rejects. Migrating
  `hex-rcf` onto the shared reifier is post-release work; it would make
  released `hex-rcf` depend on `HexRealFormulaTheory`. Until then `hex-rcf`
  keeps its own parser. The RCF
  quantifier, Boolean-formula, denominator-clearing, and certificate code stays
  in `hex-rcf`.
- `HexPolyZTheory/PolyParse.lean` parses values of the source type
  `Polynomial R` into `Hex.ZPoly`. It is a typed polynomial translation, not a
  parser for scalar ring expressions. Its current direct consumers are the
  Berlekamp, Berlekamp-Zassenhaus, and real-root frontends. It stays until all
  owning frontends adopt a proved typed translation; factorization alone is
  not its retirement condition.
- `HexCharPolyTheory/CharPolyElab.lean` parses a user-supplied
  `Polynomial Int` result and constructs its existing characteristic-polynomial
  certificate. It stays until the matrix tactics of [SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md) replaces that frontend's
  literal and result reconstruction. `hex-reflect` does not parse
  `Polynomial.X` or `Polynomial.C` as part of its scalar language.

The planned generic expression arm in `HexMvFactor/SPEC/hex-mv-factor.md`
must consume `hex-reflect`; it must not introduce the temporary
`HexMvFactorTheory/Reify.lean` parser previously proposed there.
`HexCharPoly/CharPolyElab.lean` parses matrix literals rather than polynomial
ring expressions. It belongs to the planned the matrix tactics of [SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md) migration and
is not a fourth parser owned by this library.

No parser is deleted as part of this documentation issue or H0 itself.

## Pinned Lean declaration audit

This audit is against `leanprover/lean4:v4.37.0`, commit
`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. All paths below are relative to
`src/lean/Lean/Meta/Sym/Arith/` unless stated otherwise.

The current API is available in the pinned toolchain but remains unstable.
Lean's pending Grind migration may change names, types, namespaces, and
behavior. Public here means visible from the module, not promised stable by
Lean.

| File | declarations checked for the H0 boundary | status in the pinned source |
| --- | --- | --- |
| `Types.lean` | `RingExpr`, `SemiringExpr`, `Ring`, `CommRing`, `Semiring`, `CommSemiring`, `ClassifyResult`, `getArithState`, `modifyArithState` | Public. The expression types are abbreviations for `Lean.Grind.CommRing.Expr`; all are unstable. |
| `Classify.lean` | `classify?` | Public and cached in `Sym.Arith.State`; unstable. Every `try*` helper is private and must not be used. |
| `Insts.lean` | `CharInfo`, `getCharInfo` | Public; unstable. Hex reads the characteristic evidence recorded by `classify?` (`Ring.charInst?`), and re-synthesizes it with `getCharInfo` only to decide whether a cached commutative-ring classification is still current. `getIsCharInst?`, `getNoZeroDivInst?`, and the order-instance builders are public here and not used. |
| `MonadCanon.lean` | `MonadCanon`, `canonExpr`, `MonadCanon.synthInstance` | Public monad interface; unstable. H0 supplies the standalone implementation with `Sym.canon` and `Sym.synthInstance?`. |
| `MonadRing.lean` | `MonadRing`, `MonadCommRing`, `getRing`, `modifyRing`, `getCommRing`, `modifyCommRing` | Public monad interfaces; unstable. Their generic lift instances are public. |
| `MonadSemiring.lean` | `MonadSemiring`, `MonadCommSemiring`, `getSemiring`, `modifySemiring`, `getCommSemiring`, `modifyCommSemiring` | Public monad interfaces; unstable. Their generic lift instances are public. |
| `MonadVar.lean` | `MonadMkVar`, `mkVar`, `MonadGetVar`, `getVar` | Public monad interfaces; unstable. The lawful standalone pairing is owned by Hex. |
| `Functions.lean` | `getAddFn`, `getMulFn`, `getSubFn`, `getNegFn`, `getPowFn`, `getIntCastFn`, `getNatCastFn`, `getAddFn'`, `getMulFn'`, `getPowFn'`, `getNatCastFn'` | Public cached getters; unstable. `checkInst` and all `mk*Fn` helpers are private. Hex normally reaches the getters through reification and denotation. Public `getInvFn` was checked but is not used because division and inversion are atoms. |
| `Reify.lean` | `isAddInst`, `isMulInst`, `isSubInst`, `isNegInst`, `isPowInst`, `isIntCastInst`, `isNatCastInst`, `reifyRing?`, `reifySemiring?` | Public definitions; unstable. The reifiers require caller-supplied monad instances. The two reporting helpers are private. |
| `DenoteExpr.lean` | `denoteRingExpr'` | Public; unstable. Takes the sealed atom array; `denoteRingExpr` reads atoms from a `MonadGetVar` instance instead. `denoteRingExprCore` is private and must not be used. Public `denotePoly` is not needed by the initial proof route. |
| `ToExpr.lean` | `ofRingExpr`, the `ToExpr Lean.Grind.CommRing.Expr` instance, `mkIntLitK` and `ofPower` | Public; unstable. They quote the concrete reflected syntax and the monomials and coefficients of the normal form used by proof reconstruction. |
| `VarRename.lean` | no required declaration | Public `Lean.Grind.CommRing.Expr.renameVars` and `Expr.collectVars` were checked. They remain in the Grind namespace and are optional utilities, not substitutes for sealing checks. |
| `Poly.lean` | no required declaration | Its public `Lean.Grind.CommRing.Mon` and `Poly` utilities were checked. The initial conversion instead uses the normalization functions and soundness theorems in `Init/Grind/Ring/CommSolver.lean`. |
| `SafePoly.lean` | no required declaration | Public `toPoly?` and `PolyConfig` were checked. `toPoly?` is an interruptible `SymM` mirror of `Expr.toPoly`, `Expr.toPolyC`, and `Expr.toPolyS`, with optional term and degree limits; the conversion here uses copies of the `Init` normalizers that differ only in powers. |
| `Norm.lean` | no required declaration | Public `normalize?` is Lean's own polynomial normalizer. It owns its traversal (`visit`), reifies each node itself and builds polynomials with the `SafePoly` mirrors; it does not call `reifyRing?`, and it is not part of the H0 boundary. |
| `Kronecker.lean` | no required declaration | Public degree, coefficient and saturation estimates (`exprDegB`, `exprMajorant`, `satMul`, `satPow`) over reflected `RingExpr` syntax for the Kronecker certificates of `Init/Grind/Ring/Kronecker.lean`; not used by the conversion here. |

`Lean.Meta.Sym.SymM`, `SymM.run`, and `Sym.canon` are checked in
`Lean/Meta/Sym/SymM.lean` and `Lean/Meta/Sym/Canon.lean`. They are outside the
`Arith/` directory but are part of the required execution boundary.
`Sym.synthInstance?` and `Sym.instantiateMVarsS` were checked in
`Lean/Meta/Sym/SynthInstance.lean` and
`Lean/Meta/Sym/InstantiateMVarsS.lean` respectively.

The pure ring normalization and soundness declarations conversion follows are
`Lean.Grind.CommRing.Expr.toPoly`, `Expr.toPolyC`,
`Expr.denote_toPoly`, and `Expr.denote_toPolyC` in
`src/lean/Init/Grind/Ring/CommSolver.lean`; `toPoly` and `toPolyC` copy the
first two with powers computed by `powPoly`, and use that file's `Poly`
operations and their denotation theorems. They are public under that file's
`@[expose] public section`, but their namespace and representation are also
unstable until the Grind migration is complete.

`EvalNum.lean` was inspected because classification uses its public
`evalNat?`. `Sym.Arith.State.exp`, `getExpThreshold`, `setExpThreshold`, and
`withExpThreshold` were checked in `Types.lean`. H0 does not call `evalNat?`
or `evalInt?` directly. The
`ToExpr.lean` quoting instance is only for concrete syntax. It is not the
semantic proof boundary.

## Verification requirements

An implementation is accepted only when all of the following hold:

- a standalone batch enters `SymM.run` once, while a test adapter over a richer
  monad uses no nested run;
- canonicalization occurs before classification, cache lookup, and reification;
- unresolved relevant metavariables decline before state is cached;
- repeated atoms share one index, different atoms remain different, and every
  batch result uses one `Fin n`;
- wrong operation instances become atoms and do not reuse a view cached for a
  different instance;
- opening and closing `HexMvPolyTheory` scoped instances produces distinct
  exact-instance keys and never a cross-scope cache hit;
- characteristic-zero, positive-characteristic, casts, literal powers,
  symbolic powers, division-as-atom, and empty-environment cases exercise the
  soundness theorem;
- semiring batches reify and seal without exposing a ring conversion result;
- target-comparator conversion sorts terms, merges translated collisions, and
  removes coefficients mapped to zero;
- conversion proof tests use concrete reflected-data equality plus the
  soundness theorem, with no kernel decision of symbolic evaluation;
- cache tests distinguish every field listed under "Cache identity";
- conditional-result tests preserve order and deduplicate by provenance;
- budget exhaustion is a decline with exact usage, and malformed evidence is a
  failure;
- a DAG-shaped source (repeated squaring, 60 deep) stops at `maxHeartbeats`
  in the reifier walk rather than running without polling;
- `normalizeM` with a pure tick and guard agrees with `normalize` in every
  mode, reports to its guard every literal power it evaluates natively (a
  numeral power in either mode, a cast-literal power under `toPoly`) and the
  coefficient of every power `k ≥ 2` of a one-term base that it squares outside
  positive characteristic, and nothing else, `normalize` gives core's normal form on powers past `powRun` and on
  one-term bases, proofs of powers past core's kernel recursion limit
  (`(x₀ * x₁) ^ 1000` over `Int`, `(x₀ * x₁) ^ 600` over `ZMod64 2`, and
  `(1 + x₀) ^ 128` over `ZMod64 2` at `maxRecDepth` 128) and of literal
  `1` and `-1` past the kernel's `Nat.pow` limit (`1 ^ 10000000000`) are
  kernel-checked, and a large power of a sum
  stops at `maxHeartbeats` during normalization;
- importing a provider changes provider selection only, never the
  `Sym.Arith` view;
- source imports show immediate Hex dependencies only on `HexMvPoly` and
  `HexBasic`, consistent with `scripts/check_dag.py`;
- no `native_decide`, axiom, alternate ring parser, or copied Grind reifier is
  introduced.

## Explicitly deferred work

H0 does not provide rational, additive, module, noncommutative, or symbolic
exponent source views. It does not implement symbolic matrix frontends,
factorization adapters, rational-expression tactics, Grind propagation, or
case splitting. It does not ask Lean to change `Sym.Arith` and does not depend
on the tentative Lean API proposed in the draft material attached to
[PR #9437](https://github.com/kim-em/hex-dev/pull/9437).

Those features may consume the session and result protocol later. They may
not add temporary `Lean.Expr` parsers while waiting for fixed Lean views.
