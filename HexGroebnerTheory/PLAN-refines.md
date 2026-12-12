# Proving `computeWith_refines`

This is the proof plan for deliverable (a) of
[SPEC/Libraries/hex-groebner.md](../SPEC/Libraries/hex-groebner.md),
§Reference F4 and executable refinement. The statement is
`HexGroebnerTheory.Refines.computeWith_refines` in
[`Refines/Statement.lean`](Refines/Statement.lean), and the shared denotations
are in [`Refines/Basic.lean`](Refines/Basic.lean).

## Target

For a context, valid raw generators `F` and any random state, with
`m := toMonomialOrder (context.order.cmp n)`:

1. **Output.** If `computeWith context limits generators randomState` returns
   `.candidate c _`, then `{g | g ∈ c.polynomials.toList.map ⟦·⟧}` equals
   `{g | g ∈ f4 m F}`, and the leading monomials of `c.polynomials` strictly
   decrease.
2. **Settling.** There is an `L₀` such that every `limits` dominating `L₀` on
   all `Nat` fields (`Dominates`) settles. That is, with any scheduling and
   Boolean flags, on a supported route, the result is `.candidate` or a
   `.representation` hard cap (`HardCap`: index, exponent, degree, address).

Part 1 is reduced to `CandidateSpec`, already proved through `output_of_spec`.
`CandidateSpec` says the denoted candidate is a reduced Gröbner basis of
`Ideal.span F`, in strictly decreasing order; `f4_eq` then identifies it with
the reference output. The two open obligations are `candidate_spec`
(executable soundness) and `eventually_settled` (executable termination). This
file decomposes them.

## Architecture

The proof has three layers and a separate termination part.

- **Representation layer.** Packed bytes, the monomial arena and packed
  polynomials. These get denotations in `MvPolynomial (Fin n) (ZMod p)`, with
  invariants that later computation steps preserve.
- **Kernel contracts.** Each executable kernel gets a relational contract, a
  `Prop` stated in denotations. Each contract is proved once against the
  kernel's portable reference body, never against its optimized variants.
- **Driver invariant.** This is an invariant of the F4 checkpoint, preserved
  by input normalization, by each round and by finalization. It is proved
  using only the kernel contracts.
- **Termination (part 2).** Termination of the executable's own rounds, the
  settling bounds, and proofs that the internal checks never fire.

### Representation invariants (`Refines/Basic.lean`)

- `vec T n id` and `mono T n id` give the exponent vector of an arena
  identifier.
- `Coherent T n` holds the arity, the arena sizes, identifiers below `2^32`,
  cached degree and mask agreement, and injectivity (hash-consing).
  `TableValid` (in `Refines/Table`) is the full arena invariant including the
  hash index, and implies `Coherent`.
- `Extends T T'` says identifiers keep their exponents as the arena grows,
  which covers widening. Every successful `Computation` step extends the
  table, so earlier denotations remain valid.
- `denotePoly context T p := denoteRaw context (p.toRaw field T)`. The final
  `decodeBasis` applies exactly this decoding, so the candidate's denotation is
  the denotation of the final packed basis.
- `Canonical context T p` covers payload sizes, valid identifiers, nonzero
  canonical residues, and support strictly decreasing in `order context`. For a
  canonical polynomial, the leading monomial and coefficient are those of
  term 0.

## Module decomposition

Each row names a proof module under `HexGroebnerTheory/Refines/`, the
executable code it covers, the contract it establishes, and its stability.
"Stable" code is not being changed by current performance work. "Moving"
code is being rewritten. Its contract is fixed now, and its proof waits until
the rewrite lands.

| Proof module | Executable code | Contract | Stability |
|---|---|---|---|
| `Basic` | none | the definitions above | done |
| `Packed` | `Packed`, `PackedWord`, `Polynomial.append`/`scale`/`monic`/`toRaw`, `Computation.inverse` | byte read/push/extract laws; `denotePoly` as a sum; stability under `Extends`; leading term of a canonical polynomial; scaling and monic normalization denote nonzero scalar multiples; Fermat inverse | stable |
| `Table` | `MonomialTable.internOwned`/`combineOwned`/`productsWith`, `MonomialIndex`, `Native.Monomial` bodies, `Computation.intern`/`combine`/`products` | `TableValid → Coherent`; hash-consing (an existing vector returns its identifier); LCM, product and quotient are coordinatewise max, sum and difference; extension on success and failure | stable (narrow-products changes C only) |
| `Compare` | `MonomialTable.compare`/`divides`/`exponentsAt`, `Pairs.coprime`, `Computation.sort`/`sortSupport` | packed comparison equals `order.cmp` and the transported Mathlib order; `divides ↔ ≤`; `coprime ↔` disjoint supports (product criterion hypothesis); stable sort is a decreasing permutation | stable |
| `Queue` | `PairHeap`, `PairQueue.resolve`/`push`/`pop`/`chain`/`select`, `installBuchberger` | heap multiset semantics; `chain` soundness for resolved and proper-LCM chains; `select` partitions the popped pairs into selected, resolved-chain and proper-chain pairs; Buchberger installation resolves product pairs and queues the rest | stable |
| `Index` | `ReducerIndex.build`/`find`/`divisors`, `Native.Trie` bodies, `Computation.minimal` | reducer lookup is sound and complete (a divisor exists exactly when `find` returns one); `divisors` is sound; `minimal` keeps one element per minimal leading monomial | stable |
| `Install` | `Native.Install.planWith`/`plan`, Gebauer–Möller `PairQueue.install` | plan semantics (product, equal-LCM group, criterion M, and retirement: UPDATE removes an old member from eligibility when the new leading monomial divides its leading monomial); each omitted pair cites a middle member under the coverage measure of `Coverage` | stable |
| `Multiply` | `Polynomial.multiply`, `ReducerCache.multiply` | `⟦multiply p u⟧ = X^u · ⟦p⟧`, canonical; cache hits return the exact product | stable |
| `Normalize` | `Polynomial.normalize` | canonical, and `⟦normalize r⟧ = denoteRaw r` for valid `r` (repeated monomials summed) | stable |
| `Rows` | `PairRows.prepare` | every row is a monomial multiple of a basis member; one known reducer per LCM; each selected S-polynomial is a difference of two rows with the same LCM | stable |
| `Columns` | `ColumnMap`, support queue and bitmap (`queueSupport`, `resetSupport`, `sortSupport`, `Native.Support`/`Columns` bodies) | the support queue holds each queued identifier once; columns are the queued identifiers in strictly decreasing order; `encode` maps a support to increasing column indices | stable apart from `Symbolic` |
| `Preprocess` | `SymbolicMatrix.prepareWith` | **symbolic preprocessing closure**: the columns contain every support monomial; every column divisible by a basis leading monomial has exactly one reducer, whose leading monomial is that column; reducers are monomial multiples of basis members with pairwise distinct leading monomials | moving (signature slice 3, frames) |
| `Matrix` | `Elimination.reference` (`EliminationKernel`, `Matrix`, `MatrixValidation`, `MatrixState`) | `EliminationSpec`, see below | reference stable |
| `Dispatch` | `Elimination.run`, `eliminateWith`, `reduceRowsWith` | equal to `reference`. `run_spec` and `finish_reference` cover only the untraced `native := true` path. The `nativeRows := false` scalar body needs its own agreement theorem. | moving (frames #11122, grouped and threaded) |
| `Solve` | `SymbolicMatrix.translate`/`solve`/`decode`/`interreduce`/`eliminate`/`reduce`, `Polynomial.remainderWith` | lifts `EliminationSpec` to denotations (below) | moving |
| `Round` | `F4.reduceInput`/`start`/`select`/`commit`/`round` | preserves the driver invariant | moving (handover touches `F4.lean`) |
| `Final` | `F4.interreduce`, `decodeBasis`, `decode` | from a Gröbner basis: minimal, fully tail-reduced, monic, sorted strictly decreasing | moving (small) |
| `Driver` | `resumeWith`, `computeWith` | loop invariant gives `candidate_spec` | moving |
| `Signature` | `Signature/*` | see §Signature route | moving, deferred |
| `Settle` | all | `eventually_settled`; see §Termination | after the rest |

### `EliminationSpec`

Columns are indices into a strictly decreasing monomial list, so the leading
entry of a row is its smallest column. Rows denote polynomials through the
column list. Take valid input: canonical rows in increasing columns, with
reducers whose leading columns are pairwise distinct. A successful result has
these properties.

- **Row-space preservation.** The `K`-span of the reducers together with the
  new target rows equals the span of the reducers together with the targets.
- **Echelon form.** New target rows are nonzero and monic. Their leading
  columns are pairwise distinct and distinct from every reducer leading column.
- **Pivot coverage.** No new target row has a nonzero entry in a reducer's
  leading column. After back-substitution, which is on by default, no new row
  has a nonzero entry in another new row's leading column.
- **Independent reduction** (`reduce`). Each output is its target minus a
  combination of reducers, keeps its position and scalar, and has no entry in
  any reducer leading column.
- **No internal error.** Valid input never yields a `MatrixError` other than
  exhaustion. Part 2 needs this.

Proved as `Elimination.reference_spec` (`Refines/Matrix`). Three findings
shape how `Solve` uses it.

- **Reducer pivots are copies.** They are rescaled or reduced copies of the
  reducers, not the reducers themselves.
- **Duplicate reducer leads are accepted.** A reducer whose lead slot is
  already taken is reduced and installed at a new lead, or dropped.
  `Preprocess` must therefore supply pairwise distinct reducer leads. Then
  every reducer is installed by scaling, and its pivot has the reducer's
  leading monomial, which `repBelow_of_mem`'s `hN` needs.
- **Pivot attribution is valid but not exact.** Each target pivot is
  attributed to a target with a nonzero multiplier, but the attributed target
  need not be the one the kernel actually used. With one target, the
  attribution is forced.

Through `Solve`, these become the hypotheses of `Reference.repBelow_of_mem`.

- `R` is the reducers together with the targets.
- `E` is the reducers together with the new rows. `E` is echelon and spans the
  same space as `R`.
- `N` is the new rows.

Every member of the span of `R`, and in particular every selected
S-polynomial, then has a standard representation over the basis together with
`N`, strictly below its pair LCM.

### Driver invariant

Write `B` for the basis array, `T` for the arena, `Q` for the queue, and `⟦·⟧`
for `denotePoly context T`. At a `.pairs` checkpoint the following hold.

1. `TableValid T n`. Every basis polynomial is canonical, nonzero and monic.
   Every queued pair's LCM identifier denotes the LCM of its two leading
   monomials.
2. **Ideal preservation.** `Ideal.span ⟦B⟧ = Ideal.span F`.
3. **Resolved pairs.** For every `key i j ∈ Q.resolved`, the S-polynomial of
   `⟦B[i]⟧` and `⟦B[j]⟧` has a representation over `⟦B⟧` strictly below its
   LCM (`RepBelow`).
4. **Pair-criterion soundness and coverage.** There is a ghost level function
   `lev`, fixed when the larger index is installed. With
   `μ(i,j) = (lcm, max i j, lev i j)`, every pair `i < j < B.size` satisfies
   one of the following.
   - It is queued.
   - It is resolved, as in item 3.
   - It cites a middle member `k`, whose leading monomial divides the pair LCM,
     with `μ(i,k) < μ(i,j)` and `μ(k,j) < μ(i,j)`. This covers proper-LCM
     chains and Gebauer–Möller omissions (M, F and retirement). Pruning old pairs by B_k is the proper-LCM chain test at selection.
5. **Gebauer–Möller frontier.** `Q.active` is ascending and below
   `Q.frontier`, and every index below the frontier has been installed. This
   is the eligibility metadata described in the `PairQueue.install` docstring.
   The invariant also records a retirement witness for every index below the
   frontier that is not active. That witness is a replacement `k > i` whose
   leading monomial divides that of `i`, and the chain of replacements reaches
   an active index. An ascending `active` array alone does not justify
   skipping a retired index.
6. **Pair metadata.** Heap pairs and resolved keys have endpoints in range,
   with `left < right`.

At `.interreduce` the invariant keeps items 1 and 2, together with
`IsGroebnerBasis`. At `.complete` it is `CandidateSpec` for the decoded basis.
Only `computeWith` is in scope. It returns at the first failure, so the
invariant is needed only on successful steps. A theorem about `resumeWith`
would also need table validity and extension on failure prefixes.

On an empty queue, items 3 and 4 give the hypothesis of `groebner_of_cover`,
so `⟦B⟧` is a Gröbner basis of `Ideal.span F`. Each step preserves the
invariant as follows.

- **Input normalization** (`reduceInput`, `start`). `Normalize` gives
  canonical inputs with the raw denotations. Elimination with no reducers
  gives an echelon basis with the same `K`-span, hence the same ideal.
  Installing every index starts the coverage.
- **A round** (`select`, then `round`, then `commit`).
  - `Queue.select` removes popped pairs. A resolved-chain pair is covered by
    `RepBelow.chain` from two resolved pairs. A proper-chain pair is covered
    by citing `k`, since both of its cited LCMs strictly decrease.
  - Each selected (kept) pair gets `RepBelow` over `B ++ N` from
    `repBelow_of_mem`, using `Rows`, `Preprocess` and `Solve`.
  - `RepBelow.subset` keeps old resolved pairs valid as the basis grows.
  - `commit` then resolves the selected pairs and installs the new indices,
    using `Queue` (Buchberger) or `Install` (Gebauer–Möller).
- **Unit exit.** A monic element of degree zero is `1 ∈ Ideal.span F`, so
  `{1}` is the reduced basis. Unit detection skips back-substitution, so the
  other pivots may be unreduced. This is harmless, since only the unit is
  kept. It requires recording `N ⊆ span R`, so that the unit lies in the
  ideal.
- **Finalization** (`Final`). For each input tail `t` with output `r`, each
  tail path proves three things. First, `t − r ∈ Ideal.span minimal`. Second,
  no term of `r` is divisible by a leading monomial. Third, every term of `r`
  is below the original lead, which justifies prepending the lead without
  merging. The batch path gives one output per nonzero input tail, in order,
  including zero outputs. `remainderWith` gives at most one target pivot, and
  undoing its normalization multiplier gives the unscaled residual.
  - `Index.minimal` gives a minimal Gröbner basis.
  - Every tail reduction is a full reduction. Its symbolic closure is complete
    (`Index` completeness through `Preprocess`). Every reducible column has a
    pivot, and independent reduction clears every pivot column, so no tail
    term is divisible by a leading monomial.
  - The lead term plus the reduced tail has the same leading monomial and
    stays in the ideal.
  - `monic` and `sort` give `IsReduced` and strictly decreasing order.

Part 1 needs neither closure completeness in the rounds nor termination. A
round's correctness only needs its rows to be monomial multiples of basis
members (`repBelow_of_mem`). Closure completeness is needed only for the final
full reduction and for termination.

## Termination (part 2)

This part has five components.

1. **Value and cost separation** (`Refines/Settle/Basic.lean`). A workspace has
   *data*, `Settle.data w` (the monomial table with its work field zeroed, and
   the support scratch), and *counters*, its `Statistics`. Once allowances are
   large the data stop depending on `Limits`, but counters need not (chunking
   by the remaining work), and starting counters differ between calls. The
   judgment therefore fixes data and bounds counters.
   - `Flags` are the non-allowance fields (scheduling, route, the seven Boolean
     flags). Every judgment fixes a profile `fl`; `Settle.uniform` takes the
     maximum of the thresholds over the finitely many profiles.
   - `Cost` is headroom on the six budgeted counters: `work`, `allocatedBytes`
     (checked against `packedBytes` with the table bytes, which are data, so a
     cost includes the bytes of the tables it reaches), `pairs`, `rounds`,
     `matrixEntries` and `matrixRows`. `c.Fits s L` says `L` exceeds the
     counters `s` by `c`, and `c.Within s t` says `t` exceeds `s` by at most `c`.
     The other allowances (`monomials`, `basis`, `variables`, `batchSize`,
     `threads`) are compared only with data, so they are absolute thresholds.
   - `Run x fl L₀ c d r d'`: for every `L` of profile `fl` with
     `Dominates L₀ L`, and every start workspace `w` with `data w = d` and
     `c.Fits w.statistics L`, `x L` returns `r`, ends with data `d'`, and raises
     the counters by at most `c`. `At` is the same from one start workspace.
   - `Settles x fl d Q := ∃ L₀ c r d', Run x fl L₀ c d r d' ∧ Exit Q r d'`,
     where `Exit` allows a success satisfying `Q` or a `.representation e` with
     `HardCap e`. This is the judgment every kernel proves.
   - Composition: `Settles.bind` (thresholds take `sup`, headroom adds),
     `pure`, `throw` (hard caps only), `map`, `ite`, `post`, `congr`
     (computations that agree once allowances are large: flag reads and
     stabilised expressions such as `max 1 L.batchSize`), `get_bind` (the
     continuation depends only on data), `modify` (counter-only updates),
     `forIn_list` and `forIn_range` (invariant indexed by the remaining list),
     and `fuel` for `for _ in [:n L]` loops whose remaining-iteration bound is
     below `n L` once allowances are large. Code that reads counters (as in
     `spend`, `minimal`, `find`, `solve`) is proved at the `Run`/`At` level
     with `Run.get_bind`, `At.set`, `At.bind`. `Settles.eventually` turns a
     `Settles` from the start workspace into the `Eventually` statement that
     `eventually_settled` needs.
   - A limit read stabilises in one of three ways. *Exhaustion checks and
     gates on remaining budget* (`x + n > L.work`, `fit`, `affordable`,
     `min (L.work - w) 32768`, trie and reducer-cache gates, the matrix
     admission gates on `MatrixLimits.work`/`packedBytes`) are discharged by
     headroom: the cost includes every charge and every gate requirement, so
     optional preparations are always enabled in the settled run. *Absolute
     thresholds* (`L.monomials` against `table.count` and the closure fuel,
     `L.basis`, `L.variables`, `max 1 L.batchSize` against the heap size,
     `min L.threads 255`) go in `L₀`. *Flags* are fixed by the profile, so no
     agreement theorem between native and portable bodies is needed here.
   - Internal `.representation .index` failures (`supportStep`, `row`,
     `Install.plan` status) are hard caps under `Settled`, so `eventually_settled`
     need not refute them. `.matrix`, `.arity`, `.coefficient` and `.storage`
     must be refuted, as must every `.exhausted`.

   Kernels for wave 2. Each proves `Settles (fun L => f … L …) fl d Q` from data
   satisfying the invariants listed, for every profile with `route = .f4`. `Q`
   is that kernel's existing contract plus the invariants for its successor.
   - Primitives (`Settle/Prim*`, this stream): `spend`, `spendEach`, `allocate`
     (address cap), `intern`/`combine`/`products` (thresholds `monomials >
     count`, headroom on work and bytes; exits `.index`/`.exponent`/`.degree`/
     `.address`; `.arity`/`.storage` refuted from `TableValid` with
     `Normalize.intern_failure` and `combine_spec`), `inverse`, `sort`,
     `sortSupport`, `resetSupport`, `queueSupport` (from `SupportValid`),
     `Polynomial.normalize`/`scale`/`monic` (from `RawValid`).
   - `Index`: `ReducerIndex.build` (trie `encode` gate: headroom of its charge
     and bytes, so `packed` is the checked view), `find` (native lookup with
     `min (L.work - w) 32768`: a quantum of 32768 declines before the
     remaining-work test, so status 2 never occurs with that headroom),
     `divisors`, `Computation.minimal` (`affordable ≥ basis.size`). Needs the
     `Index` contracts.
   - `Multiply`: `Polynomial.multiply`, `ReducerCache.multiply` (insertion gate
     by headroom; the 16384-entry cap is data). Needs `Multiply` contracts.
   - `Queue`/`Install`: `PairQueue.push`/`pop`/`resolve`/`chain`/`select`
     (threshold `batchSize ≥ heap.size`), `installBuchberger`,
     `chargeScan` (fast path by headroom), `install` (`fit ≥ active.size` by
     headroom on `pairs` and `work`; `plan.status` only gives `.index`). Needs
     the `Queue` and `Install` contracts.
   - `Rows`/`Columns`: `PairRows.prepare`, `ColumnMap.build`/`encode`.
   - `Preprocess`: `SymbolicMatrix.prepareWith` (fuel `[:L.monomials]` with
     threshold above the final queue size, then the `.exhausted .monomials`
     check is false; initial-reducer `.matrix .dimensions` refuted from the
     distinct-leading-monomial precondition). Needs `Preprocess` closure.
   - `Matrix`/`Solve`: `eliminateWith`/`reduceRowsWith` as pure functions of
     `MatrixLimits` (result and `MatrixStats` fixed once `columns`, `rows`,
     `outputEntries`, `packedBytes`, `work` exceed thresholds; `traceNodes` is
     the default and unused without provenance), then `translate`, `solve`,
     `decode`, `interreduce`, `eliminate`, `reduce`, `remainderWith` at the
     `Run` level (`solve` reads the counters to build `matrixLimits`).
     Refuting `.matrix` uses `Refines/MatrixErrors`.
   - `Round`/`Final`: `F4.degree`, `unit`, `install`, `reduceInput`, `start`,
     `select` (`rounds` headroom 1 per round), `commit`, `round`,
     `interreduce`, `decodeBasis`, `step`, against the driver invariant.
   - Assembly (`Settle/Measure`): `resumeWith`'s `Id` loop over
     `[:L.rounds + 4]` takes the round measure of components 2 and 4 as its
     fuel bound; each `F4.step` gives `Settles.eventually`; `Settle.uniform`
     removes the profile.
2. **Round termination.** In a round with new rows, each new leading monomial
   lies outside the leading monomial ideal of the basis. A divisible column
   would have a reducer with that leading monomial (`Preprocess` closure
   through `Index` completeness), contradicting echelon distinctness. This is
   an `Extends` step, well-founded by `extends_wf`. A round without new rows
   strictly shrinks the queue (`Queue.select`), even when it keeps no pair.
   The lexicographic product of the two is well-founded. Symbolic closure
   terminates by König's lemma: it is finitely branching, and the monomial
   order strictly decreases along every path. The column being processed is
   excluded from the descent, since it is the reducer's own leading
   monomial. The driver's `rounds + 4` loop must also absorb the input step,
   the empty-heap transition, finalization and decoding.
3. **No internal failure.** Every `.matrix`, `.storage`, `.arity`, `.invalid`
   and internal `.representation .index` check is refuted from the driver
   invariant. Examples are `plan.status`, `ColumnMap.encode`, missing LCM
   groups, and validation of canonical rows.
4. **Assembly.** Take the trajectory reached once the thresholds hold. `L₀`
   is the sum of its cost bounds. Take the maximum of that over the finitely
   many value-relevant flag choices: scheduling, `gebauerMoller` and
   `batchInterreduce`. `threads` is clamped to 255 and does not affect values.
   Native flags do not affect values by the agreement theorems.
5. **Exits.** The only remaining exits are success and hard caps.

## Scope: routes covered

`computeWith_refines` is scoped to the plain F4 route, with the hypothesis
`limits.route = .f4` in both parts. The other routes are handled as follows.

- **`.signature` and `.auto` (signature F4, slice 2).** These are a separate
  obligation, `computeWith_refines` on a signature route, stated with the same
  conclusions once signature F4 settles. A labelled phase that runs to
  completion hands its basis to final interreduction with no plain pairs.
  That needs the signature Gröbner basis criterion below, and the current
  matrix path breaks its pivot rule. `.auto` on an unsupported context runs
  plain F4 from the start, and its handover restarts plain F4 from the input
  generators. Both of those paths reduce to the plain proof plus the fact
  that the decision to hand over preserves the input. Only a completed
  labelled phase needs signature theory.
- **The extension-field route (`HexGroebner/Extension.lean`).** This is a
  separate algorithm over `GF(p^k)` and `GF(2^n)`, not `computeWith`. Its
  results reach callers only through certification, so `checkBasis_sound`
  already proves them correct. A refinement theorem for its uncertified
  candidate would be a new deliverable; it is not part of (a).

## Signature route

`computeWith` dispatches to signature F4 when `limits.route = .signature`.
The deferred signature obligation quantifies over that choice. The labelled phase states "no
termination or completeness claim is made", so the route needs its own
argument. There are two options.

Today an empty signature queue yields `.interreduce`, which `resumeWith`
copies into the plain checkpoint without installing any plain pairs. The
labelled basis must therefore already be a Gröbner basis.

- **Handover.** If signature slice 2 ends every labelled phase by handing the
  labelled basis to plain F4 with full pair installation, then the plain
  driver invariant holds at the handover. The route then needs only ideal
  preservation and canonicity of the labelled basis, plus a bound on
  reaching the handover, plus plain-F4 termination.
- **Signature criterion.** Otherwise it needs the signature Gröbner basis
  criterion (Eder–Faugère survey: a signature basis with every regular
  S-pair processed, under sound syzygy, rewrite and 1-singular criteria, is a
  Gröbner basis) and termination of the labelled rounds.

Two concrete facts constrain the second option. Codex ran both cases with
portable flags, over 𝔽₇ in grevlex with `x > y > z`.

- **Pivot rule.** With input `(2yz²+3y³+4xyz, 3x³, 4yz+3+5x²z)`, round 6 has
  a selected row and a duplicate reducer with the same signature and lead
  `xz⁵`. The duplicate is reduced by the selected row's pivot without a
  signature comparison. This violates the SPEC's requirement that pivots
  apply only from strictly smaller signatures. The output was still correct.
- **Termination measure.** With input `(x³+3y²z+y², 6xz+2x+4xy, 6z+6xz²+2xy)`,
  round 2 appends one row with lead `y²z³`, which is already divisible by the
  old lead `yz`, and leaves the pending count at two. The plain
  leading-ideal-growth and queue measure therefore does not apply to labelled
  rounds.

The `Signature` module is deferred until slices 2 and 3 land.

## Coping with performance work

1. **Prove against the portable reference once.** Every optimized kernel
   already has an agreement theorem with a portable body. Examples are
   `Packed.read_eq`, `combineOwned_spec`, `productsWith_spec`,
   `attemptPortable_spec`, `Elimination.run_spec` and
   `MatrixState.finish_reference`. Performance PRs already maintain these
   theorems. Semantic contracts are proved only for the portable body (for
   example `Elimination.reference`), so a native, grouped, threaded or
   pausable change re-proves agreement and never touches the semantic proof.
2. **Relational contracts at module boundaries.** `Round`, `Final` and
   `Driver` use contract lemmas, never unfoldings of kernel internals. A
   rewrite of `Symbolic` (signature slice 3) or `F4.lean` (handover) re-proves
   only that module's contract lemma.
3. **Counter-agnostic correctness.** Part 1 lemmas are stated "on `.ok`", with
   frame conditions on the arena and support scratch only. Cost lemmas for
   part 2 are separate (`charges ≤ f(sizes)`), so changes to the work model
   touch only them.
4. **Freeze points.** These signatures are treated as frozen:
   - `Elimination.reference`;
   - the `SymbolicMatrix` fields;
   - the `PairQueue` fields;
   - `ReducerCache.multiply`'s exactness.

   A change to any of them must state its effect on this plan in its PR.
5. **Order of work.** Stable modules are proved now. Proofs of moving modules
   start once their rewrites merge, against the contract statements already
   fixed here.

## Dependency order and streams

```
Basic ─┬─ Packed ─┬─ Multiply ─┬─ Rows ──────────────┐
       ├─ Table ──┤            └─ Normalize          │
       ├─ Compare ┴─ Index ─┬─ Columns ─ Preprocess ─┼─ Solve ─ Round ─ Driver ─ Settle
       ├─ Queue ────────────┤                        │      └─ Final ┘
       ├─ Install ──────────┘          Matrix ─ Dispatch ┘
       └─ Statement (composition; `candidate_spec`, `eventually_settled` open)
```

The first wave is Packed, Table, Compare, Queue, Index and Install, run in
parallel on disjoint files. The second wave is Multiply, Normalize, Rows,
Columns and Matrix. The third wave is Preprocess, Solve, Round and Final,
once the moving modules settle, followed by Driver and Settle. The signature
route comes last, or with its handover.

## Premise findings

1. **An unsupported signature route is `.invalid` under every allowance.**
   `computeWith` returns `.invalid .route` when
   `limits.route = .signature` and `!Signature.supports context` (for
   example lex order), regardless of limits. Part 2 as worded in the SPEC
   ("any scheduling and Boolean flags") does not constrain `route`, so it is
   false as written. The statement is scoped to `limits.route = .f4`
   (§Scope: routes covered).
2. **The signature route has no correctness argument yet.** See
   §Signature route. The deliverable includes it.
3. **`.representation .index` is overloaded.** It reports the genuine
   identifier cap and also internal invariant failures (`plan.status ≠ 1`,
   `ColumnMap.encode` failure, a missing LCM group, support geometry). Part 2
   allows hard-cap `.index`, so as stated it would not exclude those internal
   failures. The same holds for `.exponent` from a nondividing quotient, and
   for `.address` from a rejected column-buffer provider after
   addressability was checked. The plan still proves they never fire
   (§Termination, item 3), but only distinct error codes would make the
   statement itself exclude them.
4. **The signature route breaks its own SPEC contracts.** See §Signature
   route: the pivot rule is violated, and the plain termination measure does
   not apply to labelled rounds.
