# Extending `computeWith_refines` to the signature routes

This is the proof plan for extending
`HexGroebnerTheory.Refines.computeWith_refines`
([`Refines/Statement.lean`](Refines/Statement.lean), plan
[`PLAN-refines.md`](PLAN-refines.md)) from `limits.route = .f4` to
`.signature` and `.auto`. It describes the signature code on `main`
(`HexGroebner/Signature/`, `HexGroebner/NativeSignature.lean`, and the driver
`resumeBasis` in `HexGroebner/F4.lean`) and the cover argument of SPEC
`hex-groebner.md` §Signature-based F4, step 3.

## 1. Target statement

### 1.1 Part 1: output, on every route

Part 1 drops the route hypothesis. Part 2 is unchanged:

```lean
theorem computeWith_refines (context : Context) (generators : Array RawPolynomial)
    (randomState : UInt64) (valid : ∀ r ∈ generators, RawValid context r) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    let F := generators.toList.map (denoteRaw context)
    (∀ (limits : Limits) (c : Candidate) (statistics : Statistics),
      computeWith context limits generators randomState = .candidate c statistics →
        {g | g ∈ c.polynomials.toList.map (denoteRaw context)} = {g | g ∈ f4 m F} ∧
        ∀ i j : Fin c.polynomials.size, i < j →
          m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
            m.toSyn (m.degree (denoteRaw context c.polynomials[i]))) ∧
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      limits.route = .f4 → Settled (computeWith context limits generators randomState)
```

The current theorem is the special case: its part 1 is this one with an
extra, unused hypothesis `limits.route = .f4`. Part 1 of this statement is
`Output context generators randomState` (`Refines/Statement.lean`). Part 2
widens to `.auto` only after §1.3.

Part 1 is equality with the reference output, not something weaker. As on
the plain route, it reduces to `CandidateSpec` (a reduced Gröbner basis of
`Ideal.span F`, in strictly decreasing order), and `output_of_spec` converts
that into equality through `f4_eq`, that is, through `reduced_unique`. Only
the proof of `candidate_spec` changes: it loses its `route` hypothesis.

Whether this statement can be proved depends on how the executable behaves:

- **Resource limits.** Part 1 only speaks about `.candidate` results. Every
  allowance check either throws, leaving a non-candidate, or charges only
  counters. The `.work` cap of `SymbolicMatrix.ordered` returns no pivots
  normally (`(none, subs)`), and the round turns that into a handover. No
  limit changes a value that later becomes part of a candidate without
  passing through one of the invariants below.
- **Handover.** Every handover throws the labelled state away. The gates are
  `.context` (before input, from `initialState`), `.binomial` and `.coprime`
  (`Signature.F4.direct`, after input elimination), and `.dense`, `.work`,
  `.early`, `.gap`, `.outgrown`, `.divisible`, `.pairs` and `.rounds`
  (`Signature.F4.round`). Plain F4 then runs either from `generators`, when
  the echelon form is empty (only `.context`), or from `checkpoint.echelon`
  through `F4.restart = F4.start`. A candidate after a handover is therefore
  a plain-F4 candidate whose starting basis spans `Ideal.span F`. The
  decision to hand over needs no proof. It only has to preserve the echelon
  form.
- **Round cap.** At `Signature.F4.roundCap = 10⁶` committed labelled rounds
  with signatures pending, `.auto` hands over (`.rounds`) and `.signature`
  throws `ComputeError.route`, which `fail` turns into `.invalid`. Neither is
  a candidate path that needs signature theory.
- **Completed labelled phase.** An empty pending set moves to `.interreduce`
  with no plain pairs installed. So the labelled basis must already be a
  Gröbner basis of `Ideal.span F`. This is the only route that needs
  signature theory, and the Gao–Volny–Wang cover criterion supplies it
  (§2.1, §2.4).
- **Unit exits.** A degree-0 element in the echelon form (signature
  `input`) or among a round's new elements gives `{1}`. Each such element is
  a monic pivot of a row that lies in the ideal.
- **Failure modes.** `.invalid`, `.internal`, `.exhausted` and
  `.representation` are not candidates, so part 1 says nothing about them.

The statement is not vacuous: the hypothesis is the executable's own
success, with no extra assumption about the route's behaviour. One unsound
shape must be avoided. It must not be stated, or proved, that the labelled
basis is a signature Gröbner basis *below each selected signature*. SPEC
step 3 states why: a pair installed later in the same degree class can yield
an element of smaller signature that regularly top-reduces a consumed
1-singular row. The proof below only needs the property at the end of the
labelled phase.

### 1.2 What part 1 does not need

The proof needs none of the following. Each would be a heavy lemma, so it
matters that the argument avoids them.

- Completeness of signature symbolic preprocessing (every column having its
  least-ratio reducer), and the reducer drop rule.
- Signatures being selected in increasing order, or each selected only once.
- Exactness of the handover gate thresholds and counters.
- Completeness of the syzygy scans and of the selection screen. A missed
  syzygy only leaves a signature pending. It is the soundness of a positive
  answer that is used.

### 1.3 Part 2: settling on `.auto`

Part 2 cannot simply be widened.

- `.signature` stays out. On an unsupported context it returns
  `.invalid .route`, and at the round cap it fails with `ComputeError.route`.
  Neither is `Settled`, under any allowance. It is a part-1-only route.
- On an unsupported context, `.auto` is plain F4 from the start. On a
  supported context every labelled phase ends after at most `roundCap`
  committed rounds, by completion, a unit or a handover (M5). Settling then
  needs `Stable` labelled steps and a way past the gates that read
  charged-work counters, which the `Stable` framework projects out of its
  values (M4).

Recommendation: prove part 1 for all routes first. The round cap gives the
labelled phase an allowance-independent bound, so part 2 for `.auto` is an
extension of the existing `Settle` framework once M4 is decided (§2.6).

## 2. Decomposition

### 2.1 Abstract signature theory (stream A, `HexGroebnerTheory.Signature`)

Notation: a field `K`, `σ = Fin n`, a monomial order `m`, and generators
`f : Fin r → MvPolynomial σ K`. Module terms are `Fin r × (σ →₀ ℕ)`, read
`(i, t) = t·eᵢ`. A module element is `u : Fin r → MvPolynomial σ K`, with
image `⟦u⟧ = Σ uᵢ fᵢ`. The development lives in
`HexGroebnerTheory/Signature/{Basic,Cover}.lean`.

**A1. Schreyer order.** The key of `(i, t)` is
`(m.toSyn (t + m.degree (f i)), i)`, compared lexicographically. It is a
well-founded linear order, and multiplying by a monomial is strictly
monotone. Within one index, `t ↦ t + lm fᵢ` is injective and preserves order
and divisibility (`Term.schreyer`, `dvd_iff_schreyer`). These are the facts
`Signature.Basic` relies on when it stores only the Schreyer monomial.

**A2. Signatures.** `sig m f u : WithBot (Term m f)` is the key-maximal term
of `u`, with `sig 0 = ⊥`, so `sig d < ↑T` also covers `d = 0`.

- `sig_mul`, `sig_smul`: `sig (X^t • u) = t · sig u`, and scaling by a
  nonzero constant keeps it;
- `sig_sub_lt`, `sig_add_of_lt`, `sig_sum_lt`: cancellation lowers the
  signature, and a strictly smaller summand does not change it;
- `degree_le_sig`.

`Labelled m f s g` is `∃ u, eval f u = g ∧ sig m f u = ↑s`, and
`Syzygy m f s` is `∃ z, eval f z = 0 ∧ sig m f z = ↑s`. A label is a
representation of that signature, not necessarily a minimal one. Syzygy
signatures are closed under monomial multiples (`Syzygy.shift`,
`Syzygy.of_dvd`), so a set of them stands for the monomial module it
generates. Construction lemmas: `labelled_single`, `Labelled.mul`,
`Labelled.mem`, and `Syzygy.koszul`, which gives a syzygy of signature
`lm(y)·sig x` when `RatioLt y x`, for the principal and coprime cases of
C5/C6.

**A3. Ratio and pairs.** `RatioLt m f y x` (ratio `y` < ratio `x`) is
`shift (lm x) y.sig < shift (lm y) x.sig` in the Schreyer order, including
its index tie-break, as in `compareRatio`. It is transitive
(`RatioLt.trans`). `jsig x y` is `shift (lcm − lm x) x.sig`, keeping `x`'s
index, as the native install plan does. `Covered m f G T L` is
`∃ z ∈ G, sig z ∣ T ∧ lm((T / sig z) · z) < L`, monotone in `G`
(`Covered.mono`). Ratio comparisons of two labels' multiples that share a
leading monomial (`ratioLt_iff_common`, `ratio_eq_iff_common`) or a
signature (`ratioLt_iff_dvd`, `ratio_eq_iff_dvd`) are the comparisons D4
uses.

**A4. Cover criterion (Gao–Volny–Wang).**

```lean
theorem sigBasis_of_cover {G : Set (Label m f)} {H : Set (Term m f)}
    (exact : ∀ x ∈ G, x.poly ≠ 0 ∧ Labelled m f x.sig x.poly)
    (gens : ∀ i, ∃ x ∈ G, x.sig = ⟨i, 0⟩)
    (syz : ∀ h ∈ H, Syzygy m f h)
    (cover : ∀ x ∈ G, ∀ y ∈ G, RatioLt m f y x →
      (∃ h ∈ H, h ∣ jsig m f x y) ∨ Covered m f G (jsig m f x y) (Label.lcm m f x y)) :
    IsSigBasis m f G
```

`IsSigBasis` says every `u` with `eval f u ≠ 0` has `y ∈ G` with
`y.poly ≠ 0`, `lm y ≤ lm ⟦u⟧` and `↑(shift (lm⟦u⟧ − lm y) y.sig) ≤ sig u`.
Then `groebner_of_cover = (sigBasis_of_cover …).groebner` gives
`IsGroebnerBasis m (Label.poly '' G) (Ideal.span (Set.range f))`, in the
repository's `IsGroebnerBasis`. `G` is a `Set`: the minimal `z` of the
induction comes from well-foundedness of `m.syn`, so D5 passes the decoded
basis as a `Set.range`. `gens` names the indexed generator labels and is
unrelated to the unit exit; the generators themselves need not be nonzero.

The proof is well-founded induction on module terms `T`. `P(T)` says every
`u` with `sig u = T` and `⟦u⟧ ≠ 0` is signature top-reducible. If `T` is
divisible by some `h ∈ H`, subtract a scaled syzygy. Otherwise pick `z` with
`sig z ∣ T` minimizing `M = lm((T/sig z)·z)`, set `d = u − w` for the scaled
multiple `w`, and split on `lm ⟦u⟧` against `M`. In the case
`lm ⟦u⟧ < M`, the reducer of `d` and `z` form a regular pair whose J-pair
divides `T`, and both alternatives of `cover` contradict the choice of `z`.

### 2.2 Ordered elimination contract (stream B)

`Signature.F4.round` builds a matrix with no targets, whose reducer `k` is
row `k` of the round (`SymbolicReducer.mk … i`), and calls
`SymbolicMatrix.ordered` with one mode byte per row: selected, reducer or
duplicate. `ordered` does not go through `eliminateWith`. It translates the
rows and runs its own loop over `Native.Signature.step` (the C provider) when
`limits.nativeRows` holds and the frame is `Native.Signature.admitted`, and
over `stepCore` (its Lean body, with `bandPortable`) otherwise. Rows are
processed in order:

- a reducer or duplicate row whose leading column has no pivot is installed
  unreduced;
- any other duplicate row is skipped;
- every other row, each selected row included, is reduced in leading and
  tail terms by the pivots installed so far, and becomes a pivot unless it
  reduces to zero.

Under the multiply-add cap of a round (`workBound`) it stops when a band's
multiply-adds exceed the cap before the last row (`step.stop < rows.size`)
and returns `(none, subs)`; the round hands over (`.work`). Exceeding the
matrix work allowance instead throws exhaustion. Otherwise it
returns, for each pivot in row order, its row `k`, its leading monomial and,
when `keep k lead` holds, the decoded monic pivot.

The existing `EchelonSpec` (`Refines/MatrixSpec`) covers target elimination
only, so `ordered` needs its own contract. Over `f k := ⟦rows[k]⟧` and
`V k := span {f j | j < k}`:

```text
OrderedSpec:
  the output rows k are strictly increasing;
  each entry (k, lead, p?) has a monic nonzero g = c • (f k − v), c ≠ 0, v ∈ V k,
    with lm g ≤ lm (f k), lead = lm g, and p? = some g iff keep k lead;
  every non-duplicate row k without an entry has f k ∈ V k.
```

A skipped duplicate need not lie in `V k` (rows `[x + 1, x]`, the second a
duplicate, skip `x`). D reads only non-duplicate rows, so the `zero` clause
excludes duplicates.

- **B1.** `stepCore` and `bandPortable` satisfy the loop invariant behind
  `OrderedSpec`, on the translated sparse rows. The runtime trust assumption
  is that `Native.Signature.step` agrees with `stepPortable`/`stepCore`, as
  for every native provider.
- **B2.** `SymbolicMatrix.ordered_spec` lifts B1 through `translate` and
  `decode`, with the existing `Solve` lemmas.
- **B3 (used by D).** Rows are sorted by signature, and each non-duplicate
  row is the first of its signature, so every row before it has a strictly
  smaller signature. With A2, the pivot of a non-duplicate row has an exact
  label equal to the row's, and a non-duplicate row with no pivot gives a
  genuine syzygy of that signature. A duplicate's pivot is installed
  unreduced, with the duplicate's own label, which is strictly below every
  later non-duplicate row's.

### 2.3 Labelled-state primitives (stream C, `HexGroebnerTheory.Refines.Signature`)

All are about `HexGroebner/Signature/{Basic,Pairs,Symbolic}.lean` and their
native bodies in `HexGroebner/NativeSignature.lean`. They reuse
`Refines/Compare` (`MonomialTable.compare`/`divides` against `toSyn` and
`≤`), `Refines/Table` (`combine`, `intern`), `Coherent` and the mask lemmas
of `Refines/Buchberger` (`CoprimeTest.sound`). Each native provider is
trusted to agree with its Lean body (`installCore`, `leadTableCore`,
`reducersOnCore`, `screenCore`, `Syzygies.find`/`insert`).

- **C1. Order bridge.** `compareSig` is the Schreyer order of A1;
  `compareRatio` and `State.ratio` are the ratio comparison of A3;
  `values`/`compareWith`/`compareSigValues` agree with the arena forms.
- **C2. Ranks.** `State.rankNewest` preserves
  `RankValid : ∀ a b, rank[a] < rank[b] ↔ ratio a b = .lt` (and `=` iff
  `.eq`), together with `classes` sorted by ratio. Equal ranks mean a pair is
  never formed, so this is load-bearing.
- **C3. Reducer lookup.** `Reducers.build` lists, for each leading monomial,
  its least element under `before` (rank, size, index), sorted by `before`
  (M1). `findAll`/`find` return the first listed element whose leading
  monomial divides the query: an element of minimal rank among all elements
  whose leading monomial divides it. Load-bearing for the 1-singular test in
  `prepare`.
- **C4. Syzygy sets.** `isSyzygy … = true` and a screen byte `1` imply a
  member of `syzygies[index]` divides the query (soundness only).
  `addSyzygy` adds the new signature to the generated monomial module, and
  any removed entry is a multiple of the new one, so that module only grows.
- **C5. Pairs.** `State.install n` charges pairs and runs the install plan
  (`Native.Signature.install`/`installCore`) on the packed leads, Schreyer
  monomials, indices and ranks. Every pair `(n, i)`, `i < n`, either has
  equal ranks; or is regular with coprime leading monomials and adds its
  J-pair signature as a Koszul syzygy signature; or has a syzygy signature
  dividing its J-pair signature; or appends its J-pair signature, with the
  index of the larger-ratio element, packed, to `pending` at its Schreyer
  degree.
- **C6. Principal syzygies and push.** `State.principal n` inserts only
  signatures of the genuine syzygies `fⱼ·u − g·eⱼ` (A2), and `State.push`
  keeps the parallel arrays consistent (`basis`, `labels`, `leads`, `sigs`,
  `members`, `rank`, `classes`).

### 2.4 Round contract (stream D, after B and C)

**D0. The labelled invariant.** `SigInv context F s cp` holds for a signature
checkpoint `cp` at `.rounds`, with `B = cp.state.basis`, `f` the denoted
indexed generators and `⟦·⟧ = denotePoly context s.table`. It is the `I` of
`Driver.Contract` (§2.5).

1. Arena, support and cache are valid (`TableValid`, `SupportValid`,
   `Cache.Valid`, M7). The echelon form `cp.echelon` satisfies
   `Driver.Handover`: a canonical, monic, nonzero basis with pairwise
   distinct leading monomials and `Ideal.span ⟦echelon⟧ = Ideal.span F`. The
   indexed generators are its elements sorted by increasing leading monomial.
2. Shape:
   - the parallel arrays have size `B.size`;
   - `members[i]` lists exactly the elements of index `i`;
   - `leads[k] = lm B[k]`;
   - `schreyer[k] = multiplier[k] + lm f_{index k}` (M6);
   - the first `r` elements are `(eᵢ, fᵢ)`.
3. Every `B[k]` is canonical and nonzero, `⟦B[k]⟧ ∈ Ideal.span F`, and
   `Labelled f (index k, multiplier k) ⟦B[k]⟧`.
4. `RankValid`, as in C2.
5. Every Schreyer monomial `q` in `syzygies[i]` satisfies `lm fᵢ ∣ q`, and
   its decoded term `⟨i, q − lm fᵢ⟩` is a syzygy signature. The stored value
   `q` must not be used as the multiplier. For example, take `f₀ = X` and
   `f₁ = X² + 1`. Then `X²·e₁` is a syzygy signature, but the stored Schreyer
   monomial of `e₁` is also `X²`, and `e₁` is not a syzygy signature. The
   executable's divisibility test on stored monomials is the divisibility of
   decoded terms by `Term.dvd_iff_schreyer`. So clause 7(a) and D5 use the
   `H` hypothesis of `groebner_of_cover` with `H` the decoded terms.
6. Well-formedness of the bookkeeping that the cases below read:
   - every pending copy, packed (`Pending.index`/`exps`) or interned
     (`Pending.sigs`), has a valid index and a Schreyer monomial divisible by
     `lm f_index`, and is filed under the degree of that monomial;
   - `state.leading[i] = lm fᵢ`;
   - the packed `leads`, `sigs`, `labels` and `syzygies` buffers decode to the
     arrays above;
   - `classes` is a permutation of `[0, B.size)` sorted by ratio.
7. **Pair coverage.** For every regular pair `x, y < B.size` with signature
   `T = jsig x y`, one of the following holds:
   - **(a)** a syzygy signature divides `T`;
   - **(b)** `T` occurs in `pending`;
   - **(c)** `Covered B T (lcm x y)`.

Coverage (c) and the syzygy alternative (a) are monotone in `B` and in
`syzygies`; only (b) needs work at selection.

**D1. `select`.** It removes from `pending` every copy of each selected
signature, as a sorted prefix of the least degree class. A class without
packed copies, or whose packed copies `screenAdmits` admits, is tested whole,
through the packed screen and the interned syzygy test; the prefix then holds
at most `max 1 batchSize` distinct kept signatures. Any other class gives the
sorted prefix of at most `max 1 batchSize` distinct signatures, tested after
the cut. The rest stays pending interned. The selected signatures are
distinct, none is divisible by a syzygy signature, and every removed `T` is
either selected or in case (a). Its sorting uses `List.pairwise_mergeSort`.

**D2. `prepare`.**

- For a selected `s`, `k = rewriter s` is an element of maximal rank among
  those of index `s.index` with `sc(k) ∣ s.schreyer`, and `q·B[k]` has label
  exactly `s`.
- 1-singular rule: `s` is consumed without a row iff the first reducer `d`
  dividing `lm(q·B[k])` has `rank d ≥ rank k`, that is (C3), no element of
  strictly smaller rank than `k` has a leading monomial dividing
  `lm(q·B[k])`.
- Every other selected `s` gives a selected row `q·B[k]`, and every reducer
  row is `q·B[d]` with label `q·sig d`.
- Rows are sorted by signature. A row is marked `duplicate` iff an earlier
  row has its signature, and the first row of a signature is a selected row
  whenever one is. The last point uses mergeSort stability
  (`List.sublist_mergeSort`) and the fact that selected rows are pushed
  first.
- Reused: `Multiply` (exact multiples, cache validity) and `Columns`
  (`queueSupport`, `sortSupport`). No closure property is needed.

**D3. `classify`.** By B3, for each non-duplicate row `k` of signature `s`:

- no pivot: `s` becomes a syzygy signature (a);
- a pivot with `keep`: a new element with exact label `s`;
- a pivot without `keep`: a reducer row installed at its own free leading
  column, which adds nothing.

A selected row always has `keep`, so every selected row that does not reduce
to zero becomes an element.

**D4. `round_spec`.** A successful `Signature.F4.round` from `SigInv` ends in
one of four ways, which is `Driver.Exit`:

- `SigInv` again at `.rounds`;
- `.interreduce`, with an empty pending set, and `Round.Ready` (D5);
- `.complete` with `Round.Unit`;
- `.handover`, with `echelon` unchanged and `Driver.Handover` in the new
  workspace.

Clause 7 is the cover argument of SPEC step 3, case by case, for a regular
pair `(x, y)` whose signature `T` was selected. Let `g` be its rewriter,
with `L = lcm(lm x, lm y)`. Because `x` is a candidate, `rank g ≥ rank x`, so
`lm(a·g) ≤ L`, with equality iff the ranks are equal. Then:

- **Syzygy discard or zero reduction:** (a).
- **New element `h` of signature `T`:** if `lm h < L`, (c) holds with `h`.
  If `lm h = L`, then `(h, y)` is a regular pair with signature `T`, and its
  installation gives (a) or (b).
- **Consumed by the 1-singular rule:** `lm(a·g) < L`. Equality would give
  `rank g = rank x > rank y` with `lm y ∣ L`, and C3 would then make the
  first reducer of `L` have rank below `rank g`. So (c) holds with `g`.
- **Pairs of the new elements** (C5): (a) or (b).

Pairs of old elements keep their case, by monotonicity, unless their `T` was
selected, which the cases above cover.

**D5. `Ready` from a completed labelled phase.** With `pending` empty,
clause 7 leaves (a) or (c). A4, applied to `G = B` and to `H`, the syzygy
signatures, gives
`IsGroebnerBasis (order context) ⟦B⟧ (Ideal.span F)`. With clause 3 this is
`Round.Ready context F s B cp.cache`, the hypothesis of
`Final.step_interreduce`.

### 2.5 Input, driver and handover (stream E)

The interface between the labelled phase and the driver is
`Driver.Contract context generators I`
([`Refines/Driver/Labelled.lean`](Refines/Driver/Labelled.lean)), for a
labelled invariant `I : Workspace → Signature.Checkpoint → Prop`:

- `valid`: `I` gives `TableValid` and `SupportValid`;
- `input`: a successful `Signature.F4.step` at `.input`, from a valid arena
  and scratch, that ends at `.rounds` establishes `I`;
- `round`: a successful `Signature.F4.step` at `.rounds` from `I` reaches
  `Driver.Exit`: `I` at `.rounds`, `Round.Ready` at `.interreduce`,
  `Round.Unit` at `.complete`, `Driver.Handover` at `.handover`, and never
  `.input`.

`input` and `round` are required only when `Signature.supports context`,
since `resumeBasis` runs a labelled step on no other context. Streams D and C
prove `Contract` for `SigInv`. Stream E proves that `Contract` gives part 1.

- **E1. `Round.restart_spec`.** `F4.restart` (that is, `F4.start`) on a
  nonempty `Driver.Handover` echelon form establishes `Round.Inv` at
  `.pairs` or `Round.Unit` at `.complete`, with an empty cache.
  `Round.input_spec` is `reduceInput_spec` followed by it.
- **E2. Signature input exits (`Driver.input_exit`).** A successful
  labelled input step ends at `.complete` with `Round.Unit`, at `.handover`
  (`direct`) with `Driver.Handover`, or at `.rounds`. Its normalization,
  preprocessing and elimination prefix gives the echelon form's
  `Driver.Handover` (`echelon_holds`, reached with `import all`), as
  `reduceInput_spec` does for plain F4. At `.rounds` the checkpoint's
  `echelon` is that form, which D0.1 records; `Contract.input` is the rest of D0, built from `push`,
  `principal` and `install` on the indexed generators (C5, C6).
- **Exit contracts.** Every exit carries the arena and support validity of
  its workspace, and `.interreduce` carries `Cache.Valid` through
  `Round.Ready` (M7). The `.work` handover after a capped `ordered` returns
  normally, so the echelon form keeps its denotation by `Extends` along the
  round's successful prefix.
- **E3. Driver (`Driver.resume_route`).** `resumeBasis` has three
  branches:
  - the labelled step while the plain phase is `.input` and the labelled
    phase is `.input` or `.rounds` (routes other than `.f4`);
  - `F4.restart` from a nonempty echelon form while the plain phase is
    `.input` and the labelled phase is `.handover`;
  - `F4.step`.

  The loop invariant is indexed by both phases. While the plain phase is
  `.input`, the arena and scratch are valid, and the labelled phase adds `I`
  at `.rounds` and `Driver.Handover` at `.handover`. Once the plain phase has
  moved, it is the plain `Driver.Inv`, entered from the labelled phase at
  `.interreduce` (`Round.Ready`) and `.complete` (`Round.Unit`). It also
  records that a labelled step runs only on a supported context. The `.f4`
  trace of `Driver.Trace` stays as the proof of `Driver.candidate_spec`.
  `computeWith` dispatches through `initialState`:
  - `.signature` on an unsupported context is `.invalid`;
  - `.auto` on an unsupported context starts at `.handover` with an empty
    echelon form, that is, plain F4 from `generators`;
  - otherwise the labelled phase starts at `.input`.
- **E4. Statement.** `Driver.candidate_spec_of` from `Contract`, then part 1
  (`output_of_contract`: valid raw generators and `Contract context
  generators I` give `Output context generators randomState`), then
  `computeWith_refines` as in §1.1 once D supplies `Contract`.

E1–E4 do not wait for B–D: they are proved against an arbitrary `I`
satisfying `Contract`, which fixes the interface D must meet. Part 1 then
needs only `Contract` for stream D's `SigInv`.

### 2.6 Part 2 for `.auto` (stream G, after M4)

- **G1.** `Stable` lemmas for `Signature.F4.input` and `Signature.F4.round`,
  with the `Stable.forIn`/`bind`/`guard` combinators.
  - Value independence needs `limits.batchSize` at least the largest degree
    class of the trajectory, and `limits.monomials` beyond the signature
    preprocessing closure. The closure of queued supports is the plain
    `Fuel.hull` argument with the drop rule, which only removes rows.
    Preprocessing also interns the quotient and the Schreyer product of
    every candidate reducer before the drop test, so the monomial bound
    must count those identifiers too.
- **G2.** Labelled progress is the round cap (M5): `ordinal` rises by one on
  every committed round and the phase leaves `.rounds` at `roundCap`. The
  `Settle` assembly gains a restart entry from `.handover` (E1's `start`,
  made `Stable`) and the labelled phases in `Progress.step_rank`. `L₀.rounds`
  must cover the labelled rounds and the plain rounds after a handover,
  which share `statistics.rounds`, and the `limits.rounds + 8` iterations of
  `resumeBasis`.

## 3. Mismatches between the code and the argument

- **M1. `Reducers.build` sorts its reducer list with `Array.qsort`.** The
  order is load-bearing: `find` must return a minimal-rank divisor, or the
  1-singular rule can consume a signature without justification. Batteries'
  `Array.pairwise_qsort` gives sortedness under the strict order `before`, so
  no code change is needed.
- **M2. The elimination contract has no row attribution.** `EchelonSpec`
  attributes pivots to targets, and `ordered` has its own kernel. The
  signature argument needs each pivot attributed to the supplied row it was
  built from. Stream B adds `OrderedSpec` (§2.2). No code change is needed:
  the loop is sequential, and a pivot's row is its own.
- **M3. SPEC step 4 on repeated signatures.** It says only the first row of
  a signature enters the matrix. The code lets a later row of an equal
  signature (a `duplicate`) in as an unreduced pivot at a free leading
  column, and skips it otherwise; it yields neither an element nor a
  syzygy. The argument holds: every pivot that reduces a non-duplicate row
  has a strictly smaller signature, as SPEC step 5 requires. The SPEC
  wording of step 4 should describe this.
- **M4. The handover gates read counters.** `Gate.subs` (the multiply-adds
  that `ordered` reports), `workBound`, the `ordered` cap and
  `statistics.signature.zeroReductions` differences feed handover
  decisions, but `Settle.Values` projects `Statistics` out. Part 1 is
  unaffected. For part 2:
  - `subs` counts, for each pivot installed before a band, its entries
    times the rows of the band applying it, so it depends on the band
    boundaries. A value-level stability proof of `ordered` covers `.work`
    and `.pairs` without charge stability only if it also shows that `subs`
    and the cap decision do not depend on the band budget, which reads the
    work allowance;
  - `Gate.zero` itself is harmless. The difference around `classify` is the
    number of non-duplicate rows without pivots, whatever the incoming
    counter;
  - alternatively, with the round cap (M5), the gates can be treated as an
    adversary: every gate outcome is a handover or a committed round, and
    both lead to settling states.
  - The plain `Fuel.hull` already includes every old reducer support, so it
    bounds signature preprocessing directly.
- **M5. Labelled progress.** A round can add elements whose leading
  monomials already lie in the leading monomial ideal (`PLAN-refines.md`),
  and selection degree is not monotone on inhomogeneous input, so no
  measure of the labelled phase follows from its rounds. The fixed cap
  `Signature.F4.roundCap = 10⁶` on committed labelled rounds bounds it
  instead: `.auto` hands over at the cap (`Handover.rounds`) and `.signature`
  fails with `ComputeError.route`. The cap is independent of the input and
  of every allowance, and fires on no corpus run. Termination of this
  rewrite rule without a cap is outside this plan.
- **M6. Exact labels are ghost data.** The code stores only `(index,
  multiplier, schreyer)`. The proof carries `∃ u` (D0.3). No runtime data is
  needed, but `schreyer[k] = multiplier[k]·lm f_{index k}` must hold. It
  does: `Labels.push` receives the `combine .quotient` result.
- **M7. The handover to interreduction carries `signature.cache`.** D0.1
  must therefore keep `Cache.Valid` across signature rounds, which reuses
  the `Multiply` lemmas.
- **M8. Probabilistic zero tests (SPEC) are not implemented.** If they are
  added, a probabilistic zero would not be a genuine syzygy (A2), and D3
  would need the seeded-retry contract. The design assumes the
  deterministic `ordered`.

## 4. Size and streams

The work runs in four streams for part 1 (A, B, C, E, then D) and one
deferred stream for part 2 (G).

| Stream | Content | Depends on | Estimate (lines) |
|---|---|---|---|
| A | Schreyer order, signatures, cover criterion (A1–A4) | none | done |
| B | `OrderedSpec` and `ordered_spec` (B1–B3) | none | 800–1500 |
| C | C1–C6 | none | 1500–2500 |
| D | `SigInv`, `select`, `prepare`, `classify`, `round_spec`, `Ready`, `Contract` | A, B, C, E | 2000–3000 |
| E | `start_spec`, signature input exits, driver, statement | none | 800–1200 |
| G | part 2 for `.auto` | M4, D, E | 2000–4000 |

**Hardest lemma.** For part 1, A4 (`groebner_of_cover`) is the only new
mathematics. D4 (`round_spec`, clause 7) is the largest assembly, and B1
carries the most risk, because it proves a new elimination kernel. For
part 2, the hardest piece is the gate stability of M4.
