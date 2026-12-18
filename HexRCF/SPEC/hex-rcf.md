# hex-rcf (decision procedure for univariate real-closed-field sentences, depends on hex-real-roots + hex-real-roots-theory + hex-poly-z + hex-poly-z-theory + Mathlib)

`rcf` is a proof-producing tactic for the one-variable fragment of the first-order
theory of real closed fields: a Boolean combination of polynomial comparisons
in one real variable, under one quantifier over `ℝ` or over a half-open dyadic
interval. Decidability of the whole theory is Tarski's theorem. In one variable
the cell decomposition of `ℝ` by the real roots of a single squarefree
polynomial takes the place of cylindrical algebraic decomposition. `nlinarith`
is not complete on this fragment, and `decide` does not apply to quantifiers
over `ℝ`.

The tactic runs a compiled search, emits a certificate as a literal, and has
the kernel evaluate a small Boolean checker on it. Only a `true` verdict
produces a proof. A `false` verdict is a diagnostic, and builder failure is a
third outcome distinct from `false`. `hex-rcf` is `mathlib: true` because the
tactic targets `ℝ`, and its soundness theorems live in the same library. The
separate library `hex-real-coefficients` extends the same tactic to real
algebraic coefficients and to registered closed constants (see
[Real coefficients](#real-coefficients)): `import HexRealCoefficients.Basic`
keeps this `rcf`, while `import HexRealCoefficients` also brings in `π` and the
`HexRealTactic` front-end.

## What `rcf` decides

With `pᵢ ∈ ℚ[x]` and `⊳ᵢ ∈ {<, ≤, =, ≥, >, ≠}`, the sentence forms are

```lean
∀ x : ℝ, φ x
∃ x : ℝ, φ x
∀ x ∈ Set.Ioc (a : ℝ) b, φ x     -- a, b dyadic numerals
∃ x ∈ Set.Ioc (a : ℝ) b, φ x
```

where `φ` is built from atoms `pᵢ(x) ⊳ᵢ 0` with `∧`, `∨`, `¬`, `→`, `↔`, `True`
and `False`. Each connective, `↔` included, is reflected as one `Formula` node,
so a nested biconditional is linear in its source size. The reifier rewrites `s ⊳ t` to `(s - t) ⊳ 0` and clears rational
denominators by multiplying by positive constants. An empty or reversed
interval (`b ≤ a`) makes the universal true and the existential false.

```lean
example : ∀ x : ℝ, 0 < x → x ^ 2 + 1 ≥ 2 * x := by rcf
example : ∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 4 - x ^ 2 ≤ 0 := by rcf
example : ∃ x : ℝ, x ^ 3 - x - 1 = 0 ∧ 1 < x ∧ x < 2 := by rcf
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 3 - x - 1 = 0 := by rcf
```

### Refusal and failure

Outside the fragment the tactic fails with a `MetaM` error stating the reason,
so a following tactic can try the goal. It never produces a wrong proof and
its search is bounded. It refuses a second variable or a free symbolic
coefficient (`∀ a x : ℝ, a * x ^ 2 + 1 > 0`), nested quantifiers (which
`Sentence` cannot represent), non-polynomial atoms (`Real.sin x`, `|x|`,
division by a term containing `x`, where the message suggests clearing
denominators), and `Set.Icc` or `Set.Ioo` domains, where the message gives the
`Set.Ioc` form, for example `(a ≤ b → φ a) ∧ ∀ x ∈ Set.Ioc a b, φ x` for
`∀ x ∈ Set.Icc a b, φ x`. A closed divisor anywhere in the goal, binder types included,
whose rational value `norm_num` computes as zero (`x / 0`, `(1 / 0 : ℚ)` in a
cast, `(1 - 1 : ℝ)⁻¹`, also when multiplied by zero) is refused with `rcf: original closed divisor is zero`, followed by a hint to
rewrite it with `div_zero` or `inv_zero`, although Lean's
division is total. The refusal is this method's only: the later methods of the
`rcf` front end of `HexRealTactic`, which overrides this tactic, run under Lean's
total division, and the front end reports the refusal only when every method
fails. Non-rational closed coefficients (`Real.sqrt 2`,
`Real.pi`) go to the handlers of [Real coefficients](#real-coefficients) when
`HexRealCoefficients.Basic` is imported (`Real.pi` also needs its registration,
`HexRealCoefficients.Pi`, which the `HexRealCoefficients` umbrella imports), and
are refused otherwise.

A false sentence also fails. For a universal the message names a cell where
the body is false (a dyadic sample, or the isolating interval of a root). A
value whose numerator or denominator has more than 4096 bits is shown
approximately, by `≈`, its sign, five significant digits, approximate in the
last digit (so the decimal exponent can also exceed `⌊log₁₀ |q|⌋` by one), its
decimal exponent and its bit lengths, here and in the rejection of a non-dyadic
endpoint, since decimal conversion is quadratic and does not poll; the verdict is
unchanged.
For an existential it reports that every relevant cell was checked.

## The reflected language

```lean
inductive Cmp | lt | le | eq | ge | gt | ne
structure Atom where
  p : ZPoly
  cmp : Cmp
inductive Formula
  | atom (a : Atom) | tt | ff
  | not (φ : Formula) | and (φ ψ : Formula) | or (φ ψ : Formula) | imp (φ ψ : Formula)
  | iff (φ ψ : Formula)
inductive Sentence
  | forallReal (φ : Formula) | existsReal (φ : Formula)
  | forallIoc (a b : Dyadic) (φ : Formula) | existsIoc (a b : Dyadic) (φ : Formula)
```

These live in namespace `Hex.RCF`, in the Mathlib-free `HexRCF/Syntax.lean`.
`Formula.toProp` and `Sentence.toProp` (`HexRCF/Language.lean`) give the real
semantics. The reifier returns a `Sentence` with a kernel proof of
`s.toProp ↔ goal`. This equivalence is proved, not definitional: moving terms
across a comparison, clearing denominators and relating `ZPoly` evaluation to
the source expression all need proofs. Each atom side and each bounded endpoint
built from the variable, numerals, scientific literals, casts to `ℝ` of natural,
integer and rational literals (`n`, `-n`, quotients `a / b` of these, and
`-(a / b)`), `+`, `-`, `*`, negation,
natural powers and inversion or division by closed expressions that evaluate to nonzero constants
is reflected as a `RealExpr`
(`HexRCF/RealExpr.lean`). The kernel evaluates `RealExpr.check` on raw
coefficient lists, and `RealExpr.check_sound` gives the scaled evaluation
identity, with `RealExpr.denote` unfolding definitionally to the source
expression. Only comparisons through the canonical real order are reflected.
Other syntax (other casts, unfolded definitions, closed coefficients outside this
grammar) falls back to `norm_num` scalar evaluation
and the `rcf_ring` identity tactic.

The reifier caches its walks by expression pointer, so a term that shares
subterms, as repeated squaring does, costs its DAG size rather than its tree
size. Products and powers of parsed polynomials poll `checkSystem` once per
row (`mulEIO`), so no degree is refused: a large polynomial stops at
`maxHeartbeats` or on cancellation. Three *uninterruptible-evaluation guards*
remain, because a single big-integer multiply, power or gcd is a step that
neither heartbeats nor cancellation can stop. A reflected value whose unreduced
kernel numerators or denominators would exceed 16384 bits (`reflected
coefficient bits`), a parser product whose operands' cleared coefficients total
more than 4096 bits (`polynomial coefficient bits`), and a closed rational
coefficient any of whose intermediate numerators or denominators could, from its
syntax, have more than 262144 bits (`coefficient bits`, the default limit and
report of the real-coefficient handler's coefficient-bit guard), are declined by
name before they are computed. When the first bound declines a closed subterm,
one with no free variable, while it is reflected, `norm_num` is tried on the
innermost such subterm: if it computes the value, the comparison or endpoint is
left to the parser or to the endpoint's `norm_num` evaluation, which compute it
under the last bound, and otherwise the decline stands. The bound on the
difference of a comparison's two reflected sides is not retried. The last bound runs over the whole goal before
any coefficient is parsed or offered to a handler, and again before `norm_num`
evaluates a coefficient, so a decline ends `rcf` and no handler evaluates the
coefficient instead. For each reached subterm it bounds the base-2 exponents of
the numerator and of the denominator, and declines when the bound on the bit
length of either, one more than its exponent, exceeds the limit: `2 ^ 262143`
(written with exponents below `exponentiation.threshold`) is computed, and
`2 ^ 262144` is declined, reported as requesting 262145 bits; a report saturates
at that value. Sums, products, quotients, inverses, negations, absolute values,
`max`, `min`, casts, numerals and scientific literals follow the rational
operations, and integer remainders, `Int.natAbs`, `Int.toNat`, `Nat.gcd` and
`Nat.lcm` their integer bounds. A natural power multiplies both exponents by its
exponent. Any other power (an integer exponent, which may be negative and so
exchange numerator and denominator, or a real exponent `p / q`, whose `q`-th root
`norm_num` finds by Newton's method from the base, raising it to `q - 1`)
multiplies the larger of the two by a bound on `|p|`, plus one on `q` for a real
exponent. `Nat.succ` and `Nat.factorial` are bounded too. `mdata` is transparent,
a `let` is bounded through its body, binder bodies are bounded but not binder
types, and the head, arguments and siblings of an operation the bound does not
model are still bounded; an applied lambda is not reduced, which could take
exponentially many steps, but its body and arguments are bounded. So a closed
literal power reached in the goal's syntax is found. The bound is conservative. Each literal is rounded up to a
power of two, so `((3 ^ 64) ^ 64) ^ 33`, with 214237 bits, is declined. A value
that cancels, such as `2 ^ (2 ^ 20 - 2 ^ 20)`, or one an unmodelled operation
discards, can be declined though `norm_num` would compute it cheaply, and so is
any closed coefficient above 262144 bits, or real power whose root step would
be, which `norm_num` would compute. A power of the value of an operation the
bound does not model, or of a lambda's bound variable, is not bounded, nor is
work that
`norm_num` reaches only by unfolding a definition, or inside an extension the
bound does not model (issue #11662). Removing them is issue #11435. The reifier also refuses a
closed coefficient or a `rcf_ring` comparison whose tree has more than 100000
nodes (`norm_num` and `rcf_ring` walk their input as a tree), and a formula
whose expanded tree has more than 20000 atoms and connectives. Each refusal is
an `rcf:` error, and the `rcf` front end goes on to its next method. The
guards apply to intermediate values, so a cancelling identity such as
`(2 * x) ^ 20000 = (2 * x) ^ 20000` is refused.

## Algorithm

1. **Reify** the goal to a `Sentence`, or refuse it. For `Ioc a b` with
   `b ≤ a`, return `true` for `∀` and `false` for `∃`. Later bounded-domain
   arguments assume `a < b`.
2. **Constant atoms** (degree at most zero, including the zero polynomial)
   contribute no roots. A formula with only constant atoms is folded once
   without a carrier.
3. **Carrier.** Let `Q` be the product of the distinct nonconstant atom
   polynomials and `P := ZPoly.squareFreeCore Q`. The real roots of `P` are
   exactly the union of the atom root sets. Isolate them with
   `ZPoly.isolateRealRoots? P`, which succeeds on squarefree input
   (`isolateRealRoots?_isSome` in hex-real-roots-theory).
4. **Separate.** Refine touching consecutive isolating intervals `(lᵢ, uᵢ]`
   until `uᵢ < lᵢ₊₁`, bisecting both intervals of a pair at each step and
   counting with the generalized Sturm chain of `P` (below). Strict pairs cost
   nothing. The loop is bounded by
   `(ceilLog2Dyadic initialWidth + sepPrec P).toNat + 1` steps: at that width
   the root separation bound forces a strict gap. The checker only verifies the
   emitted gaps. It never evaluates `sepPrec`.
5. **Classify the endpoints** `a`, `b` against each root `r` with isolating
   interval `(l, u]`. If `e ≤ l` then `r > e`, and if `u < e` then `r < e`.
   Otherwise the Sturm count on `(l, e]` is `0` (so `r > e`) or `1` (so
   `r ≤ e`), and the exact value `P(e)` separates `r = e` from `r < e`.
6. **Cells.** With `k` roots `r₀ < … < rₖ₋₁` the cells are
   `Cell k := open (cut : Fin (k+1)) | root (i : Fin k)`. Open cut `0` is the
   left ray, cut `k` the right ray, and cut `j` the gap `(rⱼ₋₁, rⱼ)`. The sample
   of an open cell is a dyadic point: the midpoint of `uⱼ₋₁` and `lⱼ`,
   `l₀ - 1`, `uₖ₋₁ + 1`, or `0` when there are no roots. Every atom has
   constant sign on an open cell, because each atom root is a root of `P`.
7. **Common roots.** For each distinct nonconstant atom `pⱼ`, compute
   `gⱼ = gcd(pⱼ, P)` once. A root `rᵢ` of `P` is a root of `pⱼ` exactly when
   `gⱼ` has one root in `(lᵢ, uᵢ]`. This is one Sturm count of `gⱼ` per
   root cell, with one chain for `gⱼ` shared by all root cells.
8. **Sign matrix.** On an open cell the sign of `pⱼ` is the sign of its exact
   value at the dyadic sample, which is nonzero. On a root cell it is zero if
   the `gⱼ` count is one, and otherwise the sign on the open cell immediately
   to the left. Repeated atoms share one cached sign per cell.
9. **Folds.** Evaluate `φ` from the signs in each cell, then require every
   relevant cell (`∀`) or some relevant cell (`∃`) to be true. Over `(a, b]`
   the endpoint classifications decide exactly which cells meet the interval:
   root `i` iff `a < rᵢ ≤ b`, the gap `(rᵢ₋₁, rᵢ)` iff `rᵢ₋₁ < b` and
   `a < rᵢ`, and similarly for the rays. Both folds are strict in the option
   value: a missing sign or malformed relevant cell gives `none` even when
   short-circuiting would already decide the result.

## Kernel replay

As in `factor_poly`, compiled code searches and the kernel only checks. The
tactic quotes the `Certificate` as a literal and builds
`(reify equivalence).mp (check_sound s cert h)`, where the kernel checks `h`
by reducing `Certificate.check s cert = true`. The checker uses coefficient
equality, polynomial multiplication and subtraction, integer scaling, formal
differentiation, degree and leading-coefficient reads, dyadic comparison,
Horner evaluation, sign-variation counts and Boolean folds. It performs no
pseudo-division, primitive-part normalization, gcd, square-free part
computation, root search or refinement.

### Generalized Sturm replay

Checking hex-real-roots' `SturmChainCert` recomputes its pseudo-remainder
chain. RCF instead uses a multiplication-only replay (`HexRCF/SturmCheck.lean`):

```lean
structure SturmStep where
  leftScale  : Int
  quotient   : ZPoly
  rightScale : Int

structure SturmReplay where
  chain      : Array ZPoly
  derivScale : Int
  steps      : Array SturmStep
```

For a chain `[f, s₁, …, sₙ]` the checker verifies that the head is `f`, all
entries are nonzero, degrees strictly decrease and `sₙ` is a nonzero constant;
that `derivScale > 0` and `derivative f = scale derivScale s₁`; and that for
each step, with positive scales,
`scale leftScale sᵢ = quotient * sᵢ₊₁ - scale rightScale sᵢ₊₂`. These
identities make the chain a Sturm sequence of `f` (`Sturm.IsSturmChain`), and
in particular prove `f` squarefree. Interval and total root counts are
sign-variation differences of the literal chain, proved through
`Sturm.IsSturmChain.sturm_Ioc` and `Sturm.IsSturmChain.sturm`.
`HexRCF/SturmBuilder.lean` records the witnesses during the signed
pseudo-remainder loop and keeps a candidate only if `SturmReplay.check`
accepts it.

### Certificate contents

```lean
inductive Certificate
  | emptyIoc                    -- equal or reversed bounded endpoints
  | constants                   -- no nonconstant atom
  | noRoots (data : DecompCert) -- checked carrier, no real roots
  | cells (data : CellsCert)    -- checked carrier, at least one real root
```

`Certificate.replay?` returns `none` for malformed or mismatched evidence and
`some false` for a valid false verdict. `Certificate.check` accepts exactly
`some true`. The carrier branches contain:

- **Carrier.** `P`, its Sturm replay, and `R`, `S` and nonzero integers `k`,
  `d` with `Q = scale k (P * R)` and `scale d (derivative Q) = R * S`. The
  checker recomputes `Q` from the sentence. With `P` squarefree these
  identities show that `P` and `Q` have the same real roots.
- **Isolations.** Dyadic intervals, each with count one, with total count
  equal to their number and strict gaps, all read from the carrier replay.
- **Endpoint comparisons** (`IocCmps`) of each bound with each root, present
  exactly for bounded sentences.
- **Common-root packages**, one per distinct nonconstant atom `pⱼ` in order of
  first occurrence: `gcd`, `atomFactor`, `carrierFactor`, Bézout coefficients
  and a nonzero `scale` with `pⱼ = gcd * atomFactor`,
  `P = gcd * carrierFactor` and
  `atomCoeff * pⱼ + carrierCoeff * P = scale scale gcd`, and a Sturm replay
  of `gcd` unless it is a nonzero constant.

Samples, signs and per-cell truth values are recomputed, not stored.

## Headline correctness theorem

```lean
theorem Hex.RCF.check_sound (s : Sentence) (cert : Certificate) :
    cert.check s = true → s.toProp
```

(`HexRCF/Soundness.lean`). With the kernel-checked reduction and the reifier's
equivalence, no output of the compiled builder or reifier is trusted. The
proof follows the algorithm:

- Sturm replay gives the root counts, and the carrier identities give the
  root union.
- Strict gaps and endpoint comparisons make the cells a partition of `ℝ`, with
  exact intersection with `(a, b]`.
- The common-root identities give the zero signs at roots, and sign constancy
  the open-cell signs.
- The strict folds lift cell truth to the quantifier.

`Hex.RCF.decide : Sentence → Option Bool` returns `some true` only after the
produced certificate passes `Certificate.check`, so
`exists_cert_of_decide : decide s = some true → ∃ cert, cert.check s = true`
and `decide_sound : decide s = some true → s.toProp` follow. No completeness
theorem is stated for `some false`.

## Tactic surface

The tactic is `rcf`, with no arguments. The name refers to the theory (real
closed fields), not to the isolation method.

Coefficient solvers register through `@[rcf_handler]` on a monomorphic meta
declaration of type `Hex.RCF.Handler` (`Expr → MetaM HandlerResult`), which
returns `declined`, `failed message` or `proved proof`. The base imports no
handler. It tries handlers in `Name.lt` order, and only when rational
reification reports unsupported closed coefficient syntax: a false rational
verdict or replay failure never dispatches. A decline passes to the next
handler, and failure or an exception stops dispatch. Declined and failed
attempts are rolled back. A returned proof is checked by the ordinary kernel
against the original goal, without assigning its metavariables, and may depend
only on `propext`, `Classical.choice` and `Quot.sound`.

## Real coefficients

Closed real coefficients (real algebraic numbers and registered constants such
as `π`) are provided by the separate library `hex-real-coefficients`, specified
in [hex-real-coefficients](https://github.com/kim-em/hex-dev/blob/main/HexRealCoefficients/SPEC/hex-real-coefficients.md).

## File organisation

Each step `X` of the algorithm has a Mathlib-free `HexRCF/XCheck.lean` with
executable data and Boolean checks, a Mathlib-facing `HexRCF/X.lean` with its
real semantics, and `HexRCF/XTests.lean`: `Sturm` (`SturmCheck`,
`SturmBuilder`, `SturmReplay`), `Carrier`, `Isolation(s)`, `Separation`,
`Cells` (with `Regions`), `CommonRoot` and `SignMatrix`. `Certificate`,
`Builder` and `DecisionCheck` assemble and decide, `Soundness` and `Decision`
prove the theorems above, and `Reify` and `Tactic` are the front end.
`HexRCF.DecisionCheck` has neither Mathlib nor HexRealRootsTheory in its
import closure. In hex-dev the HexRCF modules of that closure form the
precompiled Lake target `HexRCFNative`, so the tactic runs the certificate
builder `build?` natively rather than in Lean's IR interpreter; `HexRCF`
itself imports Mathlib and is not precompiled. The generated mirror Lake file
does not yet declare `HexRCFNative`. `HexRCF/Tick.lean`, also in
`HexRCFNative`, is the interruptible builder: `build?M tick` is `build?` in a
caller's monad (`build?M_id`), calling `tick` once per atom product row,
pseudo-division step of each Sturm replay, step of every rational gcd, extended
gcd and long division, Horner step and visited interval of root isolation
(`HexRealRoots/Tick.lean`), separation refinement step, and between the
phases. The tactic calls the compiled entry point `build?EIO` with
`Core.checkSystem` as `tick`, so a certificate build stops at `maxHeartbeats`
or on cancellation, and the frontend's products and powers go through
`mulEIO`, polled once per row. Between two ticks there remain the package
checkers, endpoint classifications and the final `Certificate.replay?`, each
a pass of products and Sturm-chain evaluations (under a second together for
`x^2048 + 3x^2 - 5x + 7`, against the builder's minutes), and linear passes
such as denominator clearing. `HexRCF/LintTests.lean` runs the Batteries environment linters
over the library. Test modules are built by a separate non-public target and
are not re-exported. `HexRealCoefficients/RealFormula.lean` relates `Sentence` to
the shared `RealFormula` syntax (`toSentence_correct`, `check_sound`).

## Conformance

Per [SPEC/testing.md](../../SPEC/testing.md):

- **core** (`conformance/HexRCF/Conformance.lean`): the examples above, no-root
  and endpoint-root cases, equal and reversed intervals, tampered Sturm,
  carrier, isolation and common-root evidence, and the refusal diagnostics.
- **ci**: `scripts/oracle/rcf_flint.py` (python-flint, `if_available`, the
  `HexRCF` tuple in `scripts/ci/run_oracles.sh`) checks the verdicts in
  `conformance-fixtures/HexRCF/rcf.jsonl`. It reads only the sentence,
  squarefrees the atom product itself, isolates real roots with exact rational
  roots and Arb balls, and evaluates samples exactly. An enclosure still
  unresolved at the end of its precision ladder is a hard failure. Fixtures
  require `decide s = some expected`, so builder failure cannot pass.
- **local**: `lake exe hexrcf_emit_fixtures local` emits Mignotte-cluster and
  degree-50 sentences for `rcf_flint.py --profile local`.

The real-coefficient modules in `conformance/HexRCF/` cover selected conjugates
and their rejection, root aliases (`RationalRoots`, `AlgebraicRoots`), common
fields (`CommonFieldPresentation`, `CertificationProofs`, `FiniteDefault`),
registered constants (`NamedConstants`, `MixedConstants`, `CoarseConstants`,
`RegisteredConstants`), divisor guards, half-open endpoints and tampered
certificates. Each proof module prints its axioms and requires exactly
`propext`, `Classical.choice` and `Quot.sound`.

## Performance

`hexrcf_bench` (`bench/HexRCF/Bench.lean`) measures the Mathlib-free compiled
path in parametric families: carrier degree (`runDecisionCarrierDegree`), atom
deduplication (`runDedup*`), common-root packages (`runCommon*`), separation
depth (`runSeparationDepth`) and certificate replay (`runReplay*`). The
python-flint comparison (`runLeanDecisionN`, `runFlintDecisionN`) covers
carrier degree only. python-flint produces no proofs, so the tactic has no
comparator. Measured results:

- `Hex.RCF.decide` on one-atom sentences with 16, 20, 24, 28 and 32 real
  roots: 32, 85, 184, 333 and 541 ms, with python-flint 58 to 257 times
  faster. All ten compiled families were consistent with their declared
  complexity. See `reports/hex-rcf-performance.md` and
  `reports/bench-results/`.
- Added elaboration and kernel time of one `by rcf` theorem: 0.26 s for a
  quadratic, 4.4 s for degree ten with three atoms, 4.3 s for one degree-50
  atom (manual, section Performance).

`bench/HexRCF/ProofProbe/` holds build-only proof examples that CI builds
through `HexRCFProofProbe` as correctness checks, with no timing contract.
How replay evidence is encoded (indexed or linear sign lookup, generator
window refinement, initial precision, reuse of supplied irreducibility proofs)
is decided by paired measurements on fixed inputs, not by cost predictions,
and option defaults follow them. The comparisons are in
`reports/hexrcf-finite-default.md`, `reports/hexrcf-window-proofs.md`,
`reports/hexrcf-precision-proofs.md` and `reports/hexrcf-irreducibility-cost.md`.

Frozen certificates sign open cells by exact evaluation at a dyadic sample.
Replaying one-sided local signs instead was measured and rejected. That
encoding certifies the signs of `q′`, `q″`, … at the adjacent root by
Sturm–Tarski rows. It was compared on four Q(√2) goals: a root of
`x² = √2`, `(x² − √2)² ≥ 0`, the double root of `x² − 2√2x + 2`, and the
triple root of `(x − √2)³(x + 1)`. Kernel replay was slower with local signs in
all eight paired AB/BA fresh-module runs, by 1.3× to 3.9×. The derivative rows
cost more than the sample signs they replace, even where every root needs them.
Native production takes between-root rows from local signs
(`Samples.row`).

The base replay's kernel encoding was chosen by paired measurement of the
candidates listed in [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#kernel-replay-candidate-encodings-to-benchmark)
(`scripts/bench/rcf_kernel_replay.py`; `reports/hexrcf-kernel-replay.md`).
Endpoint signs and Sturm sign variations (`signAt`, `varAt` in
`HexRCF/SignAtCheck.lean`) are `List.rec`/`Int.rec`/`Nat.rec` folds over raw
`Int` and `Nat` operations, using homogenized integer Horner at `n/2^k`.
Polynomial identities are computed and compared on raw coefficient lists
(`HexRCF/CoeffListCheck.lean`) instead of as `DensePoly` expressions. Both have
match-compiled `@[csimp]` twins for compiled code and soundness lemmas
(`signAt_eq`, `varAt_eq`, `CoeffList.eq_sound`). The proof of
`check … = true` is `Lean.reflBoolTrue`. Against the previous `decide` proof
over `Dyadic` evaluation and `DensePoly.beqCoeffs`, kernel time is 0.25–0.44
times on the tactic examples, 0.18–0.25 times at degree ten and 0.04
times for `x^32 = 2`; `reflBoolTrue` alone gives 0.92–1.07 and alternative
literal forms of the certificate change it by at most a few percent.

Reification was chosen by paired measurement on the same harness (`tactic`
arms, which rerun `proveGoal` every round and report its time as `meta_ns`
next to the kernel time). Against the `simp`/`norm_num`/`ring`
reifier with the `DensePoly` carrier degree check, `RealExpr` reflection
together with the raw-tail degree check `CoeffList.posDegree` takes
`proveGoal` elaboration to 0.03–0.14 times and kernel time of the whole proof to
0.50–0.93 times, so elaboration and kernel together are 0.11–0.48 times. On the
certificate alone, where only the degree check changes, kernel time is
0.83–1.03 times, apart from a one-off cold start of 4–10 ms on the first
check in a process. Powers of the variable and of constants are computed directly
(`RealExpr.monomial`, `RealExpr.intPow`): by repeated multiplication, `x^32`
took 1.5 times and a closed `(1/2 + 1/2)^256` about twice the old kernel
time. Dropping the elaboration-time agreement check for reflected atoms saved 2–21% of the remaining elaboration time.
Linking the source to `denote` by explicit congruence proofs gave no
consistent gain (0.88–1.03 elaboration, 0.95–1.05 kernel), so the kernel
checks that link definitionally.
Remaining elaboration time is mostly compiled certificate construction and
quotation.

## Relation to other libraries

- [hex-real-roots](../../HexRealRoots/SPEC/hex-real-roots.md) and its theory
  companion provide `squareFreeCore`, root isolation, `sepPrec` and the Sturm
  theorems used by the replay.
- [hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md) owns the
  multivariate formula syntax and shared reifier. `HexRealCoefficients.RealFormula` is the
  bridge for univariate sentences.
- [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) eliminates
  low-degree quantifiers in several variables and may hand univariate residues
  to `rcf`.
- [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md) decides
  quantifier-free multivariate nonlinear real arithmetic by cylindrical
  coverings. The planned `real_arith` tactic that combines it with virtual
  substitution tries RCF first on univariate residues without symbolic
  parameters.
- Full cylindrical algebraic decomposition is in
  [future work](../../SPEC/future-work.md#cylindrical-algebraic-decomposition).
  The real-closure family that supplies the coefficient arithmetic is
  described under
  [real closures of ordered fields](../../SPEC/future-work.md#real-closures-of-ordered-fields).

## References

- Tarski. *A Decision Method for Elementary Algebra and Geometry.* RAND
  Corporation, 1948; University of California Press, 1951.
- Basu, Pollack, Roy. *Algorithms in Real Algebraic Geometry.* Springer, 2nd
  ed., 2006. Sign determination at roots (Algorithm 10.13) and the
  one-variable decision procedure.
- Li, Paulson. *A modular, efficient formalisation of real algebraic numbers.*
  CPP 2016, and the derived univariate decision procedure in Isabelle/HOL.
- Cohen, Mahboubi. *Formal proofs in real algebraic geometry.* LMCS 8(1), 2012.
- McLaughlin, Harrison. *A proof-producing decision procedure for real
  arithmetic.* CADE-20, 2005.
- de Moura, Passmore. *Computation in real closed infinitesimal and
  transcendental extensions of the rationals.* CADE-24, 2013. The design of
  the real-closure towers.
