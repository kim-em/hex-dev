# hex-rcf (decision procedure for univariate real-closed-field sentences, depends on hex-real-roots + hex-real-roots-theory + hex-poly-z + hex-poly-z-theory + hex-real-formula-theory + Mathlib)

`rcf` is a proof-producing tactic for the one-variable fragment of the first-order
theory of real closed fields: a Boolean combination of polynomial comparisons
in one real variable, under one quantifier over `ℝ` or over a half-open dyadic
interval. Decidability of the whole theory is Tarski's theorem. In one variable
the cell decomposition of `ℝ` by the real roots of a single squarefree
polynomial takes the place of cylindrical algebraic decomposition. Neither
`polyrith` nor `nlinarith` is complete on this fragment, and `decide` does not
apply to quantifiers over `ℝ`.

The tactic runs a compiled search, emits a certificate as a literal, and has
the kernel evaluate a small Boolean checker on it. Only a `true` verdict
produces a proof. A `false` verdict is a diagnostic, and builder failure is a
third outcome distinct from `false`. `hex-rcf` is `mathlib: true` because the
tactic targets `ℝ`, and its soundness theorems live in the same library. The
optional import `HexRCF.RealCoefficients` (under `adapters/HexRCF/`) extends the
same tactic to real algebraic coefficients and to registered closed constants
(see [Real coefficients](#real-coefficients)).

## What `rcf` decides

With `pᵢ ∈ ℚ[x]` and `⊳ᵢ ∈ {<, ≤, =, ≥, >, ≠}`, the sentence forms are

```lean
∀ x : ℝ, φ x
∃ x : ℝ, φ x
∀ x ∈ Set.Ioc (a : ℝ) b, φ x     -- a, b dyadic numerals
∃ x ∈ Set.Ioc (a : ℝ) b, φ x
```

where `φ` is built from atoms `pᵢ(x) ⊳ᵢ 0` with `∧`, `∨`, `¬`, `→`, `True` and
`False`. The reifier rewrites `s ⊳ t` to `(s - t) ⊳ 0` and clears rational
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
`∀ x ∈ Set.Icc a b, φ x`. Non-rational closed coefficients (`Real.sqrt 2`,
`Real.pi`) go to the handlers of [Real coefficients](#real-coefficients) when
`HexRCF.RealCoefficients` is imported, and are refused otherwise.

A false sentence also fails. For a universal the message names a cell where
the body is false (a dyadic sample, or the isolating interval of a root). For
an existential it reports that every relevant cell was checked.

## The reflected language

```lean
inductive Cmp | lt | le | eq | ge | gt | ne
structure Atom where
  p : ZPoly
  cmp : Cmp
inductive Formula
  | atom (a : Atom) | tt | ff
  | not (φ : Formula) | and (φ ψ : Formula) | or (φ ψ : Formula) | imp (φ ψ : Formula)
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
built from the variable, numerals, `+`, `-`, `*`, negation, natural powers and
inversion or division by closed expressions that evaluate to nonzero constants
is reflected as a `RealExpr`
(`HexRCF/RealExpr.lean`). The kernel evaluates `RealExpr.check` on raw
coefficient lists, and `RealExpr.check_sound` gives the scaled evaluation
identity, with `RealExpr.denote` unfolding definitionally to the source
expression. Only comparisons through the canonical real order are reflected.
Other syntax (scientific literals, unfolded definitions, closed
coefficients outside this grammar) falls back to `norm_num` scalar evaluation
and the `rcf_ring` identity tactic.

The reifier caches its walks by expression pointer, so a term that shares
subterms, as repeated squaring does, costs its DAG size rather than its tree
size. It refuses, with an `rcf:` error, a polynomial of degree above 1024 (an
uninterruptible-evaluation guard: the certificate is built by one native call,
`build?`, that heartbeats cannot stop; issue #11410), a
reflected value whose unreduced kernel numerators or denominators exceed 16384
bits, a parsed coefficient above 4096 bits, a closed coefficient or a
`rcf_ring` comparison whose tree has more than 100000 nodes (`norm_num` and
`rcf_ring` walk their input as a tree), and a formula whose expanded tree has
more than 20000 atoms and connectives. These
caps apply to intermediate values, so `x ^ 1025 = x ^ 1025` is refused even
though it cancels.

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

`HexRCF.RealCoefficients` keeps the one-variable, one-quantifier fragment and
the dyadic `Ioc` domains, and allows closed real constants in the
coefficients. Integer and rational goals keep the base certificate path.

### Coefficient grammar

```text
c ::= rational literal | a.toReal | Real.sqrt c | c ^ (1 / n : ℝ)
    | registered closed constant
    | -c | c + c | c - c | c * c | c ^ n | c⁻¹ | c / c
```

Here `a` is a closed `Hex.RealAlgebraicNumber` (including values built with
`RealAlgebraicNumber.ofAlgebraic` and values of a `Hex.QAdjoin` field through
`Coefficients.ofField`), and `n` is a positive natural literal. A local
hypothesis `h : y = c` with `c` closed lets `y` stand for `c`. A coefficient
may divide a polynomial in `x`. Division by anything containing `x` and real
powers of `x` remain unsupported.

Every division in the source, including one later cancelled or multiplied by
zero, gives a guard `c ≠ 0` that must be proved before the goal is accepted.
A zero divisor is refused (`rcf: original closed divisor is zero`) even though
Lean's division is total. No inverse is silently cleared from an inequality.

### Frontend

`Reify.prepare` uses the shared reifier of
[hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md). Division by a
closed coefficient is first rewritten to multiplication by its inverse. Each
maximal closed subterm containing a non-rational constant becomes one
parameter, so `Real.sqrt 2 + Real.sqrt 3` and `(4 - Real.pi)⁻¹` are single
coordinates. When these coordinates fail, the registered-constant handler (see
[Registered closed constants](#registered-closed-constants)) retries once with
*shared* registered subjects split, so every goal the maximal coordinates prove
keeps that proof. A shared subject is an occurrence of a registered subject
that is reachable, through `+`, `-`, `*`, negation and literal natural
powers within the uninterruptible-evaluation exponent guard (64), from two or more of those maximal
subterms. Reachability stops at a whole registered subject and at every other
operation, such as a root or an inverse; occurrences are compared
syntactically, as coordinates are substituted. Every maximal subterm that
reaches a shared occurrence is split through those ring operations, and the
closed subterms this splitting reaches become the parameters. In
`x ^ 2 - 2 * π * x + π ^ 2` the parameters are just `π`, so `2 * π` and `π ^ 2`
are polynomials in one coordinate and identities between them are exact. In
`x ^ 2 = π + √2` the subject `π` is not shared and `π + √2` remains one
coordinate; splitting it would only add a variable to the cell construction. A
registered subject is matched whole and never split, so its own provider is
used; in particular a registered power beyond the exponent guard, such as
`(Real.sin 1) ^ 65`, stays one coordinate. A maximal subterm that reaches no
shared occurrence, such as a purely algebraic coefficient, is never split.
Splitting loses the bounds of the whole subterms (`(late - 3) ^ 2 + 1` encloses
more tightly than its expansion), which is why it is only a fallback; the
algebraic handlers never split. The result is a `RealFormula.Prenex` sentence with parameters
ordered before the bound variable, the fixed valuation `ρ` of the parameters,
the ordered divisor guards, and a kernel proof of
`Prenex.toProp formula ρ ↔ goal`. Bounded domains become the guard atoms
`a < x ∧ x ≤ b`, so they enter the carrier like any other atom.

### Algebraic coefficients

The algebraic handler (`CommonTactic.lean`) proceeds as follows.

1. **Authenticate each coordinate** as a selected real root: a defining
   polynomial with an isolating square whose replay fixes one embedding. A
   polynomial equation alone does not choose a conjugate. `Real.sqrt c` and
   `c ^ (1 / n : ℝ)` with `c ≥ 0` are identified with the nonnegative root of
   `X^n - c` from the power equation (`Real.rpow_inv_natCast_pow`) and
   nonnegativity. For `n > 1`, negative bases get no signed-root reading.
2. **Common field.** `QAdjoin.common` proposes one generator and expresses
   each coordinate as a rational polynomial in it. Each coordinate is checked
   against its source value at the selected root.
   `rcf.algebraic.commonDegree` (default 64) bounds the product of the distinct
   generator degrees before this search, and a decline names that option.
   Coefficient interpretation keeps two *uninterruptible-evaluation guards*
   (`Hex.RCF.RealCoefficients.EvalGuard`): a natural-power exponent or root
   degree above 64, and a coefficient tree of more than 100000 nodes, decline
   the coefficient, and the next method is tried, as for
   `(2 : ℝ) ^ (1 / 1000000 : ℝ)`. They are not `Hex.Reflect` budget
   dimensions: compiled `RealAlgebraicNumber` evaluation performs one `natPow`,
   root or `mul` as a single pure step that neither heartbeats nor cancellation
   can stop, so without them such a coefficient runs past `maxHeartbeats`.
   Interruptible evaluation would remove them (issue #11407).
3. **Specialize** each atom to a polynomial over the field, with a proved
   evaluation law (`RepresentationSpecialize.polynomial`).
4. **Finite cell certificate.** Build a squarefree carrier over the field,
   isolate its real roots with Sturm–Tarski queries at dyadic endpoints, and
   record every atom's sign at every root and at a dyadic sample of every
   sector. Signs of field elements come from enclosures of the selected
   generator (`rcf.algebraic.maxDoublings` precision doublings).
5. **Replay.** The kernel decides `FieldCells.check … = true`.
   `FieldCells.forall_formula` and `FieldCells.exists_formula` turn this into
   `∀ x, formula.toProp (valuation x)` or `∃ x, …` at the authenticated real
   values, and the frontend equivalence gives the goal.

The checker validates polynomial identities, signs and nonzero leading
coefficients at the selected generator. It does not need irreducibility of the
common defining polynomial: a native field instance is used only to produce
the candidate. `Coefficients.prepare` returns the authenticated coordinates;
their `build` produces a frozen certificate for either verdict, and `check`
revalidates the source and divisor guards before replaying it, so a false
certificate stays a diagnostic. The legacy fixed-field API
(`Coefficients.prepareField`, `Replay.check`, `Replay.check_sound`), which
still requires common-polynomial irreducibility, and the packet interfaces (`CellReplay`,
`CompleteReplay`, `SectionReplay`, `PointReplay`) expose the same checks to
callers that build certificates themselves.

```lean
example : ∀ x : ℝ, x ^ 2 + (5 / 3 : ℝ) ^ (1 / 4 : ℝ) > 0 := by rcf
example : ∃ x : ℝ, x = Real.sqrt (3 + Real.sqrt 2) ∧ 2 < x ∧ x < 3 := by rcf
-- α: a selected real quartic root near 1.355 (conformance/HexRCF/FiniteDefault.lean)
example : ∀ x : ℝ,
    x ^ 2 - (α.toReal + Real.sqrt 2) * x + α.toReal * Real.sqrt 2 < 0 →
      1 < x ∧ x < 2 := by rcf
```

These need raised `maxHeartbeats` and `maxRecDepth`, recorded with each
example in the manual.

For algebraic coefficients the procedure is complete: exact arithmetic, signs
and root isolation over a real number field decide every sentence of the
fragment. The required theorems are that production terminates on valid
algebraic input and that its certificates are accepted.
`Replay.buildCellsTotal_spec` proves this for prepared exact-field input:
`FieldCells.produce` yields a certificate that `Replay.checkCells` accepts with
the correct verdict. Complete source construction is not yet covered by a
theorem ([#10358](https://github.com/kim-em/hex-dev/issues/10358)). The tactic also
applies the limits above, so it may fail with a resource diagnostic on a true
sentence.

### Registered closed constants

A transcendental constant such as `Real.pi` or `Real.exp 1` is supported
through a caller registration, which pairs the exact real with a procedure
producing rational enclosures and a proof that every enclosure contains it:

```lean
structure Registration (subject : ℝ) where
  version : Nat
  approximation : Rat → Bounds
  containment : ∀ δ, 0 < δ → Contains (approximation δ) subject
```

`@[rcf_constant]` registers a declaration of this type for a closed `subject`.
In `hex-dev`, `HexRCF.RealCoefficients.Pi` registers `Real.pi` with width at most
any positive request `δ`, so its enclosures refine past any rational other than
`π`; the tactic itself requests only its fixed ladder down to `2⁻⁶⁴`, which
already passes Mathlib's twenty-digit bounds. For `δ ≥ 2⁻⁶⁰` it returns Mathlib's twenty-digit bounds (`Real.pi_gt_d20`,
`Real.pi_lt_d20`). Finer requests use Machin's formula
`π = 16 arctan (1/5) - 4 arctan (1/239)`: partial sums of the alternating series
of each `arctan` with an even and an odd number of terms enclose it, rounded
outward to decimals; the request sets the number of terms. Import it to use
`π` (in a `module`, also `meta import` it). The `HexRCF.RealCoefficients`
umbrella does not import it, since a caller's own registration of `π` would be a
rejected duplicate. Hex supplies no other providers.
`conformance/HexRCF/NamedConstants.lean` registers `Real.pi` and `Real.exp 1`
with coarse bounds of its own. The tactic evaluates the
procedure, freezes the enclosures as literals, and the kernel checks that the
procedure returns each literal and the containment proofs at those literals. The certificate binds each used
registration's subject and version, and the request `δ` it was built at;
`Finite.check` replays it at that request.

A square root `√q` of a rational `q` has no provider: its enclosure is
rounded outward from the exact radicand by monotonicity (`Contains.sqrt`), on
the dyadic grid of the request, so its proof checks two rational inequalities.
Any other closed algebraic coefficient, such as `√(3 + √2)` or `2 ^ (1 / 3)`,
has its enclosure proved by the exact frontend (`AlgebraicBounds.enclose`).
Source divisors inside a radicand remain guards of the original sentence, so
`√(2 + 0 / (1 - 1))` is rejected as a zero divisor. The handler proves
each such enclosure once per goal, at the finest request, and shares it with
every provider request, pass and reduced target. It is proved outside the
attempts' transactions, so its proof auxiliaries survive their restores: an
attempt that meets an algebraic coefficient without an enclosure fails, the
handler proves the enclosure and runs the attempts again. If the finest
enclosure fails, each attempt encloses that coefficient at its own request.

When every provider request fails on the original target, the handler tries a
reduced target once. Every other outcome stands: a final verdict (a replayed
false verdict or a zero divisor), a decline, a returned failure (source
admission, budget, missing registration) and any other exception, such as an
elaboration or kernel error. The reduced target replaces each closed algebraic
subterm whose minimal polynomial is linear by its rational value (`AlgebraicBounds.rational?`),
with the equality proved by the exact algebraic frontend and the proof
transported back.

A candidate subterm contains no registered subject and no divisor other than a
rational literal, counting real-algebraic carrier divisions as source admission
does. The search descends through ring operations and through subterms
containing registered subjects. A division node is kept and searched only
through its numerator; an inverse is a leaf. The search stops at whole
registered subjects and at every other leaf, and otherwise takes the outermost
candidate. Apart from rational literals, whose guards the original pass decides
exactly, every original divisor survives in the reduced target and keeps its
guard. This includes a divisor inside a whole registered subject that the
reduction exposes: source admission inventories both field and carrier
divisions inside registered subjects.

So in `π * (√2 * √2 - 2)` and `(√2 * √3 - √6) * π` the algebraic factor is
exactly zero rather than enclosed.

If that reduced target also fails, or no subterm qualifies, the handler tries
the coefficients of each comparison (`Relations.reduce?`). A comparison
`a ⋈ b` without the bound variable of an inner binder is collected as the
polynomial `a - b` in the quantified variable and the registered subjects (and
other closed non-algebraic terms), with closed algebraic expressions as
coefficients: ring operations, natural powers with literal exponents and
division by nonzero rational literals are expanded, and whole registered
subjects are matched before descending. Each coefficient with a rational exact
value (`AlgebraicBounds.rational?`) is replaced by it and zero terms are
dropped; the comparison becomes `a - b - … ⋈ 0` by `ring` identities and the
exact frontend's equalities. Only comparisons where some coefficient was
replaced are rewritten, and a target with an original divisor other than a
rational literal (counting carrier divisions as above) is not rewritten, nor is
a comparison dividing by a registered subject, so no guard is removed. The
providers of the original target are validated first, so a registration error
stands even when the reduced target has no registered subject. This uses relations of the algebraic field that only
appear after polynomial arithmetic, such as `√2 · √2 = 2` in
`π · √2 · √2 - 2 · π` and `√2 · √3 = √6` in `π · √2 · √3 - π · √6`. A reduced
target without registered subjects goes to the exact frontend. Each reduced
target is equal to the original (the rewrite is a proved equality of
propositions), so a final verdict of this handler on a reduced target (a
replayed false verdict or a zero divisor) is final for the original and is
reported; the exact frontend's own refutations are not. Otherwise, if every
reduced target fails, the original failure is reported, so every goal the
original target proves and every diagnostic other than a final verdict is
unchanged. Only duplicate registrations are validated on the original: a
provider whose approximation or containment fails is not consulted again, so a
reduced target without its subject can still prove the goal or report a false
verdict.

A relation between coefficients of different monomials is used only through a
completed square. In `x ^ 2 - 2 · √2 · π · x + 2 · π ^ 2 ≥ 0`, a tangent at
`x = √2 · π`, the coefficients `1` and `2` are rational, but the tangent needs
`(√2) ^ 2 = 2` across the coefficient `-2 · √2` of `π · x`. If the coefficient
reduction also fails, the target is tried once more with every comparison
(`≤ < ≥ > = ≠`, under a universal or existential quantifier) whose collected
difference is quadratic in the variable,
`A · x ^ 2 + B · x + C` with `A` a nonzero rational in the collected polynomial
itself (an `x ^ 2` term with another atom declines) and `B`, `C` free of the
variable, rewritten to
`A · (x + β) ^ 2 + R` with `β = B / (2 · A)` and `R = C - A · β ^ 2` collected over
the atoms. The rational coefficients of `R` are reduced as above, and the
comparison is rewritten only when one was. Here `R = (2 - (√2) ^ 2) · π ^ 2` is
exactly zero, so the target becomes `(x + -1 · (√2 · π)) ^ 2 ≥ 0`, where the
closed `β` is one coordinate. The same gates and collection bounds apply, to `β` and `R` as well. A linear
comparison such as an explicit witness `x = √2 · π` has no `x ^ 2` term and is
kept, so it still selects the witness. A comparison that is the whole body
with a zero residue becomes `A · (x + β) ^ 2 ⋈ 0` under the one quantifier; when
that is false (for example `∀ x, … > 0`, `∀ x, … ≠ 0` or `∃ x, … < 0` with
`A > 0`), the cells can refute it, and that replayed false verdict is reported
for the original target. A difference that is quartic in the variable, `A · x ^ 4 + B₃ · x ^ 3 + …`
with `A` a nonzero rational in the collected polynomial, is completed twice:
`A · (x ^ 2 + a · x) ^ 2` with `a = B₃ / (2 · A)` matches the two leading terms,
the quadratic remainder is collected with its rational coefficients reduced,
and it is then completed as above or kept when constant in the variable; a
linear remainder declines. Some coefficient must reduce in one of the two
remainders, and an emitted shift that `ring` proves equal to `a` reuses its
syntax so both squares share one coordinate. So `(x ^ 2 - 2 · √2 · π · x + 2 · π ^ 2) · (x ^ 2 + 1)`
becomes `(x ^ 2 + -1 · (√2 · π) · x) ^ 2 + (x + -1 · (√2 · π)) ^ 2`.
Differences of degree three or above four in the variable are not completed.

The tactic refines the request until the proof settles: it tries `δ = 2⁻⁴, 2⁻⁸,
2⁻¹⁶, 2⁻³², 2⁻⁶⁴` (`Finite.requests`) in turn, preparing, building and checking
a certificate at each, one transaction per request. A request whose frozen
enclosures all equal the previous attempt's is not rebuilt, but refinement
continues, since a provider may improve only at a later request. Unresolved
signs, guards and failed proof searches are retried at the next request. A
replayed false verdict and an exactly zero original divisor are final, since
finer bounds cannot change them. A failed cell construction ends the pass when
the radical of the non-linear atoms has a repeated root at the source
valuation: replay needs a nonzero leading coefficient on every element of the
radical's squarefree chain, so no request can certify those cells, singleton
bounds included. The handler shows the repeated root on the signed remainder
chain of the radical and its derivative at the current bounds: the elements up
to one of positive degree have leading coefficients of known nonzero sign, and
every coefficient of the next element is exactly zero, with at least one closed
algebraic coefficient whose exact value is zero (`Relations.zero?`, which
builds no proof and evaluates the algebraic coefficients without checking
them). Zeros shown only by registered providers, such as singleton bounds, do
not stop the pass, though the same argument would apply. The tangent
`x ^ 2 - 2 * √2 * π * x + 2 * π ^ 2` ends its chain in such a constant, so each
pass stops after its first request; the failure reported for the pass is that
request's. When every request fails with the maximal
coordinates, the whole schedule is repeated once in an *extended pass*: shared
registered subjects are split (see [Frontend](#frontend)), square roots of
registered non-algebraic radicands are enclosed, and some universal quadratics
go to cells, as described below. The first pass is exactly the procedure without these
three extensions, so every goal it proves keeps its proof. The extended pass
runs only when one of the extensions applies. When it applies but cannot help,
the failure is reported only after a second request schedule. A false verdict or zero divisor from either pass is
reported at once; otherwise, if the extended pass also fails, the last failure
of the first pass is reported.

Enclosures prove strict signs (a positive lower or negative upper bound), and a
zero sign only from a checked zero singleton, such as the root `√(π - 4)` of a
nonpositive radicand bound. An interval that merely contains zero leaves the
sign unresolved, so `π - π` needs an algebraic identity. If the enclosures leave
a needed sign undetermined, the tactic fails with that diagnostic rather than
reporting a false sentence. Registered constants combine with algebraic
coefficients, whose enclosures come from `Contains.sqrt` or selected-root
replay at the same request; `∃ x, x ^ 2 = π + √2 ∧ 2 < x ∧ x < 3` needs a
request finer than `2⁻⁴` for `√2`. A square root whose radicand mentions a registered subject and is
outside the exact algebraic syntax, such as `√π`, has no selected-field
presentation. In the extended pass it is one more coordinate, enclosed from the
radicand's bounds (`Contains.sqrt`), rounded outward to a dyadic grid of width
at most a quarter of the request, finer when a positive radicand bound needs it; the identity
`(√π) ^ 2 = π` is not used. As for exact-handler deferral, the goal's syntax
decides, so a registered algebraic alias under a root keeps the exact algebraic
route.

```lean
example : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (4 - Real.pi) > 0 := by rcf   -- proves 4 - π ≠ 0
example : ∃ x : ℝ, x = Real.exp 1 ∧ 2 < x ∧ x < 3 := by rcf
```

These goals need only signs of closed expressions. The existential takes its
witness from the conjunct `x = Real.exp 1`. A goal whose cells depend on the
constant uses the cell construction of the algebraic path with
enclosure-derived coefficient signs: the carrier is the specialized atom
polynomials over the coefficient expressions, repeated roots are removed by
checked root-preserving identities, and every atom sign at every root and
sector sample is recorded and replayed from frozen evidence. The caller
supplies no witness, convergence law or transcendence hypothesis.

An atom whose specialized polynomial is `a * x + b` with rational `a ≠ 0` and
`b`, such as `2 < x`, stays out of the carrier when the goal also has another
atom. Its root `-b / a` is one of a sorted list of rational points, and its
sign on each cell of those points follows from the root's position and the sign
of `a`. The carrier of the remaining atoms is isolated as before, with each
interval bisected until no rational point lies strictly inside it; the check
also requires that every interval lies weakly on one side of every point. A
real point lies in one cell of each decomposition, and the replay evaluates the
formula on each pair of cells that meet, decided by comparing interval endpoints
with the points. If bisection reaches a carrier root equal to a rational point,
or any part of this certificate fails to build, the goal uses the carrier of
all atoms.

```lean
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = Real.pi := by rcf
example : ∀ x : ℝ, (x ^ 2 - Real.pi) ^ 2 ≥ 0 := by rcf
```

These need raised `maxHeartbeats` and `maxRecDepth`
(`conformance/HexRCF/PolynomialTactic.lean`). The method is chosen from the
syntax and the registered bounds before any search. An explicit equality witness
always keeps direct containment. Otherwise cells are used for an atom of degree
above two, a quadratic existential with a nonlinear equation that does not hold
definitionally at its designated registered witness, and a quadratic existential
refuted at that witness, either by the bounds (`∃ x, x ^ 2 < π - 3`) or by a
strict inequality whose sides agree definitionally there (`∃ x, x ^ 2 < π ^ 2`),
and a universal goal whose matrix is a single quadratic atom with a coefficient
in the coordinates (`∀ x, x ^ 2 - π * x + 3 > 0`), or that has a quadratic atom
with a rational leading coefficient, a constant term in the coordinates and a
formally zero discriminant (`∀ x, x ^ 2 - 2 * π * x + π ^ 2 ≥ 0`, once `π` is
shared), the last two only in the extended pass; every other goal keeps direct
containment, including a rational tangent such as `x ^ 2 ≥ 0`. Direct
containment proves a universal quadratic only when nonlinear arithmetic finds
the square, as in `∀ x, x ^ 2 + π > 0`, and cannot certify a double root. A
failed search reports `rcf: supplied bounds did not establish the goal`. A witness that is a source coefficient is substituted
exactly, so `x - π` at `x = π` is zero. A witness the bounds leave undecided is
not refuted, since direct bounds may still prove it. Neither method retries the
other after a false verdict, replay failure or exhausted isolation depth.

With finite enclosures the procedure is incomplete: it cannot decide a
relation that needs an exact identity between constants, beyond the polynomial
identities in shared subjects that the frontend exposes. Apart from closed
algebraic subterms, comparison coefficients and completed-square residues with
rational values, an
algebraic coordinate is a free variable in this path, so a relation that needs
an elimination beyond a completed square is never settled. A complete mode would
need convergent approximations and transcendence of each constant over the
field generated by the previous ones (transcendence of π and of e over ℚ does
not give this for ℚ(π, e)). Such hypotheses are not assumed.

### Infinitesimal samples

The towers of [hex-real-closure](../../HexRealClosure/SPEC/hex-real-closure.md)
produce samples with positive infinitesimals. `Realization.exists_real` turns
an accepted one-infinitesimal replay into an ordinary real witness for the
whole source formula. Using such samples inside `rcf` is planned under
[#10378](https://github.com/kim-em/hex-dev/issues/10378). Infinitesimals stay
internal: a real existential is concluded only after the finite constraints
at the sample are realized at an ordinary real point.

### Library boundary

The adapter is the default Lake target `HexRCFRealCoefficients`
(`srcDir := "adapters"`, namespace `Hex.RCF.RealCoefficients`), built by
`lake build` and CI but not imported by the published `HexRCF` umbrella. Its
extra dependencies are the `adapter_deps` in `libraries.yml`. Reusable
arithmetic, root isolation and sign determination stay in the Mathlib-free
libraries HexRealAlgebraic, HexSturm, HexNumberField, HexOrderedFn and
HexRealClosure, none of which depends on the adapter.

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
does not yet declare `HexRCFNative`. `HexRCF/LintTests.lean` runs the Batteries environment linters
over the library. Test modules are built by a separate non-public target and
are not re-exported. `adapters/HexRCF/RealFormula.lean` relates `Sentence` to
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
  multivariate formula syntax and shared reifier. `HexRCF.RealFormula` is the
  adapter for univariate sentences.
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
