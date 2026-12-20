# hex-number-field-tower (depends on hex-number-field + hex-resultant + hex-berlekamp-zassenhaus)

Executable successive algebraic extensions of `ℚ`. The library supports
canonical arithmetic within a fixed tower, Trager factorization, adjoining a
specified algebraic root, constructing splitting fields, and flattening a tower
to one primitive-element presentation.

The tower is a field with a fixed embedding into `ℂ`, not an abstract field only
specified up to isomorphism. Every level therefore records both an irreducible
defining polynomial over the preceding tower and the absolute `AlgebraicRoot`
chosen as its generator.

## Representation

`opaque` below marks the public abstraction boundary, not the implementing
keyword, per the hex-number-field SPEC's representation convention; the
implementation seals `NumberTower` and `Elem` with `structure ... private
mk ::` so that `Internal.extend?` remains the only level admitter.

```lean
namespace Hex

opaque NumberTower

namespace NumberTower

def rat : NumberTower

/-- Canonical mixed-radix rational coordinates in `T`. -/
opaque Elem (T : NumberTower)

abbrev Poly (T : NumberTower) := DensePoly (Elem T)

instance : DecidableEq (Elem T)
instance : Zero (Elem T)
instance : One (Elem T)
instance : Add (Elem T)
instance : Sub (Elem T)
instance : Neg (Elem T)
instance : Mul (Elem T)
instance : Inv (Elem T)
instance : Div (Elem T)
instance : SMul Rat (Elem T)

def dim (T : NumberTower) : Nat
def coeffs (a : Elem T) : Array Rat

end NumberTower
end Hex
```

Internally, `NumberTower` is a validated array of levels. A level stores its
degree, the defining polynomial's coefficients as flattened rational coordinate
arrays over the preceding dimension, computational irreducibility evidence, and
the chosen absolute root. An element stores exactly `T.dim` rational coordinates
in the mixed-radix basis

```text
α₁^e₁ * ... * αₙ^eₙ,  0 ≤ eᵢ < dᵢ.
```

This flattened representation avoids a runtime-dependent Lean carrier while the
index `Elem T` still supplies the per-tower arithmetic operations required by
`DensePoly` gcd and resultant algorithms. Coordinate equality is exact within a
fixed checked tower. Inversion is totalized by `0⁻¹ = 0`. Rational scalar
multiplication acts coordinatewise; the theory companion pins this executable
action as the `qsmul` field of its law-bearing `Field (Elem T)` structure.

Raw constructors are private. Only the smart constructors below may create a
`NumberTower`. Each level stores a successful executable factorization check and
a consistent chosen complex embedding by construction. The computational
library does not turn those Boolean checks into semantic irreducibility or claim
a `Lean.Grind.Field` instance; factorization-check soundness and the law-bearing
field structure live in the theory companion.

## Dependent result types

```lean
namespace Hex.NumberTower

structure Extension (T : NumberTower) where
  tower   : NumberTower
  embed   : Elem T → Elem tower
  gen     : Elem tower
  root    : AlgebraicRoot

instance : Inhabited (Extension T)   -- the identity extension of `T`

def checkFactorization (f : Poly T) (scalar : Elem T)
    (factors : Array (Poly T × Nat)) : Bool

structure Factorization (T : NumberTower) (f : Poly T) where
  scalar  : Elem T
  factors : Array (Poly T × Nat)
  checked : checkFactorization f scalar factors = true

inductive Roots (T : NumberTower) where
  | all
  | finite (roots : Array (Elem T × Nat))

structure Splitting (T : NumberTower) (f : Poly T) where
  extension : Extension T
  roots     : Roots extension.tower

structure Flattening (T : NumberTower) where
  root          : AlgebraicNumber
  toPrimitive   : Elem T → QAdjoin root
  fromPrimitive : QAdjoin root → Elem T

end Hex.NumberTower
```

`Factorization.checked` is an executable certificate that the scalar and
monic positive-multiplicity factor array reconstruct the input and that every
listed factor passes the tower irreducibility checker. The companion gives its
semantic interpretation. Factors are sorted lexicographically by canonical
coordinate arrays. The zero polynomial has scalar zero and an empty factor array.
`Roots.all` records that every element is a root of the zero polynomial.

## Constructors and operations

```lean
namespace Hex.NumberTower

/-- Build a one-level tower for the irreducible presentation `ℚ(x)`. -/
def ofPolyQuot [ZPoly.CheckedIrreducible p]
    (hsf : HasOnlySimpleRoots p)
    (rep : RefinedIsolation p) (h : SimpleRoot.mk rep = x) :
    Extension rat

/-- Adjoin the selected absolute algebraic root to `T`. -/
def adjoin? (T : NumberTower) (a : AlgebraicRoot) : Option (Extension T)

/-- Complete irreducible factorization with multiplicity. -/
def factor? {T : NumberTower} (f : Poly T) : Option (Factorization T f)

/-- Construct an extension in which `f` splits into linear factors. -/
def split? {T : NumberTower} (f : Poly T) : Option (Splitting T f)

/-- Replace the whole tower by one canonical primitive-element field. -/
def flatten? (T : NumberTower) : Option (Flattening T)

end Hex.NumberTower
```

An operation takes its tower implicitly when a later argument's type names
it, so `factor? f` and `split? f` recover the field of definition from the
polynomial, while `adjoin? T a`, `flatten? T`, `liftZPoly T p` and the
constants keep it explicit because no other argument mentions it. `Elem` is a
structure indexed by the tower, so the inference is by structure injectivity,
not by unfolding coordinates. Dot notation on the tower is therefore not
available for the implicit operations: write `factor? f`, not `T.factor? f`.

`ofPolyQuot` takes squarefreeness explicitly because its returned extension
stores an `AlgebraicRoot`. Although irreducibility implies squarefreeness in
characteristic zero, that implication belongs to the theory companion, while
`HasOnlySimpleRoots p` is already decidable and can be supplied by a
Mathlib-free caller.

These operations retain `Option` because their successful results contain new
dependent carrier indices and certificates; there is no honest junk
`Extension T` or `Flattening T` with which to implement a `panicWith` wrapper.
The theory companion proves every result is `some` for a valid input. Callers
may preserve the checked API or eliminate `none` using those theorems.

## Embedding invariant

For a tower with generators `α₁, ..., αₙ`, each level polynomial `fᵢ` must satisfy

```text
fᵢ(αᵢ) = 0
```

after coefficients from the lower tower are evaluated through the already chosen
embedding into `ℂ`. Irreducibility alone is insufficient: it would define an
isomorphic abstract extension but could choose the wrong conjugate.

The computational layer enforces the invariant through constructor-produced
certificates:

- `ofPolyQuot` uses its supplied matching `RefinedIsolation`.
- `adjoin?` selects the unique irreducible factor that vanishes at the requested
  `AlgebraicRoot` under the current embedding.
- `split?` calls `adjoin?` for every new generator.

If serialization is later added, decoding must rerun these validations. No raw
level decoder may be public.

## Tower arithmetic

Addition and negation act coordinatewise. Multiplication recursively convolves
mixed-radix coordinates and reduces from the highest generator downward by each
monic defining polynomial. Inversion uses extended gcd in the top polynomial
quotient and recurses into the lower coefficient field. `rat` has dimension one
and identifies `Elem rat` with `Rat`.

Natural powers are repeated multiplication, integer powers add inversion,
and `NatCast`, `IntCast` and `OfNat` instances embed integers through
`ofRat`, so `a ^ 3 = 2` reads as it does for `PolyQuot`.

The computational layer implements the quotient operations, including
`inv 0 = 0`. The companion turns the checked factorization evidence into
semantic irreducibility and proves the field laws, following the quotient-field
pattern of `PolyQuot` and `hex-gfq-field`.

## Real sign and comparison

The following additions are future work extending the
[exact comparison contract](../../SPEC/Libraries/hex-real-algebraic.md#exact-comparison-strategies)
to towers. They are specified work, not implemented order instances. A real tower means
that every **selected absolute generator** is real. Its other embeddings may
be complex. Provide a checked real-tower predicate from the generators' exact
reality tests and prove `isReal_iff`; do not equate this with being a totally
real number field. Real elements of a complex tower instead require their own
reality witness for the fixed embedding.

`NumberTower.sign` returns `-1`, `0` or `1`, and `NumberTower.compare x y`
returns the ordering determined by `sign (x-y)`. Total entry points take the
real-tower proof, or (for an individual sign) a checked element-reality proof;
checked wrappers reject nonreal inputs. There is no unconditional order on
`Elem T` for arbitrary `T`. Coordinate equality decides zero first, including
expressions reduced to zero by the tower relations. No numerical zero test
replaces that field invariant.

For a nonzero element `x`, form the absolute norm polynomial of `S-x` by
`Norm.iterated`, clearing rational denominators at the end by a positive
integer. It is a nonzero polynomial `E(S)` of degree at most `T.dim`,
annihilating the selected evaluation; repeated roots are allowed. This uses
one bounded norm step per level, no factorization or primitive-element
flattening. Set `B = E.evalLowerDenom`, which removes all zero roots and
content before computing the reciprocal-Cauchy bound `|x| ≥ 1/B`.
Require the new `signEliminant_spec` for this use of the existing norm code;
a norm-factorization theorem alone is not the selected-value annihilation
bridge.

Evaluate mixed-radix coordinates recursively at the stored generators. At
each node, use `Disambiguation.evalMajorant` with the child-coordinate
magnitude bounds from `RawEvaluation.coordsMajorant` and that node's absolute
generator polynomial. This gives a computable majorant `C_v ≥ 1`; rational
leaves use `C_v=1`. Define the evaluator's precision parameter `k` to guarantee
radius at most `C_v*2^-k`. Refine the node's generator to `k+1`, and evaluate
each coefficient child `w` at `k + ceilLog2 C_w`, so every coefficient input
ball has radius at most `2^-k`. Horner's majorant now applies at the parent.
These shifts are necessary: recursively supplied coefficient errors are not
all one unit without them. Rational leaves use exact rational-to-dyadic balls.
Require `signBall_bound` by induction on levels, including sound membership.

For root-node majorant `C`, evaluate on the finite schedule
`0 .. P`, `P = evalDisambiguationLimit E C`. At most `P+1` evaluations occur;
at the endpoint the radius is at most `1/(8B)`, so the real centre determines
the nonzero sign. Earlier exit requires a strict real-interval gap from zero.
A uniform input bound on generator target precision is
`P + max_path (sum of ceilLog2 C_w along the path) + 1`; all paths and
majorants are computed from the finite coordinate tree. Each refinement uses
`fuelFor` with that generator's polynomial and current precision. Norm
elimination is structural in the tower length, and evaluation is structural
in the same length and each stored degree. Thus neither termination argument
uses the desired sign. The empty tower reduces to rational sign.

This nested ball evaluator and its bounds are new obligations. The existing
`Evaluation.evalElem?`/`RawEvaluation.evalCoords?` materialize intermediate
lazy algebraic roots via resultants; citing them alone does not supply a
cheap recursive ball algorithm or its error bound. They supply the reference
value `A_T(x)`: exactify the successful evaluation result. Their success and
semantic bridges already exist in the tower companion. Require `sign_eq`:
`orderOfSign (sign x) = (A_T(x)).realCompare 0`, and `compare_eq`:
`compare x y = (A_T(x)).realCompare (A_T(y))`, under the stated reality
hypotheses. Sign of a real difference supplies comparison inside a real tower.

Provide `sign?_isSome` and `compare?_isSome` for valid real inputs; any total
wrapper panic fallback is **unreachable-by-pipeline-invariant** by these
named theorems. Checked nonreal input is rejection, not fallback zero/equality.
A real element of a complex tower can obtain its reality witness through
materialization and the exact algebraic reality test; charge that preparation
separately. The sign bound then uses all chosen complex generator embeddings
and still applies to the certified real result.

Conformance and Phase-4 sign/compare families, python-flint and Z3 RCF
comparisons, and any required ceilings follow the
[number-field comparison evidence rules](../../HexNumberField/SPEC/hex-number-field.md#comparison-conformance-and-phase-4-evidence).
Sweep depth, dimension and coordinate height independently, and compare
recursive evaluation with materialization. Include coordinate zero, rational and negative values,
relations reducing to zero, close nonzero values, multiple choices of real
generator embedding, and rejection of nonreal elements. Measure norm setup
and recursive evaluation separately; do not hide materialization or flattening
in a preconstructed-input timing. This adds no dependency on
`hex-real-algebraic` to the tower library.

## Trager factorization

`factor? f` first separates content and runs Yun decomposition over `Elem T`.
Each squarefree component is factored independently, and the Yun index is the
output multiplicity. This rule is mandatory; factoring the whole input norm and
recovering multiplicity afterward is not accepted.

For one squarefree component `g`:

1. If `T = rat`, clear denominators and factor `g` directly with
   Berlekamp-Zassenhaus over `ℤ`.
2. Otherwise write `T = K(αₙ)`, let `d` be the top defining-polynomial degree,
   and let `m = degree g`. For `N = d * m`, define

   ```text
   tragerShiftCount(d, m) = choose(N, 2) + 1.
   ```

   Enumerate exactly that many distinct shifts in the deterministic order
   `0, 1, -1, 2, -2, ...`.
3. For each `c`, substitute `X - c * αₙ` and compute only the one-level norm
   `Res_Y(mₙ(Y), g(X - cY))`, a polynomial over `K`. The shifted
   bivariate input is constructed by descending Horner evaluation. At a
   quadratic level `mₙ(Y) = Y² + bY + a`, keep two accumulators `A(X), B(X)`
   modulo this relation throughout the shift and compute the exact norm as
   `A² - bAB + aB²`. Other degrees use the general resultant.
4. Accept the first shift whose one-level norm is squarefree over `K`. Among the
   `N` conjugate shifted roots, each unordered pair excludes at most one integer
   shift, so `tragerShiftCount` proves that the bounded search succeeds.
5. Recursively call the same factorization algorithm on that norm over `K`.
6. If the norm has one irreducible factor, return the canonical monic component:
   the singleton recovery product proves that this is exactly the factor that
   gcd recovery would return. Otherwise embed each lower-tower factor into
   `Poly T`, take its gcd with the
   shifted component, undo the shift, normalize monically, and discard
   constants. When the shifted component is monic and smaller than the lifted
   factor, recovery uses monic remainder division for the first Euclidean
   remainder and resumes the reference gcd chain with its remaining fuel.
7. Verify that the recovered factors reconstruct the component and pass the
   tower factorization checker. For a singleton norm the returned component
   reconstructs by construction; irreducibility follows from the recursively
   checked norm and the proved recovery product. Public tower operations use
   validated `NumberTower` values. The raw helpers taking `List Level` do not
   validate arbitrary presentations and do not certify that their input list
   defines a tower of fields. In particular, `Internal.extend?` checks a new
   relation over its already validated parent tower.

Each recursive step uses a one-level executable resultant, not a determinant
materialized as a dense matrix. It is intentionally not replaced by one absolute
norm: a factor defined over an intermediate field can make the absolute norm a
repeated power for every top-generator shift. `hex-resultant-theory` full
agreement is required to prove that the norm factorization and gcd recovery are
complete.

## Adjoining roots

`adjoin? T a` lifts `a.p` to `Poly T`, factors it, and evaluates each factor under
the fixed embedding of `T` together with `a.toComplex`. The
`evalDisambiguationPrec` construction from `hex-number-field`, applied to each
factor evaluation eliminant, refutes every wrong factor. The selected factor
passes the recursive irreducibility checker and becomes the new defining
polynomial; its semantic irreducibility is a companion theorem.

If the selected factor is linear, `a` already belongs to the embedded tower. The
result is an identity extension with `tower = T`, `embed = id`, and `gen` equal
to the recovered tower element. Otherwise append one validated level.

## Splitting fields

`split? f` returns `Roots.all` for zero and a finite empty array for a nonzero
constant, without extending the tower. For a nonconstant polynomial:

1. Factor over the current tower.
2. For each nonlinear irreducible factor, compute an absolute integer eliminant
   by recursively taking norms to `ℚ`.
3. Isolate the eliminant roots and retain a root that zeros the original factor
   under the current embedding.
4. Call `adjoin?`, map the remaining polynomial into the returned tower, and
   refactor.
5. Stop when every factor is linear; collect equal roots into positive
   multiplicity buckets.

Every nonidentity adjoining step makes one selected factor linear, so the sum of
remaining nonlinear degrees decreases. This supplies the outer termination
measure. The returned extension is generated only by roots of the input.

## Flattening

`flatten?` combines the fixed generators one level at a time. For generators
`θ` and `α`, enumerate the same deterministic integer shifts and try
`γ = θ + c * α`. Compute its integer eliminant by iterated resultants and accept
the first candidate whose irreducible factor has degree equal to the combined
dimension at that generator-adjoining step. This degree test is the executable
primitive-element certificate.

At a generator-adjoining step, write `n = deg θ`, `M = deg α`, and let the
combined dimension be `d`. Both a degree collision and a non-linear recovery
gcd require a conjugate pair satisfying
`θᵢ - θ₁ = c * (α₁ - αⱼ)` with `αⱼ ≠ α₁`. Thus both failure modes form one set
of at most `n * (M - 1)` bad shifts. A proper relative level has degree at
least two, so `n ≤ d / 2`; the absolute field `ℚ(α)` is a subfield of the
combined field, so `M ≤ d`. Hence the shared bad set has size at most
`choose(d, 2)`. The zero shift is included among the possible bad values, so
the count does not require a separate nonzero case.

Set `flattenShiftCount(d) = choose(d, 2) + 1` and test that many values in
signed order beginning with zero. The direct scan accepts only full-degree
candidates whose validated linear-gcd coordinates succeed, and otherwise
continues without invoking trace recovery. If it is exhausted,
`AlgebraicPoly.Common.extendShift?` retains the maximum-degree candidate from
the same bounded primitive-element search; the companion theorem proves that
this candidate generates the compositum. The theory companion proves both
searches and checked canonicalization total on valid algebraic inputs.
Candidate factor selection uses `evalDisambiguationPrec`, so both shift
searches and root selection have input-computable finite bounds.

For an accepted `γ = θ + cα`, first lift the minimal polynomials of `θ` and `α`
into `ℚ(γ)[Y]` and take the gcd of `mα(Y)` with `mθ(γ - cY)`. A linear gcd gives
coordinates for `α` and `θ = γ - cα`, which are validated against their
canonical algebraic values through `QAdjoin.recoverShift?`, shared with the
common-field presentation. Direct scanning accepts only this fast path. For
the maximum-degree fallback, failed fast recovery is followed by exact trace
pairing in the proved-equal generated field. Substitute the prior generator
coordinates through the recovered `θ`. These coordinate expressions define
`toPrimitive`; evaluation at the corresponding tower element defines
`fromPrimitive`. Verify their composite on a rational basis of the tower and
verify that the tower element representing `γ` zeros its claimed minimal
polynomial before returning. The accepted `γ` is already the canonical
`AlgebraicNumber` stored by `Flattening`.

## Conformance

- *core*: rational tower identity; `ℚ(√2)` arithmetic; the two-level tower
  `ℚ(√2, √3)`; adjoining a root already present; factorization of a polynomial
  with repeated factors; splitting a quadratic and a quartic; flattening both
  one-level and two-level towers; flattening coordinate recovery and round trips.
- Every public operation has typical, edge, and adversarial cases. Adversarial
  cases include a bad first Trager shift, conjugate factor impostors, and a
  reducible absolute polynomial whose selected relative factor is irreducible.
  Factor `X² - 3` in `ℚ(√2, √3)` to ensure a polynomial whose linear factors
  live over the intermediate field `ℚ(√3)` is handled by recursive one-level
  Trager rather than an absolute-norm squarefreeness test.
- *ci*: deterministic fixtures checked independently with cypari2 `nfinit`,
  `nffactor`, and splitting-field operations.
- *local*: taller towers and optional Nemo/Hecke comparisons.

Sage is not an oracle. CI extends the existing single ubuntu job and does not add
a matrix or a new workflow.

### Phase-4 input families

- `tower-coordinate-arithmetic`: bounded-height dense coordinates in checked
  presentations. Multiplication varies the top degree over `ℚ(√2)`;
  inversion and division use `ℚ(3^(1/m), √2)` so the fixed quadratic top
  quotient performs genuine recursive arithmetic in the varying lower field.
- `trager-factorization`: Selmer trinomials over `ℚ(√2)` for the inclusive
  retry/gcd/replay route, plus irreducible Selmer inputs over
  `ℚ(√2, √3)` for genuine recursive relative factorization.
- `adjoin-extend`: fixed-embedding adjoining and identity adjoining, with a
  separate checked rational-presentation family.
- `split-flatten`: repeated quartic splitting, primitive-element flattening,
  recovery/certification adversaries, and completed coordinate maps.

## Complexity and Phase 4 budgets

Let `D = T.dim`, `n = deg f`, and let `H` bound coefficient height.

- Coordinate addition, subtraction, negation, and rational scalar action cost
  `O(D)` bounded-height rational operations. `ofPolyQuot` constructs and walks
  `O(D)` presentation data. Schoolbook multiplication and reduction cost
  `O(D²)` before later fast-arithmetic work.
- Inversion runs the monic one-sided extended gcd of the top-level coordinate
  polynomial against the defining relation over the lower field
  (`DensePoly.xgcdLeftMonic`), recursing into lower-field inversion once per
  normalization. Every remainder is made monic before it divides, so each
  recursive inversion acts on a normalized operand; the unnormalized chain
  re-ran lower-field inversions on height-amplified quotient coefficients.
  On the registered height-two family `ℚ(3^(1/n), √2)` the chain performs a
  constant number of lower-field inversions and products, each `O(n²)`
  coordinate operations at growing limb widths; the registered family model
  is `n² log n`, with the logarithmic factor as the limb-growth proxy, and
  the conservative worst case is `O(D³ log D)` rational operations. Division
  is inversion followed by one `O(D²)` product by the inverse, whose
  coordinate height is that of the inverse.
- A Trager step at `K(α)/K` tries at most
  `choose(deg(mα) * n, 2) + 1` one-level resultants, then recursively factors one
  accepted norm of degree at most `deg(mα) * n` over `K`. The base case performs
  one rational factorization. This recurrence, rather than one absolute-norm
  factorization cost, is the implementation budget.
- `split?` repeats factorization after genuine degree-reducing extensions.
- `flatten?` computes primitive-element eliminants of degree at most `D`, uses
  validated linear-gcd recovery while scanning full-degree candidates, and
  applies exact trace pairing once if the maximum-degree fallback is needed.
  One dense flattening `toPrimitive` application costs `O(D²)` rational
  operations; one `fromPrimitive` application costs `O(D³)` with the current
  Horner/tower-arithmetic path. Applying `fromPrimitive` to all `D` basis
  vectors gives the registered `O(D⁴)` family. One dense `toPrimitive` call
  has bit cost set by the flattening's primitive-basis images, whose heights
  are fixed by the accepted primitive-element shift rather than by the
  dimension, so it has no one-parameter wall model in the dimension and is a
  canonical fixed case below.

The fixed canonical cases for adjoining, identity adjoining, one- and
two-level factorization, checked replay, splitting, flattening, division at
the top rung of the recursive family, and one dense `toPrimitive` call use
zero-grace whole-child ceilings derived from clean reference-host measurements
plus stated margin. These budgets do not replace the contracts above; they are
regression ceilings for operations whose realised phase mixtures admit neither
a tight family model nor a published bound covering the dominant executable
phases, and they make no scaling claim.

Negation has a two-sided declared model on dense bounded-height coordinate arrays at
dimensions 128 through 448. The source-derived linear model covers one public
negation plus structural result hashing; its exactly sized result constructor
does not copy or normalize the coordinate array. `Elem.mk` remains private;
the checked constructor is exposed only as `Internal.ofCoeffs`, and requires a
proof that the supplied array has exactly the tower dimension.

Inversion has a two-sided declared model on the recursive family. Division
and dense `toPrimitive` have fixed registrations only: the inverse's
coordinate height crosses a 64-bit limb boundary inside the measured range,
and the primitive images' heights are input-determined, so neither admits a
one-parameter wall model. The fixed unit-basis registration and the dimension-four arithmetic
registrations are hash anchors, not performance evidence.

Merge-facing conformance remains restricted to tower dimension at most 8 and
input degree at most 4; the degree-24 factorization case is scientific
performance evidence, not a merge-facing conformance fixture.

## External comparators

**PARI/GP nffactor via cypari2** (https://pari.math.u-bordeaux.fr/, driven
through the cypari2 binding, the same binding the conformance oracle uses),
scoped to the `factor?` bench targets. `nffactor(nfinit f,
t)` is the callable PARI unit surface for factoring a polynomial over a
number field, the semantic task of `factor?` at one level. It is wired as a
persistent-subprocess process call (`scripts/oracle/pari_bench_driver.py`,
`Hex/BenchOracle/Pari.lean`) with per-rung fixed Lean/PARI registration
pairs on shared deterministic Selmer trinomial inputs over `ℚ(√2)`, joined
on the sorted factor degree/multiplicity multiset hash (factor coefficients
live in each system's own field presentation and are not a shared
observable; the degree/multiplicity multiset of a complete factorization
is). PARI is a mature optimized C library running over `nfinit`'s absolute
integral-basis presentation with maximal-order machinery, so the gap is
structural; the ratio is recorded for orientation only.

PARI exposes no comparable callable unit for the other surfaces:

- *Tower element arithmetic* (`Elem` add/sub/neg/mul/inv/div/smul): PARI's
  number-field element operations (`nfelt*`) act on absolute integral-basis
  coordinates after `nfinit`, not on relative mixed-radix tower coordinates
  with a fixed embedding; nested `t_POLMOD` towers are not a supported
  arithmetic surface for inversion. There is no callable PARI unit matching
  arithmetic in this representation.
- *Adjoining, splitting, flattening* (`adjoin?`, `split?`, `flatten?`):
  PARI's `nfsplitting`, `polcompositum`, and `rnfequation` return abstract
  defining polynomials up to isomorphism; they do not produce the
  fixed-embedding root selection, coordinate maps, or validated tower level
  that constitute these results, so they compute a different semantic task
  than these units.

## File organisation

```text
HexNumberFieldTower/
  Data.lean           : raw number-tower level data
  RawArithmetic.lean  : runtime-indexed mixed-radix tower arithmetic
  RawEvaluation.lean  : fixed-embedding evaluation for raw coordinates
  Basic.lean          : NumberTower, Elem, Extension, smart constructors
  Arithmetic.lean     : field operations
  Embed.lean          : compiled extension regressions (#guard fixtures; built
                        by the non-public test target, not re-exported)
  Norm.lean           : recursive resultants
  FactorRaw.lean      : raw tower polynomial factorization
  Factor.lean         : Yun and Trager factorization, checked replay
  Split.lean          : root adjoining and splitting fields
  Flatten.lean        : primitive-element conversion
```

`Extension` and `ofPolyQuot` live in `Basic.lean` beside the sealed types
whose invariants they establish; `Embed.lean` retains the compiled
extension regressions exercising them.

## References

- Trager, B. M. *Algebraic factoring and rational function
  integration.* SYMSAC 1976, 219-226.
- Yuan, C.-M. [*Generalized Trager's Factorization Algorithm over Successive
  Extension Fields.*](https://mmrc.amss.cas.cn/xz/MM_Preprints/Vol_25/)
  MM Research Preprints 25 (2006), 240-247.
- van der Hoeven, J.; Lecerf, G. [*Accelerated tower
  arithmetic.*](https://doi.org/10.1016/j.jco.2019.03.002) Journal of
  Complexity 55 (2019), 101402.
- Cohen, H. *A Course in Computational Algebraic Number Theory.* Springer,
  1993.
