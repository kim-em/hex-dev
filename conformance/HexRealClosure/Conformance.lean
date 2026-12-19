/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure

/-!
# HexRealClosure conformance contract

Core conformance checks for `HexRealClosure` over native towers built from the
rational base, the infinitesimal bases `ℚ(ε)`, `ℚ(ε, δ)` and `ℚ(ε, δ, η)`, and the selected
roots `±√2`, `3/2` and `2^(1/4)`. Every expected value is derived by hand from
`√2 ≈ 1.41421`, `2^(1/4) ≈ 1.18921`, `0 < ε < q` for every positive rational
`q`, `0 < δ < e` for every positive `e` in `ℚ(ε)` (and likewise `η` over `ℚ(ε, δ)`),
and the factorizations of the committed polynomials.

- **Oracle:** none (hand-derived expectations); the external real-closure
  oracles are the `real_closure_*` scripts run by `scripts/ci/run_oracles.sh`
  against the other `conformance/HexRealClosure` emitters.
- **Mode:** always
- **Covered operations:**
  - `Context.adjoin` on validated descriptors for `X² - 2` on `(1, 2)` and on
    `(-2, -1)` and for `2X - 3` on `(1, 2)`, with `Extension.pack`,
    `Extension.embed` and `Extension.generator`; `Root.ofSelection` on selected and
    point roots; and adjoining through `Context.roots` over the algebraic context `ℚ(√2)`
    for `Z² - √2`, `Z - √2` and `Z² - 2`
  - `Algebraic.Context.adjoin` with three reduction policies (clean monic,
    unclean, nonmonic), `Algebraic.Element.ofPoly`, structural `=`,
    `Element.equal` and `Element.inv?`
  - the evidence-lookup operations `Algebraic.Element.replayPack`,
    `Algebraic.Element.replaySign` and `Algebraic.Element.replayInverse` (compiled), with
    the record producers `Packing.build?`, `ValueSign.build?` and `Packing.Inverse.build?`
  - `Algebraic.Context.childPackets` on a sign packet from `Context.buildSignPacket`
    over a two-level algebraic tower
  - `BaseContext.Context.infinitesimal`, `Element.infinitesimal` and
    `Element.embed`, at one, two and three levels
  - element `+`, unary and binary `-`, `*`, `⁻¹`, `/`, `Context.sign`,
    `Context.compare`, `Context.equal`
  - `Yun.decompose` and `Yun.check` over `ℚ`, including rejected certificates
  - `Context.roots` (complete roots with multiplicities), up to degree 10
  - `Root.compare` (`lt`, `eq` and `gt`), `Root.signAt`
  - `Context.enlarge?`, `Context.enlarge` and `Context.enlargeWithParameter?` over `ℚ`,
    `ℚ(ε)` and `ℚ(√2)`
  - `Context.transport?` of live frames along `Context.enlarge?`, and
    `Context.enlargeFrame?`, on the empty frame and on populated frames over `ℚ`
    and `ℚ(√2)`
  - `Context.readText`, `Context.readBytes`, `Context.readPolyText` and
    `Context.readPolyBytes` over `ℚ`, `ℚ(ε)` and `ℚ(√2)`
  - `Sample.section` on the three selections above, `Sample.partition` with
    `Partition.sectorBetween?`, and `Sample.family` with `Family.sectorBetween?` and
    `Family.sector?`
- **Covered properties:**
  - `√2 · √2 = 2`, `(√2 + 1)(√2 - 1) = 1`, `√2⁻¹ · 2 = √2`, `(√2 + 1)⁻¹ = √2 - 1`,
    `2 / √2 = √2`, `(√2 + 1) / (√2 - 1) = 3 + 2√2`, `1 / √2 = √2 / 2`
  - `7/5 < √2 < 99/70 < 3/2`; sign, comparison and semantic equality agree
  - each root returned by `Context.roots` is a zero of its input, with the
    signs of the listed probe polynomials at it: the roots of `X² - 2`,
    `X²(X - 1)³`, `(X - 1)²(X + 1)`, `(X - ε)(X - 2ε)` and, over `ℚ(√2)`,
    `Z² - √2`, whose positive root `t` satisfies `t⁴ = 2`, `Z - √2`, whose root is the
    generator, and `Z² - 2`, which splits over the context
  - an adjoined generator `g` is a zero of its defining polynomial, both packed
    and evaluated at `g` by Horner's rule, has the sign of its interval and
    compares equal to the root found by `Context.roots`
  - Yun factors are monic, squarefree and reconstruct the input, with
    multiplicity gaps `1, 2, 4` and, at degree 10, multiplicities `1, 2, 3`
  - `0 < ε < 10⁻⁹`, `ε² < ε`, `1/ε > 10⁹`; `0 < δ < ε³` and `1/δ > 1/ε`;
    `0 < η < δ²`
  - roots are strictly increasing with exact multiplicities
  - an enlargement parameter is positive and below `10⁻⁹` (over `ℚ` and
    `ℚ(√2)`) or below `ε` (over `ℚ(ε)`), and the retained `√2` still squares to `2`
  - each reader reads back a printed value equal to it, or the printed polynomial
  - every enlargement target has exactly one more infinitesimal than its source and
    as many algebraic roots
  - every sample lies in its cell; sector signs of `X² - 2` alternate `+, -, +`
  - transport moves every value and polynomial and every descriptor: each moved value
    is positive and equals the image of the original, each moved polynomial has the
    image coefficients, and each moved descriptor's generator `g` gives `g² - c`,
    `g - 1` and `g - 2` the signs `0, 1, -1`; `Context.transport?` and
    `Context.enlargeFrame?` give the same projected rows, and the empty frame moves to
    the empty frame
  - packing reduces by a monic head: `X³` and `3X² + 2X - 6` have the same stored
    form modulo `(X² - 2)(X - 3)`
  - each evidence-lookup operation returns the native result with a matching record,
    with a non-matching record and with no records
  - every child key decodes with the strict stored-value reader to a nonzero element
    and re-encodes to itself; child keys are distinct and include the head's nonzero
    coefficients
- **Covered edge cases:**
  - every reader reads back the zero value and the zero polynomial, and rejects
    truncated input and data printed in a different context
  - the zero polynomial has the all-roots result; a nonzero constant has no roots
  - inverse of zero, division by zero and negation of zero are zero; `inv?` is
    `none` for the stored zero and for a
    representative of zero (`X² - 2`), and inverting `X - 3`, which shares a factor
    with the head, gives a true inverse
  - the reducible head `(X - 1)(X + 1)` at `1`: `X - 1` is the canonical zero with no
    inverse, and the inverse of `X + 1`, which splits the head locally to `X - 1`, is `1/2`
  - the nonmonic clean heads `2X² - 1` and `1 - 2X²` (negative leading coefficient) at
    `1/√2`: the representative `X³` above the head's degree equals `X/2` semantically but
    not structurally, `X · X = 1/2` and `X⁻¹ = 2X`
  - a representative of zero packs to the canonical zero; semantically equal
    representatives `X` and `X + (X² - 2)` differ structurally
  - Yun on zero, on a nonzero constant and on an input built by cancellation
  - a repeated root (`(X - 1)²` together with `X - 1`) gives one cell boundary
  - reversed and non-adjacent sector requests are rejected; accepted ones lie
    strictly between the requested bounds
  - a root-free input has one sector and no sections
  - a point root equal to a selected root compares equal to it
  - lookup records are keyed by the exact request: a packing record for `X³` does not
    cover `3X² + 2X - 6`, and sign and inverse records for a value do not cover the
    equal value with a different stored key; zero is not covered by another value's
    sign record, has its own, and inverts to zero without an inverse record; a packing
    record with a sign fact for a different key and an inverse record for a zero or
    mismatched operand are rejected
  - `childPackets` rejects malformed input and a packet read at the owner selecting a
    different root
  - `Family.sector?` is `none` for an out-of-range index, including on a root-free input

Covered by sibling modules rather than here, all in this directory: lexical limits,
noncanonical vectors and context reconstruction in `BytesConformance.lean` (checked by
its executable in the oracle step); `Sample.sector` in `LocalSampleTests.lean`;
`Algebraic.Element.compare` in `AlgebraicTests.lean`; the finite live-request API
(`Request.gather?`, `Collection.enlarge?`) in `LiveRequestTests.lean`; `Tower.Split.build?`
and `Split.inclusion` on `(X² - 2)(X² - 3)` at `√2` in `TowerRefinementTests.lean`; the
paper example `(εX² - 1)(εX³ - 1)` in `ExplorationTests.lean`; a root at a bisection
point in `BisectionTests.lean`; a root beyond every dyadic bound candidate in
`IsolationTests.lean`; and agreement of the isolation policies in `RootPolicyTests.lean`.
`RealContext.constant` takes search-progress proofs for a registered provider, which are
proved with the theory library, so it is checked on a validated Liouville provider in
`conformance/HexRealClosureTheory/ConstantConformance.lean`, together with rejection of a
value read under a changed registration. Rejection of a sign table omitting a realized
condition belongs to the BKR replay this library consumes and is checked in
`conformance/HexSignDet/Conformance.lean`.

Not covered here:
- `certify` and `Replay.check` have no declaration yet; they are listed in
  `reports/deferrals/HexRealClosure.md`.
- `Realization.check` has no declaration yet (listed in the same file), so rejecting an
  infinitesimal literal offered as a real witness, or a missing sign constraint, has no
  executable check; its delivered cases `Tower.Sample.Family.cell_signs` and
  `Tower.Sample.Region.sample_correct` are theorems of `HexRealClosureTheory`.
- `Sample.specialize` has no declaration yet (listed in the same file), so incomplete
  parameter transport under specialization to the reals has no executable check.
- Bounded sign attempts on registered expressions, and their divisor guards, are not part
  of this library's API. In `HexOrderedFn`, `OrderedFn.Real.finiteAttempt` requires a
  separated normalized denominator, and the emitter
  `conformance/HexOrderedFn/EmitRealFixtures.lean` checks every divisor on the original
  syntax and uses that result to gate the finite sign attempt on the normalized fraction
  (including the cancelled pole `(X - 2)/(X - 2)` at `2`), cross-checked by
  `scripts/oracle/ordered_fn_real.py`.
- Forged constant evidence has no runtime rejection to check: `RealContext.constant`
  requires the search-progress (termination) proofs as arguments, and readers resolve
  constants through the catalog without accepting serialized progress evidence. A
  provider's approximation laws are caller assumptions, used by the theory library and not
  checked at runtime.
- The archived `tower8.py` registers Z3's `Pi()` and `E()`. Registering both needs `π` and
  `e` to be algebraically independent over `ℚ`, which no library this project depends on
  proves, so that case is unsupported. The Phase-4 tower in
  `bench/HexRealClosure/TowerMeasurements.lean` substitutes `3` and `2` for them and
  records the substitution.

Sizes follow the `core` profile: root isolation and Yun reach degree 10, and towers
reach two algebraic and three infinitesimal levels. The module elaborates in a few
seconds. The oracle-backed emitters in this directory and in `bench/HexRealClosure` use
fixed named cases.
-/

namespace Hex.RealClosure.Conformance

open Hex.RealClosure.Tower

private def registry : BaseContext.Registry := fun _ => none

private def base : Context registry := Context.base (BaseContext.rational registry)

private def x : base.Poly := DensePoly.ofCoeffs #[0, 1]

private def one : base.Poly := DensePoly.C 1

private def two : base.Value := 1 + 1

private def rat (n d : Nat) : base.Value := (NatCast.natCast n : base.Value) / NatCast.natCast d

/-- Each root's multiplicity and the signs of `probes` at it, in root order, or
`none` for the all-roots result. Every table below lists the input last. -/
private def table {parent : Context registry} (roots : Tower.RootSet parent)
    (probes : List (DensePoly parent.Value)) : Option (List (Nat × List Int)) :=
  match roots with
  | .all => none
  | .finite entries => some (entries.map fun e => (e.multiplicity, probes.map e.root.signAt))

/-- The input, the last probe, vanishes at every root, and the multiplicities sum
to its degree. -/
private def vanishes (rows : Option (List (Nat × List Int))) (degree : Nat) : Bool :=
  match rows with
  | some rows => rows.all (·.2.getLast? == some 0) && (rows.map (·.1)).sum == degree
  | none => false

/-- `p` and its first `n - 1` derivatives. -/
private def derivatives {R : Type} [Zero R] [DecidableEq R] [NatCast R] [Mul R]
    (p : DensePoly R) : Nat → List (DensePoly R)
  | 0 => []
  | n + 1 => p :: derivatives (DensePoly.derivative p) n

/-- At each root of multiplicity `m`, the derivatives of `p` of order below `m`
vanish and the derivative of order `m` does not. -/
private def exactMultiplicities {parent : Context registry} (p : parent.Poly)
    (roots : Tower.RootSet parent) : Bool :=
  match roots with
  | .finite entries => entries.all fun e =>
    let signs := (derivatives p (e.multiplicity + 1)).map e.root.signAt
    signs.dropLast.all (· == 0) && signs.getLast? != some 0
  | .all => false

/-- At each root `r`, the sign of every probe `p` from `Root.signAt` is the sign of `p(r)`
computed by Horner's rule in the root's context through `Root.embed`. -/
private def probesAgree {parent : Context registry} (roots : Tower.RootSet parent)
    (probes : List parent.Poly) : Bool :=
  match roots with
  | .finite entries => entries.all fun e => probes.all fun p =>
    e.root.signAt p ==
      e.root.context.sign (p.toArray.foldr (fun c acc => acc * e.root.value + e.root.embed c) 0)
  | .all => false

/-- Consecutive roots are strictly increasing under `Root.compare`. -/
private def increasing {parent : Context registry} (roots : Tower.RootSet parent) : Bool :=
  match roots with
  | .finite entries =>
    (entries.zip entries.tail).all fun pair => pair.1.root.compare pair.2.root == .lt
  | .all => false

/-! ## Roots over `ℚ` -/

private def quadratic : base.Poly := x * x - DensePoly.C two

/-- `-√2 < √2`, each simple; probes `X`, `X - 1`, `X - 2` and the input. -/
private def quadraticProbes : List base.Poly := [x, x - one, x - DensePoly.C two, quadratic]

private def quadraticTable :=
  table (base.roots quadratic) quadraticProbes

/-- info: some [(1, [-1, -1, -1, 0]), (1, [1, 1, -1, 0])] -/
#guard_msgs in #eval quadraticTable

private def powers : base.Poly := x * x * (x - one) * (x - one) * (x - one)

/-- `X²(X - 1)³`: `0` with multiplicity 2 and `1` with multiplicity 3; probes `X`,
`X - 1` and the input. -/
private def powersProbes : List base.Poly := [x, x - one, powers]

private def powersTable := table (base.roots powers) powersProbes

/-- info: some [(2, [0, -1, 0]), (3, [1, 0, 0])] -/
#guard_msgs in #eval powersTable

private def mixed : base.Poly := (x - one) * (x - one) * (x + one)

/-- `(X - 1)²(X + 1)`: `-1` simple and `1` double; probes `X + 1`, `X - 1` and the input. -/
private def mixedProbes : List base.Poly := [x + one, x - one, mixed]

private def mixedTable := table (base.roots mixed) mixedProbes

/-- info: some [(1, [0, -1, 0]), (2, [1, 0, 0])] -/
#guard_msgs in #eval mixedTable

/-- The constant `5` has no roots and zero has the all-roots result. -/
private def degenerateTables := (table (base.roots (DensePoly.C (rat 5 1))) [x],
  table (base.roots (0 : base.Poly)) [x])

/-- info: (some [], none) -/
#guard_msgs in #eval degenerateTables

/-- The degree-10 product `X(X - 1)³(X + 1)²(X² - 2)(X² - 3)`, over any polynomial
ring; it is the input of both the root and the Yun cases. -/
private def tenthOf {P : Type} [Add P] [Sub P] [Mul P] (x one two three : P) : P :=
  x * (x - one) * (x - one) * (x - one) * (x + one) * (x + one) * (x * x - two) * (x * x - three)

private def tenth : base.Poly := tenthOf x one (DensePoly.C two) (DensePoly.C (rat 3 1))

/-- `-√3 < -√2 < -1 < 0 < 1 < √2 < √3` with multiplicities `1, 1, 2, 1, 3, 1, 1`;
probes `X`, `X² - 2` and the input. -/
private def tenthProbes : List base.Poly := [x, quadratic, tenth]

private def tenthTable := table (base.roots tenth) tenthProbes

/-- info: some [(1, [-1, 1, 0]), (1, [-1, 0, 0]), (2, [-1, -1, 0]), (1, [0, -1, 0]),
  (3, [1, -1, 0]), (1, [1, 0, 0]), (1, [1, 1, 0])] -/
#guard_msgs (whitespace := lax) in #eval tenthTable

/-- `Root.compare` on consecutive roots of the degree-10 input, then on its last
and first root, and on the first root with itself. -/
private def tenthOrder : Option (List Ordering) :=
  match base.roots tenth with
  | .finite entries@(first :: rest) =>
    let ends := match entries.getLast? with
      | some last => [last.root.compare first.root, first.root.compare first.root]
      | none => []
    some ((entries.zip rest).map (fun pair => pair.1.root.compare pair.2.root) ++ ends)
  | _ => none

/-- info: some [Ordering.lt, Ordering.lt, Ordering.lt, Ordering.lt, Ordering.lt, Ordering.lt,
  Ordering.gt, Ordering.eq] -/
#guard_msgs (whitespace := lax) in #eval tenthOrder

private def baseRootProperties :=
  vanishes quadraticTable 2 && vanishes powersTable 5 && vanishes mixedTable 3 &&
    vanishes tenthTable 10 && increasing (base.roots quadratic) &&
    increasing (base.roots powers) && increasing (base.roots mixed) &&
    increasing (base.roots tenth) && exactMultiplicities quadratic (base.roots quadratic) &&
    exactMultiplicities powers (base.roots powers) &&
    exactMultiplicities mixed (base.roots mixed) &&
    exactMultiplicities tenth (base.roots tenth) &&
    probesAgree (base.roots quadratic) quadraticProbes &&
    probesAgree (base.roots powers) powersProbes && probesAgree (base.roots mixed) mixedProbes &&
    probesAgree (base.roots tenth) tenthProbes

#guard baseRootProperties

/-! ## Yun decomposition over `ℚ` -/

private def q : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

private def yunEntries (f : DensePoly Rat) : Option (Rat × Array (Array Rat × Nat)) :=
  match Yun.decompose (K := Rat) f with
  | .zero => none
  | .factors u entries => some (u, entries.map fun entry => (entry.1.toArray, entry.2))

/-- `3X(X - 1)²(X + 2)⁴`, with the multiplicity gap at 3. -/
private def gapped : DensePoly Rat :=
  DensePoly.C 3 * q * (q - 1) ^ 2 * (q + DensePoly.C 2) ^ 4

/-- Yun inputs: the gapped input; `X(X - 1)³(X + 1)²(X² - 2)(X² - 3)` of degree 10,
whose squarefree part of multiplicity one is `X⁵ - 5X³ + 6X`; zero; the constant
`-5/2`; and `X² - X² + 2X - 1 = 2(X - 1/2)`, built by cancellation. -/
private def yunInputs : List (DensePoly Rat) :=
  [gapped, tenthOf q 1 (DensePoly.C 2) (DensePoly.C 3), 0,
    DensePoly.C (-5 / 2), q * q - q * q + DensePoly.C 2 * q - 1]

private def yunTable := yunInputs.map yunEntries

/-- info: [some (3, #[(#[0, 1], 1), (#[-1, 1], 2), (#[2, 1], 4)]),
  some (1, #[(#[0, 6, 0, -5, 0, 1], 1), (#[1, 1], 2), (#[-1, 1], 3)]), none, some (-5 / 2, #[]),
  some (2, #[(#[-1 / 2, 1], 1)])] -/
#guard_msgs (whitespace := lax) in #eval yunTable

/-- `Yun.check` accepts the decomposition of every input. -/
private def yunChecks := yunInputs.all fun f => Yun.check f (Yun.decompose f)

#guard yunChecks

/-- `(X - 1)²`. -/
private def doubleOne : DensePoly Rat := (q - 1) * (q - 1)

/-- `Yun.check` rejects four certificates. For the gapped input: `X` and `X - 1`
exchanged between multiplicities `1` and `2`, which keeps the degree, monicity,
squarefreeness and coprimality but not the product; the zero result; and an
unsorted factor list. For `(X - 1)²`: the factor `(X - 1)²` itself, which
reconstructs the input but is not squarefree. -/
private def yunRejects : List Bool :=
  [Yun.check gapped (.factors 3 #[(q - 1, 1), (q, 2), (q + DensePoly.C 2, 4)]),
    Yun.check gapped .zero,
    Yun.check gapped (.factors 3 #[(q - 1, 2), (q, 1), (q + DensePoly.C 2, 4)]),
    Yun.check doubleOne (.factors 1 #[(doubleOne, 1)])]

#guard yunRejects == [false, false, false, false]

/-! ## Selected roots and `Context.adjoin` -/

private def descriptor (head : base.Poly) (lower upper : base.Value) :=
  SignDet.Descriptor.validate base.sign base.signature
    { context := base.signature, head := head,
      lower := .finite lower, upper := .finite upper, indices := [], signs := [] }

private def linear : base.Poly := DensePoly.C two * x - DensePoly.C (rat 3 1)

/-- The selections, each with its head, isolating interval and the index of the
selected root in `Context.roots` of the head: `√2` on `(1, 2)`, `-√2` on `(-2, -1)`
and the root `3/2` of `2X - 3` on `(1, 2)`. -/
private def selections : List (base.Poly × base.Value × base.Value × Nat) :=
  [(quadratic, 1, two, 1), (quadratic, -two, -1, 0), (linear, 1, two, 0)]

/-- After `Context.adjoin`, with generator `g`: the signs of the packed head, of
the head evaluated at `g` by Horner's rule through `Extension.embed`, of `g`, of
`g - 3/2` and of the packed `X - 1`. Then, for the root found by `Context.roots`,
its `Root.compare` with the selection, and whether its value and `g` give the same
signs to `X`, `X - 3/2` and `X - 1`. -/
private def selectionRow (selection : base.Poly × base.Value × base.Value × Nat) :
    Option (List Int × Option (Ordering × Bool)) :=
  let (head, lower, upper, index) := selection
  (descriptor head lower upper).map fun d =>
    let e := base.adjoin d
    let c := e.context
    let g := e.generator
    let value := head.toArray.foldr (fun coeff acc => acc * g + e.embed coeff) 0
    let found := match base.roots head with
      | .finite entries =>
        entries[index]?.map fun entry =>
          (entry.root.compare (Root.ofSelection base (.selected d)),
            [x, x - DensePoly.C (rat 3 2), x - one].map entry.root.signAt ==
              [c.sign g, c.sign (g - e.embed (rat 3 2)), c.sign (g - 1)])
      | .all => none
    ([c.sign (e.pack head), c.sign value, c.sign g, c.sign (g - e.embed (rat 3 2)),
      c.sign (e.pack (x - one))], found)

private def selectionTable := selections.map selectionRow

/-- The descriptor of the selection at `index`. -/
private def selected? (index : Nat) :=
  selections[index]?.bind fun (head, lower, upper, _) => descriptor head lower upper

/-- info: [some ([0, 0, 1, -1, 1], some (Ordering.eq, true)),
  some ([0, 0, -1, -1, -1], some (Ordering.eq, true)),
  some ([0, 0, 1, 0, 1], some (Ordering.eq, true))] -/
#guard_msgs (whitespace := lax) in #eval selectionTable

/-- Every generator has the sign of both ends of its isolating interval. -/
private def selectionInvariants := (selections.zip selectionTable).all fun
  | ((_, lower, upper, _), some (signs, _)) =>
    signs[2]? == some (base.sign lower) && base.sign lower == base.sign upper
  | (_, none) => false

#guard selectionInvariants

/-- Point roots from `Root.ofSelection` on `.point`: the point `3/2` compares equal to the
selected root `3/2` of `2X - 3`, in both orders, and above the selected `√2`; the points
`0 < 3/2` compare in order and each equals itself. At `3/2` the signs of `X - 3/2`,
`X² - 2` and `X` are `0, 1, 1`; at `0` they are `-1, -1, 0`. -/
private def pointChecks : Option (List Ordering × List Int) :=
  let pointHalf := Root.ofSelection base (.point (rat 3 2))
  let pointZero := Root.ofSelection base (.point 0)
  let probes := [x - DensePoly.C (rat 3 2), quadratic, x]
  match selected? 2, selected? 0 with
  | some h, some r =>
    let selectedHalf := Root.ofSelection base (.selected h)
    let selectedSqrt := Root.ofSelection base (.selected r)
    some ([pointHalf.compare selectedHalf, selectedHalf.compare pointHalf,
        pointHalf.compare selectedSqrt, pointZero.compare pointHalf,
        pointHalf.compare pointZero, pointHalf.compare pointHalf, pointZero.compare pointZero],
      probes.map pointHalf.signAt ++ probes.map pointZero.signAt)
  | _, _ => none

/-- info: some ([Ordering.eq, Ordering.eq, Ordering.gt, Ordering.lt, Ordering.gt, Ordering.eq,
   Ordering.eq],
  [0, 1, 1, -1, -1, 0]) -/
#guard_msgs (whitespace := lax) in #eval pointChecks

/-- The first selection, `√2`, adjoined to `ℚ`. -/
private def sqrt2? : Option (Tower.Root base) :=
  (selected? 0).map fun d => Root.ofSelection base (.selected d)

/-! ## Arithmetic in `ℚ(√2)` -/

/-- Signs at `s = √2` of `s² - 2`, `s`, `-s`, `s - s`, `s - 3/2`, `s - 7/5`, `s - 99/70`,
`-(s - 3/2)` and `-(s²)`. -/
private def sqrtSigns (r : Tower.Root base) : List Int :=
  let field := r.context
  let s := r.value
  let lift := r.embed
  [field.sign (s * s - lift two), field.sign s, field.sign (-s), field.sign (s - s),
    field.sign (s - lift (rat 3 2)), field.sign (s - lift (rat 7 5)),
    field.sign (s - lift (rat 99 70)), field.sign (-(s - lift (rat 3 2))), field.sign (-(s * s))]

private def sqrtSignsAt := sqrt2?.map sqrtSigns

/-- info: some [0, 1, -1, 0, -1, 1, -1, 1, -1] -/
#guard_msgs in #eval sqrtSignsAt

/-- Semantic equalities `s² = 2`, `(s + 1)(s - 1) = 1`, `s⁻¹ · 2 = s`,
`(s + 1)⁻¹ = s - 1`, `2 / s = s`, `(s + 1) / (s - 1) = 3 + 2s`, `1 / s = s / 2`,
`0⁻¹ = 0`, `s / 0 = 0`, `0 / s = 0`, `-(s - s) = 0`, `-0 = 0`, and the false
`s = 99/70`. -/
private def sqrtEqualities (r : Tower.Root base) : List Bool :=
  let field := r.context
  let s := r.value
  let lift := r.embed
  [field.equal (s * s) (lift two), field.equal ((s + 1) * (s - 1)) 1,
    field.equal (s⁻¹ * lift two) s, field.equal (s + 1)⁻¹ (s - 1),
    field.equal (lift two / s) s, field.equal ((s + 1) / (s - 1)) (lift (rat 3 1) + lift two * s),
    field.equal (1 / s) (s / lift two), field.equal (0 : field.Value)⁻¹ 0,
    field.equal (s / 0) 0, field.equal (0 / s) 0, field.equal (-(s - s)) 0,
    field.equal (-(0 : field.Value)) 0, field.equal s (lift (rat 99 70))]

private def sqrtEqualitiesAt := sqrt2?.map sqrtEqualities

#guard sqrtEqualitiesAt ==
  some [true, true, true, true, true, true, true, true, true, true, true, true, false]

/-- Comparisons `s` with `3/2` and `s²` with `2`. -/
private def sqrtOrder (r : Tower.Root base) : List Ordering :=
  let field := r.context
  let s := r.value
  let lift := r.embed
  [field.compare s (lift (rat 3 2)), field.compare (s * s) (lift two)]

private def sqrtOrderAt := sqrt2?.map sqrtOrder

/-- info: some [Ordering.lt, Ordering.eq] -/
#guard_msgs in #eval sqrtOrderAt

/-- The chain `7/5 < √2 < 99/70 < 3/2`, by `Context.compare`. -/
private def sqrtChain := sqrt2?.map fun r =>
  let field := r.context
  let lift := r.embed
  field.compare (lift (rat 7 5)) r.value == .lt &&
    field.compare r.value (lift (rat 99 70)) == .lt &&
    field.compare (lift (rat 99 70)) (lift (rat 3 2)) == .lt

#guard sqrtChain == some true

/-- On each pair `(x, y)`, `Context.compare x y` is `lt`, `eq` or `gt` exactly when
`Context.sign (x - y)` is `-1`, `0` or `1`, and `eq` exactly when `Context.equal x y`.
The pairs are `s` with `3/2`, `7/5`, `99/70` and itself, `s²` with `2`, `s⁻¹` with
`s / 2`, and `0` with `s - s`. -/
private def sqrtAgreement (r : Tower.Root base) : Bool :=
  let field := r.context
  let s := r.value
  let lift := r.embed
  let pairs := [(s, lift (rat 3 2)), (s, lift (rat 7 5)), (s, lift (rat 99 70)), (s, s),
    (s * s, lift two), (s⁻¹, s / lift two), (0, s - s)]
  pairs.all fun (x, y) =>
    let ordering := field.compare x y
    let sign := field.sign (x - y)
    (ordering == .lt) == (sign == -1) && (ordering == .eq) == (sign == 0) &&
      (ordering == .gt) == (sign == 1) && (ordering == .eq) == field.equal x y

private def sqrtAgreementAt := sqrt2?.map sqrtAgreement

#guard sqrtAgreementAt == some true

/-- The variable `Z` over a context. -/
private def zOf (field : Context registry) : field.Poly := DensePoly.ofCoeffs #[0, 1]

/-- `Z² - √2` over `ℚ(√2)`. -/
private def fourthHead (r : Tower.Root base) : r.context.Poly :=
  zOf r.context * zOf r.context - DensePoly.C r.value

/-- Over `ℚ(√2)`, the roots of `Z² - √2` are `-t < t`, each simple; probes `Z`,
`Z - √2` and the input. -/
private def fourthProbes (r : Tower.Root base) : List r.context.Poly :=
  [zOf r.context, zOf r.context - DensePoly.C r.value, fourthHead r]

private def fourthRootTable (r : Tower.Root base) :=
  table (r.context.roots (fourthHead r)) (fourthProbes r)

private def fourthRootTableAt := sqrt2?.map fourthRootTable

/-- info: some (some [(1, [-1, -1, 0]), (1, [1, -1, 0])]) -/
#guard_msgs in #eval fourthRootTableAt

private def fourthRootProperties := sqrt2?.map fun r =>
  vanishes (fourthRootTable r) 2 && increasing (r.context.roots (fourthHead r)) &&
    exactMultiplicities (fourthHead r) (r.context.roots (fourthHead r)) &&
    probesAgree (r.context.roots (fourthHead r)) (fourthProbes r)

#guard fourthRootProperties == some true

/-- Two more inputs over `ℚ(√2)`: the linear `Z - √2`, whose root is the generator, and
`Z² - 2`, which splits over the context with roots `-√2 < √2`. -/
private def splitHeads (r : Tower.Root base) : List r.context.Poly :=
  [zOf r.context - DensePoly.C r.value,
    zOf r.context * zOf r.context - DensePoly.C (r.embed two)]

/-- The probes `Z`, `Z - √2` and the input. -/
private def splitProbes (r : Tower.Root base) (p : r.context.Poly) : List r.context.Poly :=
  [zOf r.context, zOf r.context - DensePoly.C r.value, p]

private def splitTable (r : Tower.Root base) :=
  (splitHeads r).map fun p => table (r.context.roots p) (splitProbes r p)

private def splitTableAt := sqrt2?.map splitTable

/-- info: some [some [(1, [1, 0, 0])], some [(1, [-1, -1, 0]), (1, [1, 0, 0])]] -/
#guard_msgs in #eval splitTableAt

private def splitProperties := sqrt2?.map fun r =>
  ((splitHeads r).zip [1, 2]).all fun (p, degree) =>
    vanishes (table (r.context.roots p) (splitProbes r p)) degree &&
      increasing (r.context.roots p) && exactMultiplicities p (r.context.roots p) &&
      probesAgree (r.context.roots p) (splitProbes r p)

#guard splitProperties == some true

/-- The positive root `t` of `Z² - √2` satisfies `t⁴ = 1 + 1` in its own context. -/
private def fourthPower (r : Tower.Root base) : Bool :=
  match r.context.roots (fourthHead r) with
  | .finite [_, positive] =>
    let t := positive.root.value
    positive.root.context.equal (t * t * t * t) (1 + 1)
  | _ => false

private def fourthPowerAt := sqrt2?.map fourthPower

#guard fourthPowerAt == some true

/-! ## Algebraic elements -/

private def a : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

/-- The reducible monic head `(X² - 2)(X - 3) = X³ - 3X² - 2X + 6`, selecting `√2` on `(1, 2)`. -/
private def cubicHead : DensePoly Rat := (a * a - DensePoly.C 2) * (a - DensePoly.C 3)

/-- `Algebraic.Context.adjoin` of the root of `head` on `(lower, upper)`, with the
coefficient predicate `clean`. -/
private def adjoinOn (head : DensePoly Rat) (lower upper : Rat) (clean : Rat → Bool) :
    Option (Algebraic.Context Rat Nat Sturm.orderSign 7) :=
  (SignDet.Descriptor.validate Sturm.orderSign 7
    { context := 7, head := head, lower := .finite lower, upper := .finite upper,
      indices := [], signs := [] }).map fun root => Algebraic.Context.adjoin root clean

/-- Three reduction policies at `√2` on `(1, 2)`: the clean monic head
`(X² - 2)(X - 3)`; the same head with every coefficient treated as unclean; and the
nonmonic head `2X² - 4`. -/
private def policies : List (DensePoly Rat × (Rat → Bool)) :=
  [(cubicHead, fun c => c.den == 1), (cubicHead, fun _ => false),
    (DensePoly.C 2 * a * a - DensePoly.C 4, fun c => c.den == 1)]

/-- The first policy: `√2` on `(1, 2)` with the clean monic head `(X² - 2)(X - 3)`. -/
private def algebraic? : Option (Algebraic.Context Rat Nat Sturm.orderSign 7) :=
  policies.head?.bind fun (head, clean) => adjoinOn head 1 2 clean

/-- Canonical zero, structural equality of stored forms and `inv?`, under the first policy:
- `X` is not the canonical zero;
- `X` and `X + (X² - 2)` are structurally different but semantically equal, and
  `X` is not equal to `1`;
- `inv?` is `none` exactly at zero: at the representative `X² - 2` of zero and the
  stored zero, but not at `X`.
Reduction by the head and the inverse of `X - 3` are in `policyTable`. -/
private def elementChecks (context : Algebraic.Context Rat Nat Sturm.orderSign 7) : List Bool :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let shifted := e (a + (a * a - DensePoly.C 2))
  [decide (e a = 0), decide (e a = shifted), (e a).equal shifted, (e a).equal 1,
    (e (a * a - DensePoly.C 2)).inv?.isNone, (0 : Algebraic.Element context).inv?.isNone,
    (e a).inv?.isSome]

private def elementChecksAt := algebraic?.map elementChecks

#guard elementChecksAt == some [false, false, true, false, true, true, true]

/-- `Algebraic.Context.adjoin` under each of the `policies`. Only the first reduces
stored forms. Each row records that `X² - 2` packs to the canonical zero, whether `X³`
and `3X² + 2X - 6` have equal stored forms, that they are semantically equal, and that
`(X - 3) · (X - 3)⁻¹ = 1`. -/
private def policyRow (policy : DensePoly Rat × (Rat → Bool)) : Option (List Bool) :=
  (adjoinOn policy.1 1 2 policy.2).map fun context =>
    let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
    let cube := e (a * a * a)
    let reduced := e (DensePoly.C 3 * a * a + DensePoly.C 2 * a - DensePoly.C 6)
    let b := e (a - DensePoly.C 3)
    [decide (e (a * a - DensePoly.C 2) = 0), decide (cube = reduced), cube.equal reduced,
      (b.inv?.map fun i => (b * i).equal 1) == some true]

private def policyTable := policies.map policyRow

#guard policyTable ==
  [some [true, true, true, true], some [true, false, true, true], some [true, false, true, true]]

/-- The reducible head `(X - 1)(X + 1) = X² - 1`, selecting `1` on `(0, 2)`. The row
records that `X - 1` is the canonical zero, has sign `0` and no inverse from `inv?`;
that `X + 1`, which shares the factor `X + 1` with the head and is `2` at the root,
has sign `1`; that the local gcd of the head with `X + 1` is `X + 1`, with
complementary factor `X - 1`; and that `inv?` returns its inverse, which equals `1/2`
and gives `(X + 1) · (X + 1)⁻¹ = 1`. -/
private def unitRow : Option (List Bool) :=
  (adjoinOn ((a - DensePoly.C 1) * (a + DensePoly.C 1)) 0 2 fun c => c.den == 1).map
    fun context =>
    let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
    let lower := e (a - DensePoly.C 1)
    let upper := e (a + DensePoly.C 1)
    [decide (lower = 0), lower.sign == 0, lower.inv?.isNone, upper.sign == 1,
      decide (upper.inverseFactor = (a + DensePoly.C 1, a - DensePoly.C 1)),
      (upper.inv?.map fun i => i.equal (e (DensePoly.C (1 / 2)))) == some true,
      (upper.inv?.map fun i => (upper * i).equal 1) == some true]

#guard unitRow == some [true, true, true, true, true, true, true]

/-- The nonmonic clean heads `2X² - 1` and `1 - 2X²`, selecting `1/√2` on `(0, 1)`. Each
row records that the representative `X³`, above the head's degree, is semantically
equal to `X/2` but stored differently (a nonmonic head does not reduce stored forms);
that `X · X = 1/2`; that `X⁻¹ = 2X`; and that `X` is positive and below `3/4`. -/
private def nonmonicRow (head : DensePoly Rat) : Option (List Bool) :=
  (adjoinOn head 0 1 fun c => c.den == 1).map fun context =>
    let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
    let cube := e (a * a * a)
    let half := e (DensePoly.C (1 / 2) * a)
    [cube.equal half, decide (cube = half), (e a * e a).equal (e (DensePoly.C (1 / 2))),
      ((e a).inv?.map fun i => i.equal (e (DensePoly.C 2 * a))) == some true,
      (e a).sign == 1, (e a).compare (e (DensePoly.C (3 / 4))) == .lt]

#guard [DensePoly.C 2 * a * a - DensePoly.C 1, DensePoly.C 1 - DensePoly.C 2 * a * a].map
    nonmonicRow == [some [true, false, true, true, true, true],
      some [true, false, true, true, true, true]]

/-! ## Evidence-lookup operations

`Element.replayPack`, `Element.replaySign` and `Element.replayInverse` read supplied
records keyed by the exact original request, and fall back to the native result when
no record matches. The separate `find` calls establish which requests hit and miss a
record; the compiled replay calls establish that each result agrees with the native
operation. Together they do not distinguish a replay that always calls the native
operation; the opaque missing-record branch is a kernel-evaluation boundary not
exercised here. In the clean monic context
above, `X³` and `3X² + 2X - 6` have the
same reduced key but are different requests; `X` and `X + (X² - 2)` are equal values
with different stored keys. -/

private abbrev Clean := Algebraic.Context Rat Nat Sturm.orderSign 7

/-- The native sign fact for the reduced key of `p`. -/
private def factFor {context : Clean} (p : DensePoly Rat) : Algebraic.SignFact context :=
  ⟨context.reduce p, context.signPoly (context.reduce p), rfl⟩

/-- The checked packing record for the original request `p`. -/
private def packingFor {context : Clean} (p : DensePoly Rat) :
    Option (Algebraic.Packing context) :=
  Algebraic.Packing.build? context.reduce rfl [factFor p] p

/-- A record for `X³` is found for `X³` and not for `3X² + 2X - 6`; `replayPack` returns
the native packing with the record, without a matching record, and with no records. -/
private def packChecks (context : Clean) : Option (List Bool) :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let cube := a * a * a
  let reduced := DensePoly.C 3 * a * a + DensePoly.C 2 * a - DensePoly.C 6
  (packingFor (context := context) cube).map fun entry =>
    [(Algebraic.Packing.find [entry] cube).isSome,
      (Algebraic.Packing.find [entry] reduced).isNone,
      decide (Algebraic.Element.replayPack [entry] cube = e cube),
      decide (Algebraic.Element.replayPack [entry] reduced = e reduced),
      decide (Algebraic.Element.replayPack [] cube = e cube)]

#guard algebraic?.bind packChecks == some [true, true, true, true, true]

/-- `Packing.build?` records `X³` with cached sign `1` and `X² - 2` with cached sign `0`
(it packs to the canonical zero), and rejects `X³` when the supplied sign fact is for a
different key. -/
private def packingBuilds (context : Clean) : List (Option Int) :=
  let cube := a * a * a
  [(packingFor (context := context) cube).map (·.sign),
    (packingFor (context := context) (a * a - DensePoly.C 2)).map (·.sign),
    (Algebraic.Packing.build? context.reduce rfl [factFor (context := context) a] cube).map
      (·.sign)]

private def packingBuildsAt := algebraic?.map packingBuilds

/-- info: some [some 1, some 0, none] -/
#guard_msgs in #eval packingBuildsAt

/-- A sign record for `√2` gives `sign √2 = 1` and is found only for that stored key:
not for the equal value `X + (X² - 2)`, not for `√2 - 3` and not for zero. Without a
matching record, `replaySign` returns the native sign: `1` for `X + (X² - 2)`, `-1` for
`√2 - 3` and `0` for zero. -/
private def signChecks (context : Clean) : Option (List Bool × List Int) :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let root := e a
  let shifted := e (a + (a * a - DensePoly.C 2))
  let below := e (a - DensePoly.C 3)
  match Algebraic.ValueSign.build? root with
  | .error _ => none
  | .ok record =>
    some ([(Algebraic.ValueSign.find [record] root).isSome,
        (Algebraic.ValueSign.find [record] shifted).isNone,
        (Algebraic.ValueSign.find [record] below).isNone,
        (Algebraic.ValueSign.find [record] (0 : Algebraic.Element context)).isNone],
      [Algebraic.Element.replaySign [record] root, Algebraic.Element.replaySign [record] shifted,
        Algebraic.Element.replaySign [record] below,
        Algebraic.Element.replaySign [] (0 : Algebraic.Element context)])

private def signChecksAt := algebraic?.bind signChecks

#guard signChecksAt.map (·.1) == some [true, true, true, true]

/-- `replaySign` agrees with the native `Element.sign` on the record hit, the misses and
the empty record list. -/
private def signAgreement (context : Clean) : Bool :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let values := [e a, e (a + (a * a - DensePoly.C 2)), e (a - DensePoly.C 3), 0]
  match Algebraic.ValueSign.build? (e a) with
  | .ok record => values.all fun v =>
    Algebraic.Element.replaySign [record] v == v.sign && Algebraic.Element.replaySign [] v == v.sign
  | .error _ => false

#guard algebraic?.map signAgreement == some true

/-- info: some [1, 1, -1, 0] -/
#guard_msgs in #eval signChecksAt.map (·.2)

/-- `ValueSign.build?` records `√2`, `√2 - 3` and zero with signs `1`, `-1` and `0`; the
record for zero is found for zero. -/
private def signBuilds (context : Clean) : List (Option Int) × Bool :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let zero : Algebraic.Element context := 0
  ([e a, e (a - DensePoly.C 3), zero].map fun v =>
      (Algebraic.ValueSign.build? v).toOption.map (·.value.sign),
    match Algebraic.ValueSign.build? zero with
    | .ok record => (Algebraic.ValueSign.find [record] zero).isSome
    | .error _ => false)

private def signBuildsAt := algebraic?.map signBuilds

/-- info: some ([some 1, some (-1), some 0], true) -/
#guard_msgs in #eval signBuildsAt

/-- An inverse record for `b = √2 - 3`: `replayInverse` returns `b⁻¹`, with
`b · b⁻¹ = 1`; it is found for `b` and not for the equal value `b + (X² - 2)`, which
still inverts natively; zero inverts to zero; and with no records the result is native. -/
private def inverseChecks (context : Clean) : Option (List Bool) :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let b := e (a - DensePoly.C 3)
  let shifted := e (a - DensePoly.C 3 + (a * a - DensePoly.C 2))
  (packingFor (context := context) b.inverseCandidate).bind fun entry =>
    match Algebraic.Packing.Inverse.build? b entry with
    | .error _ => none
    | .ok inverse =>
      let fact : Algebraic.InverseFact context := ⟨entry, inverse⟩
      let replay := Algebraic.Element.replayInverse [fact]
      some [decide (replay.inv b = b⁻¹), (replay.inv b * b).equal 1,
        (Algebraic.InverseFact.find [fact] b).isSome,
        (Algebraic.InverseFact.find [fact] shifted).isNone,
        decide (replay.inv shifted = shifted⁻¹),
        decide (replay.inv (0 : Algebraic.Element context) = 0),
        decide ((Algebraic.Element.replayInverse []).inv b = b⁻¹)]

#guard algebraic?.bind inverseChecks == some [true, true, true, true, true, true, true]

/-- `Packing.Inverse.build?` accepts `√2 - 3` and `√2` with the packing of their own
inverse candidates, and rejects `√2` and zero with the packing of the inverse candidate
of `√2 - 3`. -/
private def inverseBuilds (context : Clean) : Option (List Bool) :=
  let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
  let b := e (a - DensePoly.C 3)
  let root := e a
  let ok {entry : Algebraic.Packing context} (argument : Algebraic.Element context) :=
    (Algebraic.Packing.Inverse.build? argument entry).toOption.isSome
  match packingFor (context := context) b.inverseCandidate,
      packingFor (context := context) root.inverseCandidate with
  | some forB, some forRoot =>
    some [ok (entry := forB) b, ok (entry := forRoot) root, ok (entry := forB) root,
      ok (entry := forB) 0]
  | _, _ => none

#guard algebraic?.bind inverseBuilds == some [true, true, false, false]

/-! ## Child coefficient keys

Over the clean context for `√2`, `Z² - √2` on `(1, 2)` selects `t = 2^(1/4)` and on
`(-2, -1)` selects `-t`. `Context.childPackets` reads the sign packet for `Z - 1` at `t`.
The checks below require its keys to be distinct, nonzero and to round-trip through the
strict stored-value codec `[polynomial, sign]`, and to include the head keys `-√2` and
`1`; the full key set is not asserted. -/

/-- `Z² - √2` over the clean `√2` context, selecting the root in `(lower, upper)`. -/
private def fourthOwner (context : Clean) (lower upper : Rat) :
    Option (Algebraic.Context (Algebraic.Element context) Nat Algebraic.Element.sign 8) :=
  let z : DensePoly (Algebraic.Element context) := DensePoly.ofCoeffs #[0, 1]
  let head := z * z - DensePoly.C (Algebraic.Element.ofPoly a)
  (SignDet.Descriptor.validate Algebraic.Element.sign 8
    { context := 8, head := head, lower := .finite (Algebraic.Element.ofPoly (DensePoly.C lower)),
      upper := .finite (Algebraic.Element.ofPoly (DensePoly.C upper)),
      indices := [], signs := [] }).map fun root => Algebraic.Context.adjoin root fun _ => false

/-- Each child decodes with the strict stored-value reader to a nonzero element and
re-encodes to itself, the children are distinct, and they include both nonzero
coefficients of the head, `-√2` and `1`. The full key set depends on the evidence graph
and is not asserted. -/
private def childrenValid (context : Clean) (children : SignDet.Codec.Json) : Bool :=
  match children.getArr? with
  | .ok items =>
    let reader := Algebraic.Element.codec (context := context) SignDet.ValueCodec.rat
    items.contains (reader.encode (Algebraic.Element.ofPoly (-a))) &&
      items.contains (reader.encode 1) &&
      items.toList.eraseDups.length == items.size &&
      items.all fun item => match reader.decode item with
        | .ok value => value.sign != 0 && reader.encode value == item
        | .error _ => false
  | .error _ => false

/-- `Context.buildSignPacket` claims the signs `1`, `-1` and `0` for `Z - 1`, `Z - 2` and
`Z² - √2` at `t`. Children of the packet for `Z - 1`: valid at `t`; rejected for
malformed input and for the packet read at the owner selecting `-t`. -/
private def childChecks (context : Clean) : Option (List Int × List Bool) := do
  let owner ← fourthOwner context 1 2
  let other ← fourthOwner context (-2) (-1)
  let z : DensePoly (Algebraic.Element context) := DensePoly.ofCoeffs #[0, 1]
  let build (q : DensePoly (Algebraic.Element context)) :=
    owner.buildSignPacket (Algebraic.Element.codec SignDet.ValueCodec.rat)
      SignDet.ValueCodec.nat q
  let .ok (first, packet) := build (z - DensePoly.C 1) | none
  let others := [z - DensePoly.C 2, z * z - DensePoly.C (Algebraic.Element.ofPoly a)].filterMap
    fun q => (build q).toOption.map (·.1)
  let claimed := first :: others
  let read (o : Algebraic.Context (Algebraic.Element context) Nat Algebraic.Element.sign 8)
      (j : SignDet.Codec.Json) :=
    Algebraic.Context.childPackets o SignDet.ValueCodec.rat SignDet.ValueCodec.nat j
  some (claimed, [match read owner packet with
      | .ok children => childrenValid context children
      | .error _ => false,
    (read owner (SignDet.Codec.Json.arr #[])).toOption.isNone,
    (read other packet).toOption.isNone])

private def childChecksAt := algebraic?.bind childChecks

/-- info: some [1, -1, 0] -/
#guard_msgs in #eval childChecksAt.map (·.1)

#guard childChecksAt.map (·.2) == some [true, true, true]

/-! ## Infinitesimal bases -/

private def small : Context registry :=
  Context.base (BaseContext.rational registry).infinitesimal

private def ε : small.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)

private def billion : small.Value := NatCast.natCast (10 ^ 9)

/-- Signs of `ε`, `ε - 10⁻⁹`, `1/ε - 10⁹`, `ε² - ε` and `ε - ε`. -/
private def epsilonSigns : List Int :=
  [small.sign ε, small.sign (ε - billion⁻¹), small.sign (ε⁻¹ - billion), small.sign (ε * ε - ε),
    small.sign (ε - ε)]

/-- info: [1, -1, 1, -1, 0] -/
#guard_msgs in #eval epsilonSigns

/-- `0 < ε < 10⁻⁹`, `10⁹ < 1/ε` and `ε² < ε`, by `Context.compare`. -/
private def epsilonBounds :=
  small.compare 0 ε == .lt && small.compare ε billion⁻¹ == .lt &&
    small.compare billion ε⁻¹ == .lt && small.compare (ε * ε) ε == .lt

#guard epsilonBounds

private def smaller : Context registry :=
  Context.base (BaseContext.rational registry).infinitesimal.infinitesimal

private def δ : smaller.Value :=
  BaseContext.Element.infinitesimal (BaseContext.rational registry).infinitesimal

private def ε' : smaller.Value :=
  (BaseContext.Element.infinitesimal (BaseContext.rational registry)).embed

/-- A second infinitesimal `δ` over `ℚ(ε)`: signs of `δ`, `ε - δ`, `ε³ - δ` and `1/δ - 1/ε`. -/
private def deltaSigns : List Int :=
  [smaller.sign δ, smaller.sign (ε' - δ), smaller.sign (ε' * ε' * ε' - δ),
    smaller.sign (δ⁻¹ - ε'⁻¹)]

/-- info: [1, 1, 1, 1] -/
#guard_msgs in #eval deltaSigns

/-- `0 < δ < ε³ < ε` and `1/ε < 1/δ`, by `Context.compare`. -/
private def deltaBounds :=
  smaller.compare 0 δ == .lt && smaller.compare δ (ε' * ε' * ε') == .lt &&
    smaller.compare (ε' * ε' * ε') ε' == .lt && smaller.compare ε'⁻¹ δ⁻¹ == .lt

#guard deltaBounds

private def smallest : Context registry :=
  Context.base (BaseContext.rational registry).infinitesimal.infinitesimal.infinitesimal

private def η : smallest.Value :=
  BaseContext.Element.infinitesimal (BaseContext.rational registry).infinitesimal.infinitesimal

/-- `Element.embed` sends `0` and `3` of `ℚ` to `0` and `3` of `ℚ(ε)`, with `ε` below
the embedded `3`, and `0` and `1` of `ℚ(ε)` to `0` and `1` of `ℚ(ε, δ)`. -/
private def embedConstants :=
  let rational := BaseContext.rational registry
  let zeroQ : small.Value := (0 : BaseContext.Element rational).embed
  let threeQ : small.Value := (NatCast.natCast 3 : BaseContext.Element rational).embed
  let zero : smaller.Value := (0 : BaseContext.Element rational.infinitesimal).embed
  let unit : smaller.Value := (1 : BaseContext.Element rational.infinitesimal).embed
  small.equal zeroQ 0 && small.equal threeQ (NatCast.natCast 3) &&
    small.compare ε threeQ == .lt && smaller.equal zero 0 && smaller.equal unit 1 &&
    smaller.sign zero == 0

#guard embedConstants

private def δ' : smallest.Value :=
  (BaseContext.Element.infinitesimal (BaseContext.rational registry).infinitesimal).embed

private def ε'' : smallest.Value :=
  (BaseContext.Element.infinitesimal (BaseContext.rational registry)).embed.embed

/-- A third infinitesimal `η` over `ℚ(ε, δ)`: signs of `η`, `δ - η`, `ε - η`, and
`δ² - η`. -/
private def etaSigns : List Int :=
  [smallest.sign η, smallest.sign (δ' - η), smallest.sign (ε'' - η), smallest.sign (δ' * δ' - η)]

/-- info: [1, 1, 1, 1] -/
#guard_msgs in #eval etaSigns

/-- `0 < η < δ² < δ < ε`, by `Context.compare`. -/
private def etaBounds :=
  smallest.compare 0 η == .lt && smallest.compare η (δ' * δ') == .lt &&
    smallest.compare (δ' * δ') δ' == .lt && smallest.compare δ' ε'' == .lt

#guard etaBounds

/-- `(X - ε)(X - 2ε)` has the simple roots `ε < 2ε`; probes `X - ε`, `X - 2ε` and the
input. -/
private def close : small.Poly := (zOf small - DensePoly.C ε) * (zOf small - DensePoly.C (ε + ε))

private def closeProbes : List small.Poly :=
  [zOf small - DensePoly.C ε, zOf small - DensePoly.C (ε + ε), close]

private def closeTable := table (small.roots close) closeProbes

/-- info: some [(1, [0, -1, 0]), (1, [1, 0, 0])] -/
#guard_msgs in #eval closeTable

private def closeProperties := vanishes closeTable 2 && increasing (small.roots close) &&
  exactMultiplicities close (small.roots close) &&
  probesAgree (small.roots close) closeProbes

#guard closeProperties

/-! ## Enlargement -/

/-- Over `ℚ(√2)`: the parameter `δ` is positive and below `10⁻⁹`, the retained `√2`
is positive and still squares to `2`. -/
private def enlargeSqrt (r : Tower.Root base) : Option (List Int) :=
  let field := r.context
  field.enlargeWithParameter?.map fun enlarged =>
    let next := enlarged.conversion.context
    let δ := enlarged.parameter
    let t := enlarged.conversion.value r.value
    let tiny := enlarged.conversion.value (r.embed (rat 1 (10 ^ 9)))
    [next.sign δ, next.sign (δ - tiny), next.sign (t * t - enlarged.conversion.value (r.embed two)),
      next.sign t]

private def enlargeSqrtAt := sqrt2?.bind enlargeSqrt

/-- info: some [1, -1, 0, 1] -/
#guard_msgs in #eval enlargeSqrtAt

/-- Over `ℚ`: the parameter is positive and below `10⁻⁹`. -/
private def enlargeBase : Option (List Int) :=
  base.enlargeWithParameter?.map fun enlarged =>
    let next := enlarged.conversion.context
    [next.sign enlarged.parameter,
      next.sign (enlarged.parameter - enlarged.conversion.value (rat 1 (10 ^ 9)))]

/-- info: some [1, -1] -/
#guard_msgs in #eval enlargeBase

/-- Over `ℚ(ε)`: the parameter is positive and below `ε`. -/
private def enlargeSmall : Option (List Int) :=
  small.enlargeWithParameter?.map fun enlarged =>
    let next := enlarged.conversion.context
    [next.sign enlarged.parameter,
      next.sign (enlarged.parameter - enlarged.conversion.value ε)]

/-- info: some [1, -1] -/
#guard_msgs in #eval enlargeSmall

/-- The parameter of `Context.enlargeWithParameter?` lies strictly between `0` and
the image of `bound`, by `Context.compare`. -/
private def parameterBelow {context : Context registry} (bound : context.Value) : Bool :=
  match context.enlargeWithParameter? with
  | some enlarged =>
    let next := enlarged.conversion.context
    next.compare 0 enlarged.parameter == .lt &&
      next.compare enlarged.parameter (enlarged.conversion.value bound) == .lt
  | none => false

private def parameterBounds := parameterBelow (rat 1 (10 ^ 9)) && parameterBelow ε &&
  (sqrt2?.map fun r => parameterBelow (r.embed (rat 1 (10 ^ 9)))) == some true

#guard parameterBounds

/-- `Context.enlarge`, with the success of `Context.enlarge?` as its premise. -/
private def enlarged (context : Context registry) : Option (Conversion context) :=
  match h : context.enlarge? with
  | some _ => some (context.enlarge (by rw [h]; rfl))
  | none => none

/-- Through `Context.enlarge`, over `ℚ` the image of `2` is positive and over `ℚ(ε)`
the image of `ε` is positive. -/
private def enlargeDirect : List (Option Int) :=
  [(enlarged base).map fun c => c.context.sign (c.value two),
    (enlarged small).map fun c => c.context.sign (c.value ε)]

/-- info: [some 1, some 1] -/
#guard_msgs in #eval enlargeDirect

/-- Through `Context.enlarge` over `ℚ(√2)`, the retained `√2` stays positive and
squares to `2`. -/
private def enlargeDirectSqrt (r : Tower.Root base) : Option (List Int) :=
  (enlarged r.context).map fun conversion =>
    let next := conversion.context
    let t := conversion.value r.value
    [next.sign t, next.sign (t * t - conversion.value (r.embed two))]

private def enlargeDirectSqrtAt := sqrt2?.bind enlargeDirectSqrt

/-- info: some [1, 0] -/
#guard_msgs in #eval enlargeDirectSqrtAt

/-- Along a conversion from `ℚ(√2)`, the image `t` of `√2` is positive and
`t · t` equals the target's own `1 + 1`, by `Context.compare` and `Context.equal`. -/
private def retainsSqrt (r : Tower.Root base) (conversion : Conversion r.context) : Bool :=
  let next := conversion.context
  let t := conversion.value r.value
  next.compare 0 t == .lt && next.equal (t * t) (1 + 1)

/-- Both `Context.enlarge` and `Context.enlargeWithParameter?` retain `√2`. -/
private def retainedSqrt := (sqrt2?.map fun r =>
  ((enlarged r.context).map (retainsSqrt r)) == some true &&
    (r.context.enlargeWithParameter?.map fun e => retainsSqrt r e.conversion) == some true) ==
  some true

#guard retainedSqrt

/-! ## Transport -/

/-- After `Context.adjoin` of a descriptor in `next`, at its generator `g`: the signs
of `g² - c`, `g - 1` and `g - 2`. -/
private def rootSigns {next : Context registry}
    (d : SignDet.Descriptor next.Value Signature next.sign next.signature) (c : next.Value) :
    List Int :=
  let e := next.adjoin d
  let g := e.generator
  [e.context.sign (g * g - e.embed c), e.context.sign (g - 1), e.context.sign (g - 1 - 1)]

/-- A frame moved along `conversion` against the images of its expected contents:
for each value `v`, the signs of `v` and of `v` minus the image of `value`; for
each polynomial, whether its coefficients are exactly the images of `coefficients`
up to `Context.equal`; for each descriptor, `rootSigns` with the image of `square`. -/
private def movedRow {source : Context registry} (conversion : Conversion source)
    (moved : Live.Frame conversion.context) (value square : source.Value)
    (coefficients : List source.Value) : List Int × List Bool × List (List Int) :=
  let next := conversion.context
  let image := coefficients.map conversion.value
  (moved.values.flatMap fun v => [next.sign v, next.sign (v - conversion.value value)],
    moved.polynomials.map fun p => p.toArray.size == image.length &&
      (p.toArray.toList.zip image).all fun (c, e) => next.equal c e,
    moved.descriptors.map fun d => rootSigns d (conversion.value square))

/-- The frame over `ℚ(√2)` holding `s = √2`, `Z² - s` and the descriptor of its root
`2^(1/4)` on `(1, 2)`. -/
private def sqrtFrame (r : Tower.Root base) : Option (Live.Frame r.context) :=
  (SignDet.Descriptor.validate r.context.sign r.context.signature
      { context := r.context.signature, head := fourthHead r, lower := .finite 1,
        upper := .finite (r.embed two), indices := [], signs := [] }).map fun d =>
    { values := [r.value], polynomials := [fourthHead r], descriptors := [d] }

/-- The `√2` frame moved by `Context.transport?` along `Context.enlarge?`, then by
`Context.enlargeFrame?`: the transported `s` is positive and equals the image `t`
of `√2`; the polynomial is exactly `Z² - t`; and the descriptor still selects a
root of `Z² - t` on `(1, 2)`. -/
private def sqrtTransport (r : Tower.Root base) :
    Option (List Int × List Bool × List (List Int)) ×
      Option (List Int × List Bool × List (List Int)) :=
  match sqrtFrame r, r.context.enlarge? with
  | some frame, some conversion =>
    let s := r.value
    ((Context.transport? conversion frame).map fun moved =>
        movedRow conversion moved s s [-s, 0, 1],
      (r.context.enlargeFrame? frame).map fun ⟨other, moved⟩ =>
        movedRow other moved s s [-s, 0, 1])
  | _, _ => (none, none)

private def sqrtTransportAt := sqrt2?.map sqrtTransport

/-- info: some (some ([1, 0], [true], [[0, 1, -1]]), some ([1, 0], [true], [[0, 1, -1]])) -/
#guard_msgs (whitespace := lax) in #eval sqrtTransportAt

/-- The frame over `ℚ` holding `2`, `X² - 2` and the `√2` selection. -/
private def baseFrame : Option (Live.Frame base) :=
  (selected? 0).map fun d =>
    { values := [two], polynomials := [quadratic], descriptors := [d] }

/-- Over `ℚ`: the empty frame and the frame holding `2`, `X² - 2` and the `√2`
selection, moved by `Context.transport?` and by `Context.enlargeFrame?`. The empty
frame stays empty; the value `2` stays positive and equals the image of `2`; the
polynomial is exactly `X² - 2`; and the descriptor still selects `√2` on `(1, 2)`. -/
private def baseTransport : List (Option (List Int × List Bool × List (List Int))) :=
  match base.enlarge?, baseFrame with
  | some conversion, some full =>
    let row (conversion : Conversion base) (moved : Live.Frame conversion.context) :=
      movedRow conversion moved two two [-two, 0, 1]
    [(Context.transport? conversion {}).map (row conversion),
      (base.enlargeFrame? {}).map fun ⟨other, moved⟩ => row other moved,
      (Context.transport? conversion full).map (row conversion),
      (base.enlargeFrame? full).map fun ⟨other, moved⟩ => row other moved]
  | _, _ => []

/-- info: [some ([], [], []), some ([], [], []), some ([1, 0], [true], [[0, 1, -1]]),
  some ([1, 0], [true], [[0, 1, -1]])] -/
#guard_msgs (whitespace := lax) in #eval baseTransport

/-- The target of `Context.enlarge`, `Context.enlarge?` and `Context.enlargeFrame?`
has exactly one more infinitesimal than its source and as many algebraic roots. -/
private def oneMore {source : Context registry} (conversion : Conversion source) : Bool :=
  conversion.context.signature.base.infinitesimals == source.signature.base.infinitesimals + 1 &&
    conversion.context.signature.roots.length == source.signature.roots.length

/-- `oneMore` of a conversion that must exist. -/
private def someMore {source : Context registry} : Option (Conversion source) → Bool
  | some conversion => oneMore conversion
  | none => false

private def enlargedShapes :=
  someMore (enlarged base) && someMore (enlarged small) && someMore (enlarged smaller) &&
    someMore base.enlarge? && someMore (base.enlargeWithParameter?.map (·.conversion)) &&
    someMore (small.enlargeWithParameter?.map (·.conversion)) &&
    someMore ((base.enlargeFrame? {}).map (·.1)) &&
    someMore ((baseFrame.bind base.enlargeFrame?).map (·.1)) &&
    (sqrt2?.map fun r => someMore (enlarged r.context) && someMore r.context.enlarge? &&
      someMore (r.context.enlargeWithParameter?.map (·.conversion)) &&
      someMore (((sqrtFrame r).bind r.context.enlargeFrame?).map (·.1))) == some true

#guard enlargedShapes

/-! ## Checked context reading -/

/-- `Context.readText` and `Context.readBytes` read back a printed value equal to
it, and the polynomial readers read back the printed polynomial coefficient by
coefficient; truncated input is rejected by all four readers. -/
private def readerChecks (context : Context registry) (a : context.Value)
    (p : context.Poly) : Bool :=
  let samePoly (q : context.Poly) := q.toArray.size == p.toArray.size &&
    (q.toArray.toList.zip p.toArray.toList).all fun (c, d) => context.equal c d
  (match context.readText (context.writeText a) with
    | .ok v => context.equal v a && context.writeText v == context.writeText a
    | .error _ => false) &&
  (match context.readBytes (context.writeBytes a) with
    | .ok v => context.equal v a
    | .error _ => false) &&
  (match context.readPolyText (context.writePolyText p) with
    | .ok q => samePoly q
    | .error _ => false) &&
  (match context.readPolyBytes (context.writePolyBytes p) with
    | .ok q => samePoly q
    | .error _ => false) &&
  (context.readText "[").toOption.isNone && (context.readBytes "[".toUTF8).toOption.isNone &&
    (context.readPolyText "[").toOption.isNone &&
    (context.readPolyBytes "[".toUTF8).toOption.isNone

/-- Reading over `ℚ`, `ℚ(ε)` and `ℚ(√2)`, including the zero value and the zero
polynomial over `ℚ`, and rejection by every reader of data printed in a different
context: `ℚ(ε)` rejects what `ℚ` printed, and `ℚ` rejects what `ℚ(ε)` printed. -/
private def readers :=
  readerChecks base (rat 7 5) quadratic && readerChecks base 0 0 &&
    readerChecks small ε close &&
    (sqrt2?.map fun r => readerChecks r.context r.value (fourthHead r)) == some true &&
    (small.readText (base.writeText two)).toOption.isNone &&
    (small.readBytes (base.writeBytes two)).toOption.isNone &&
    (small.readPolyText (base.writePolyText quadratic)).toOption.isNone &&
    (small.readPolyBytes (base.writePolyBytes quadratic)).toOption.isNone &&
    (base.readText (small.writeText ε)).toOption.isNone &&
    (base.readBytes (small.writeBytes ε)).toOption.isNone &&
    (base.readPolyText (small.writePolyText close)).toOption.isNone &&
    (base.readPolyBytes (small.writePolyBytes close)).toOption.isNone

#guard readers

/-! ## Samples -/

/-- Whether `sample` is a sector sample whose ends are the images of `lower` and
`upper`, by `Context.equal`, with `none` for the infinite end on that side. -/
private def sectorAt (sample : Tower.Sample base) (lower upper : Option base.Value) : Bool :=
  let c := sample.input.context
  let atEnd (e : Endpoint c.Value) (expected : Option base.Value) (lowerSide : Bool) : Bool :=
    match e, expected with
    | .finite b, some v => c.equal b (sample.input.value v)
    | .negInf, none => lowerSide
    | .posInf, none => !lowerSide
    | _, _ => false
  match sample.cell with
  | .sector l u => atEnd l lower true && atEnd u upper false
  | .section _ => false

/-- For a sector sample, whether each end is finite; `none` for a section. -/
private def finiteEnds (sample : Tower.Sample base) : Option (Bool × Bool) :=
  match sample.cell with
  | .sector lower upper =>
    some ((match lower with | .finite _ => true | _ => false),
      (match upper with | .finite _ => true | _ => false))
  | .section _ => none

/-- Whether `sample` is a section sample at its own value. -/
private def sectionAt (sample : Tower.Sample base) : Bool :=
  match sample.cell with
  | .section root => sample.input.context.equal root sample.value
  | .sector _ _ => false

private def family := Sample.partition base [quadratic]

private def familyCounts := (family.sections.length, family.sectors.length)

/-- info: (2, 3) -/
#guard_msgs in #eval familyCounts

/-- Section signs of `X² - 2` are zero; there is one more sector than sections; sector
signs are nonzero and alternate; and the last sector has the sign of the leading
coefficient and the first that sign times `(-1)^2`, so the sequence is `+, -, +`. -/
private def familyAlternates :=
  let sectors := family.sectors.map (·.signs [quadratic])
  let degree := quadratic.size - 1
  let leading := base.sign (quadratic.coeff degree)
  family.sections.all (·.signs [quadratic] == [0]) &&
    sectors.length == family.sections.length + 1 &&
    sectors.all (fun signs => signs == [1] || signs == [-1]) &&
    (sectors.zip sectors.tail).all (fun pair => pair.1 != pair.2) &&
    sectors.getLast? == some [leading] &&
    sectors.head? == some [if degree % 2 == 0 then leading else -leading]

#guard familyAlternates

/-- Every sample lies in its cell; the sections are sections and the sectors are
`(-∞, -√2)`, `(-√2, √2)` and `(√2, ∞)` in shape. -/
private def familyMembers :=
  (family.sections ++ family.sectors).all (fun sample => sample.cell.contains sample.value) &&
    family.sections.all sectionAt &&
    family.sectors.map finiteEnds == [some (false, true), some (true, true), some (true, false)]

#guard familyMembers

/-- `(X - 1)²` and `X - 1` share one boundary. -/
private def repeated : List base.Poly := [(x - one) * (x - one), x - one]

private def repeatedCells := ((Sample.partition base repeated).sections.length,
  (Sample.partition base repeated).sectors.map (·.signs repeated))

/-- info: (1, [[1, -1], [1, 1]]) -/
#guard_msgs in #eval repeatedCells

private def repeatedMembers :=
  let cells := Sample.partition base repeated
  (cells.sections ++ cells.sectors).all fun sample => sample.cell.contains sample.value

#guard repeatedMembers

/-- `X² + 1` has no real root: one sector and no sections. -/
private def rootFree : List base.Poly := [x * x + one]

private def rootFreeCells := ((Sample.partition base rootFree).sections.length,
  (Sample.partition base rootFree).sectors.map (·.signs rootFree))

/-- info: (0, [[1]]) -/
#guard_msgs in #eval rootFreeCells

private def rootFreeMembers :=
  let cells := Sample.partition base rootFree
  (cells.sections ++ cells.sectors).all (fun sample => sample.cell.contains sample.value) &&
    cells.sectors.all (sectorAt · none none)

#guard rootFreeMembers

/-- `X(X² - 1)`, whose roots are `-1, 0, 1`. -/
private def cubic : List base.Poly := [x * (x * x - one)]

/-- Sector requests on `X(X² - 1)`, whose boundaries are `-1, 0, 1`:
`(-1, 1)` and `(-∞, ∞)` are not adjacent, `(1, 0)` is reversed, and `(0, 1)` and
`(-∞, -1)` are accepted. Each accepted sample lies in its cell, with sign `-1`,
and strictly between the requested bounds. -/
private def sectorRequests : List Bool :=
  let cells := Sample.partition base cubic
  let point (v : base.Value) := cells.collection.input.value v
  [(cells.sectorBetween? (.finite (point (-1))) (.finite (point 1))).isNone,
    (cells.sectorBetween? .negInf .posInf).isNone,
    (cells.sectorBetween? (.finite (point 1)) (.finite (point 0))).isNone,
    (match cells.sectorBetween? (.finite (point 0)) (.finite (point 1)) with
      | some sample => sample.cell.contains sample.value && sample.signs cubic == [-1] &&
          sample.signs [x, x - one] == [1, -1] && sectorAt sample (some 0) (some 1)
      | none => false),
    (match cells.sectorBetween? .negInf (.finite (point (-1))) with
      | some sample => sample.cell.contains sample.value && sample.signs cubic == [-1] &&
          sample.signs [x + one] == [-1] && sectorAt sample none (some (-1))
      | none => false)]

#guard sectorRequests == [true, true, true, true, true]

/-- The same requests through `Sample.family`, whose sectors use only their own
boundaries: `Family.sectorBetween?` on the root handles `-1, 0, 1`, and
`Family.sector? 1`, the sector `(-1, 0)`, where `X(X² - 1)` is positive; the
out-of-range `Family.sector? 4` is `none`. For the root-free `X² + 1`, `Family.sector? 0`
is the whole line and `Family.sector? 1` is `none`. -/
private def familyRequests : List Bool :=
  let cells := Sample.family base cubic
  match cells.boundaries with
  | [m, z, p] =>
    [(cells.sectorBetween? (.finite m) (.finite p)).isNone,
      (cells.sectorBetween? .negInf .posInf).isNone,
      (cells.sectorBetween? (.finite p) (.finite z)).isNone,
      (match cells.sectorBetween? (.finite z) (.finite p) with
        | some sample => sample.cell.contains sample.value && sample.signs cubic == [-1] &&
            sample.signs [x, x - one] == [1, -1] && sectorAt sample (some 0) (some 1)
        | none => false),
      (match cells.sectorBetween? .negInf (.finite m) with
        | some sample => sample.cell.contains sample.value && sample.signs cubic == [-1] &&
            sample.signs [x + one] == [-1] && sectorAt sample none (some (-1))
        | none => false),
      (match cells.sector? 1 with
        | some sample => sample.cell.contains sample.value && sample.signs cubic == [1] &&
            sample.signs [x + one, x] == [1, -1] && sectorAt sample (some (-1)) (some 0)
        | none => false),
      (cells.sector? 4).isNone,
      (match (Sample.family base rootFree).sector? 0 with
        | some sample => sample.cell.contains sample.value && sample.signs rootFree == [1] &&
            sectorAt sample none none
        | none => false),
      ((Sample.family base rootFree).sector? 1).isNone]
  | _ => []

#guard familyRequests == [true, true, true, true, true, true, true, true, true]

/-- `Sample.family` on `(X - 1)²` and `X - 1`, which share their only root: one
boundary, one section and two sectors, every sample in its cell. -/
private def repeatedFamily :=
  let cells := Sample.family base repeated
  cells.boundaries.length == 1 && cells.sections.length == 1 && cells.sectors.length == 2 &&
    (cells.sections ++ cells.sectors).all fun sample => sample.cell.contains sample.value

#guard repeatedFamily

/-- Sections from the three selections: whether the sample is a section at its own
value, and the signs of the head and `X` at the sample. -/
private def sectionTable :=
  selections.map fun (head, lower, upper, _) =>
    (descriptor head lower upper).map fun d =>
      let sample := Sample.section base d
      (sectionAt sample, sample.signs [head, x])

/-- info: [some (true, [0, 1]), some (true, [0, -1]), some (true, [0, 1])] -/
#guard_msgs in #eval sectionTable

end Hex.RealClosure.Conformance
