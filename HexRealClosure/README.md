# hex-real-closure

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-closure` computes with finite towers of real algebraic extensions
over an ordered base field. A base starts from the rationals, may adjoin
real constants given by caller-supplied rational approximations, and then
positive infinitesimals; each algebraic level adjoins one real root of a
polynomial over the previous level, selected by its Thom encoding. The
library provides exact arithmetic, signs and comparison in every level, all
real roots of a polynomial with their multiplicities, sample points for the
sections and sectors of a list of polynomials, and transport of values
between towers. It is built on
[`hex-sign-det`](https://github.com/kim-em/hex-dev/tree/main/HexSignDet),
[`hex-sturm`](https://github.com/kim-em/hex-dev/tree/main/HexSturm),
[`hex-real-roots`](https://github.com/leanprover/hex-real-roots),
[`hex-poly`](https://github.com/leanprover/hex-poly),
[`hex-ordered-fn`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFn),
[`hex-rational-fn`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFn),
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic) and
[`hex-number-field`](https://github.com/leanprover/hex-number-field), and
does not import Mathlib. The correspondence with ordered real closed fields
is proved in
[`hex-real-closure-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosureTheory).
The [implementation overview](https://github.com/kim-em/hex-dev/blob/main/HexRealClosure/OVERVIEW.md) describes every interface in
detail, and the
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-real-closure)
explains the API with checked examples.

# Quickstart

`hex-real-closure` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealClosure`.

```lean
import HexRealClosure
open Hex Hex.RealClosure Hex.RealClosure.Tower

def base := Context.base (BaseContext.rational fun _ => none)
def x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]
def two : base.Value := 1 + 1

-- x²(x² - 2) has roots -√2, 0, √2, with multiplicities 1, 2, 1.
def entries := match base.roots (x * x * (x * x - DensePoly.C two)) with
  | .all => [] | .finite entries => entries

#guard entries.map (·.multiplicity) = [1, 2, 1]
#guard (entries.map fun e => e.root.signAt x) = [-1, 0, 1]

-- Arithmetic at the largest root r, in the context that adjoins it: r² = 2 and r > 1.
#guard entries.getLast?.map (fun e => let r := e.root
  (r.context.sign (r.value * r.value - r.embed two), r.context.sign (r.value - 1))) = some (0, 1)
```

# Functionality

- `BaseContext.RealContext.rational`, `RealContext.constant`,
  `Context.real` and `Context.infinitesimal` build the base: the rationals,
  then registered real constants, then positive infinitesimals.
- `Tower.Context.base` and `Tower.Context.adjoin` build the tower;
  `Context.sign`, `Context.compare` and `Context.equal` are total, and
  arithmetic includes inversion at a selected root of a possibly reducible
  defining polynomial.
- `Roots.roots` and `Tower.Context.roots` return all real roots of a
  polynomial in increasing order with their multiplicities (or `.all` for
  zero) under the coefficient model laws, using `Yun.decomposeRaw` for the
  squarefree decomposition; each
  `Tower.Root` carries its own context, `embed` and `signAt`, and
  `Root.compare` compares roots. `Roots.roots` reports an internal failure
  as `.error`; `Tower.Context.roots` returns `.all` with a diagnostic in that
  case, and `Tower.Context.roots?` retains the error.
- Under the coefficient model laws, `partition` and `family` give a sample
  point in every section and sector of a list of polynomials (`Partition.sections`, `Partition.sectors`,
  `Family.sections`, `Family.sectors`), with `Sample.signs` evaluating their signs there;
  `Sample.section` makes one sample from a validated descriptor, and
  `Sample.sector` is the checked request for one sector between adjacent
  boundaries, a ray, or the whole line.
- `Context.refine`, `Context.enlarge?` and `Context.collect` move values
  between towers: refinement by re-encoding, enlargement of the base, and
  gathering roots of several towers into one context.
- `NumberField.present?` and `packQAdjoin?` relate selected roots over ℚ to
  the fixed number fields of
  [`hex-number-field`](https://github.com/leanprover/hex-number-field).
- `Context.writeBytes`, `Context.readBytes` and their text forms serialize
  tower values together with their context bindings; the base-context and
  catalog codecs have proved `read_write` roundtrips.

No real constant provider (such as for π or e) is bundled; callers register
their own approximation procedures.

# Verification

The library itself proves its base-context and catalog codec roundtrips
and finite control-flow facts. The correspondence is proved in
[`hex-real-closure-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosureTheory),
with no `sorry`, for any interpretation `Model parent K` of a tower context
into an ordered real closed field `K` that reflects zero and preserves the
arithmetic and the sign; `K` may be non-Archimedean. The root theorems state
that the producer succeeds, returns `.all` exactly for the zero polynomial,
and otherwise returns exactly the roots with their multiplicities, in
increasing order:

```lean
theorem Context.roots_spec (model : Model parent K) (p : DensePoly parent.Value)
    {out : List (RootEntry parent)} (returned : parent.roots p = .finite out)
    (x : K) (label : Nat) :
    (∃ entry ∈ out, entry.denote model = x ∧ entry.multiplicity = label) ↔
      (HexPolyTheory.Interpret.interpret model.value model.zero_iff p).IsRoot x ∧
        label = (HexPolyTheory.Interpret.interpret model.value model.zero_iff p).rootMultiplicity x
```

The companion also proves correctness of root comparison, selected-root
arithmetic and inversion, sample signs, enlargement and gathering, the
rational and number-field paths, and that the relative algebraic closure of
the base in a real closed field is real closed. Finite sign conditions are realized at ordinary real points for an
actual context, given a realization of its base (`Context.realize_values`).
The corresponding result for a successful ordered gather, given a realization
of its base and supplied packing records, frozen replays, owner obligations and further target values
(`Collection.realizeReplay`), is not part of the companion: it is in the
unreleased `HexRealCoefficientsSamples` development in
[`hex-dev`](https://github.com/kim-em/hex-dev). Constructing those premises from an arbitrary live context is not
proved: the recursive collector over arbitrary live contexts and
interleaved stages, and dependency-closed normalization through them,
remain open.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
