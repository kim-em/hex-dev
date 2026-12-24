# hex-real-closure-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-closure-theory` is the theory companion of
[`hex-real-closure`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosure). It
interprets real algebraic towers in an ordered real closed field and proves
that their arithmetic, signs, comparison, root lists with multiplicities,
sample points and transports are correct, and that the relative algebraic
closure of the base in a real closed field is real closed. It depends on
[`hex-real-closure`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosure),
[`hex-sign-det-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSignDetTheory),
[`hex-sturm-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSturmTheory),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory),
[`hex-real-roots-theory`](https://github.com/leanprover/hex-real-roots-theory),
[`hex-ordered-fn-theory`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFnTheory),
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory),
[`hex-number-field-theory`](https://github.com/leanprover/hex-number-field-theory),
Mathlib and Tau Ceti. Its public modules, including the tower-root, sample,
collection and inverse theorems, are imported by the `HexRealClosureTheory`
umbrella. The
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-real-closure)
explains these theorems beside the computations.

# Quickstart

`hex-real-closure-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealClosureTheory`.

```lean
import HexRealClosureTheory
open Hex Hex.RealClosure Hex.RealClosure.Tower HexPolyTheory.Interpret

-- A finite root list is exactly the roots, with their multiplicities.
example {registry : BaseContext.Registry}
    {parent : Context registry} {K : Type}
    [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (model : Model parent K) (p : DensePoly parent.Value)
    {out : List (RootEntry parent)}
    (returned : parent.roots p = .finite out) (x : K) (m : Nat) :
    (∃ e ∈ out, e.denote model = x ∧ e.multiplicity = m) ↔
      (interpret model.value model.zero_iff p).IsRoot x ∧
      m = (interpret model.value model.zero_iff p).rootMultiplicity x :=
  Context.roots_spec model p returned x m

-- The producer succeeds; the relative algebraic closure is real closed.
#check @Context.roots?_success
#check @Union.realClosed
```

# Functionality

- `Tower.Model` interprets a tower context in an ordered field, reflecting
  zero and preserving the arithmetic and the sign. `Model.base` and
  `Model.adjoin` build models along the tower; `Ambient.exists_ambient`
  supplies an ordered real closed field containing any ordered base.
- `Context.roots_all`, `Context.roots?_success`, `Context.roots_spec` and
  `Context.roots_sorted`: the root producer succeeds, returns `.all` exactly
  for zero, and otherwise returns every root with its multiplicity, in
  increasing order. `Root.compare_correct` identifies root comparison with
  the order of `K`.
- `Root.embed_value`, `Root.convertedValue_value` and `Root.signAt_value`
  identify the coefficient embedding into a root's context and the selected
  value; selected-root arithmetic is proved to reflect zero and to invert
  correctly, including for reducible defining polynomials.
- `Partition.coverage` and `Partition.sorted`: the boundary values of a
  `Partition` are exactly the roots of the nonzero input polynomials, in
  strictly increasing order. For a `Family`, `Family.cells_unique` puts every
  point in exactly one section or sector, and `Family.cell_signs` shows that
  each cell sample lies in its native cell and computes the input signs at
  every point of that cell. `signs_correct` identifies sample evaluation with
  evaluation in the model.
- `Context.enlarge?_model` and the related `enlarge?` theorems,
  `Context.collect_success` and the transport modules: enlargement,
  gathering and re-encoding preserve values, roots and order.
- `Union.realClosed` and `Union.algebraic`: the relative algebraic closure
  of a fixed base in a real closed field is real closed and algebraic over
  the base.
- `Trivial.Rational.roots_eq`: the rational-base root list agrees with the rational real-algebraic path of
  [`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory);
  `NumberField.Presentation.model_eq` and the `NumberField` theorems cover
  checked real number-field generators.

# Verification

All theorems are proved with no `sorry`. The correspondence theorems hold for
any model into an ordered real closed field; the field may be non-Archimedean, and stored representations
need not be injective. The headline root theorem is

```lean
theorem Context.roots_spec (model : Model parent K) (p : DensePoly parent.Value)
    {out : List (RootEntry parent)} (returned : parent.roots p = .finite out)
    (x : K) (label : Nat) :
    (∃ entry ∈ out, entry.denote model = x ∧ entry.multiplicity = label) ↔
      (HexPolyTheory.Interpret.interpret model.value model.zero_iff p).IsRoot x ∧
        label = (HexPolyTheory.Interpret.interpret model.value model.zero_iff p).rootMultiplicity x
```

Producer success is proved separately from soundness of arbitrary accepted
evidence. A common real closed model of a tower with infinitesimals need not
embed in the ordinary reals. Realization at ordinary
real points, needed to export finite sign conditions to statements over ℝ,
is proved for an actual context given a realization of its base
(`Context.realize_values`). The base realization is constructed for rational
and infinitesimal bases; for a registered constant the caller supplies its real
value, the containment proof, its transcendence over the preceding field and
accessibility proofs for its sign and approximation search. See the
[specification](SPEC/hex-real-closure-theory.md) for the full contracts.

The companion proves `Live.Request.gatherReconciledFrom?_realize`: a
successful gather from a catalog whose installed prefixes have provider models
has a staged provider history and one ordinary-real reader for its original
and refreshed finite inventories. The following collection and nested-request results are not part
of this package. They are in the unreleased `HexRealCoefficientsSamples` development
in [`hex-dev`](https://github.com/kim-em/hex-dev), under
`adapters/HexRealClosureTheory/`: `Collection.realizeReplay` gives one
ordinary-real reader for a successful ordered gather, given a realization of
its base and supplied packing records, frozen replays, owner obligations and
further target values; `Sample.check?_isSome` characterizes success of the
native claim check, which returns finite obligations, by every claim holding
in a model of the context, and `Tower.Live.Nested.check?_isSome` does the same
for nested owners, each claim holding in its owner's model, with all owner
models in one ordered real closed field;
`Collection.realizeClaims` realizes supplied target and owner claims when the
target check and every owner check succeed, given the same base realization,
gather and packing records; and `Tower.Live.Nested.export?_isSome` states
that, given a realization and a model of the target base and a model of each
owner in the same ordered real closed field, for owners whose provider keys
form an ordered sublist of the base's and whose infinitesimal depth is at
most the base's, the nested exporter succeeds exactly when every owner's
claims hold in that owner's model. Constructing these premises from an arbitrary live context is not
proved: the recursive collector over arbitrary live contexts and
interleaved stages, and dependency-closed normalization through them,
remain open.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
