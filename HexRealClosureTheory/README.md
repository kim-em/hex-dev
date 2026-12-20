# hex-real-closure-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-closure-theory` is the theory companion of
[`hex-real-closure`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosure). It
interprets real algebraic towers in an ordered real closed field and proves
that their arithmetic, signs, comparison, root lists with multiplicities,
sample points and transports are correct, and that the union of compatible
towers is real closed. It depends on
[`hex-real-closure`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosure),
[`hex-sign-det-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSignDetTheory),
[`hex-sturm-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSturmTheory),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory),
[`hex-real-roots-theory`](https://github.com/leanprover/hex-real-roots-theory),
[`hex-ordered-fn-theory`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFnTheory),
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory),
[`hex-number-field-theory`](https://github.com/leanprover/hex-number-field-theory),
Mathlib and Tau Ceti. All of its modules, including the tower-root, sample,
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
open Hex Hex.RealClosure Hex.RealClosure.Tower

-- Under any model of the context, the root producer succeeds.
example {registry : BaseContext.Registry}
    {parent : Context registry} {K : Type}
    [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (model : Model parent K) (p : DensePoly parent.Value) :
    parent.roots? p = .ok (parent.roots p) :=
  Context.roots?_success model p

-- It returns exactly the roots with their multiplicities, in increasing order.
#check @Context.roots_spec
#check @Context.roots_sorted
-- The union of compatible towers is real closed.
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
- `Partition.coverage`, `Partition.sorted` and `signs_correct`: the sample
  family meets every section and sector of a list of polynomials, with the
  correct signs.
- `Context.enlarge?_model` and the related `enlarge?` theorems,
  `Context.collect_success` and the transport modules: enlargement,
  gathering and re-encoding preserve values, roots and order.
- `Union.realClosed`: the union of compatible towers over a fixed base is
  real closed and algebraic over the base.
- `Trivial.Rational.roots_eq`: the rational-base root list agrees with the rational real-algebraic path of
  [`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory);
  `NumberField.Presentation.model_eq` and the `NumberField` theorems cover
  checked real number-field generators.

# Verification

All theorems are proved with no `sorry`, for any model into an ordered real
closed field; the field may be non-Archimedean, and stored representations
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
embed in the ordinary reals. Realization of an arbitrary tower at ordinary
real points, needed to export finite sign conditions to statements over ℝ,
is proved for an actual context given a realization of its base
(`Context.realize_values`) and for an actual gathered collection, including
interleaved stages, with its provider history (`Collection.realizeReplay`).
The base realization is constructed for rational and
infinitesimal bases; for a registered constant the caller supplies its real
value, the containment proof, its transcendence over the preceding field and
accessibility proofs for its sign and approximation search.
For one context, `Sample.check?` accepts exactly the claims that hold in the
model (`Sample.check?_isSome`) and returns the finite obligations to realize;
`Tower.Live.Nested.check?_isSome` does the same for a nested request, with one
model per owner. `Collection.realizeClaims` realizes the accepted claims at one
ordinary reader over an actual gather. For owners compatible with a realized
target base, `Tower.Live.Nested.export?_isSome` shows that the nested exporter
succeeds exactly when every owner's claims hold. See the
[specification](SPEC/hex-real-closure-theory.md) for the full contracts.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
