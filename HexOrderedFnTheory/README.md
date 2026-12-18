# hex-ordered-fn-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-ordered-fn-theory` is the theory companion of
[`hex-ordered-fn`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFn). It proves
containment, evaluation and ordered-extension laws for its operations. It
depends on [`hex-ordered-fn`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFn),
[`hex-rational-fn-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFnTheory),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory) and
Mathlib. The
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-ordered-fn)
explains the proofs alongside their computational operations.

# Quickstart

`hex-ordered-fn-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexOrderedFnTheory`.

The infinitesimal is smaller than every positive rational constant. A valid
real provider also supplies the ordered-ring laws for its registered extension.

```lean
import HexOrderedFnTheory
open Hex Hex.OrderedFn Hex.OrderedFn.Oracle
open scoped Hex.OrderedFn.Infinitesimal
attribute [local instance 2000] Field.toGrindField

example (q : Rat) (hq : 0 < q) :
    RationalFn.X < RationalFn.C q :=
  Infinitesimal.X_lt_C q hq

example {K : Type} [Field K] [DecidableEq K]
    {a : Approximation K} (h : Real.Valid a)
    (f : Real.Extension (Real.registration h)) :
    let := Real.Extension.linearOrder h.orderValid
    0 ≤ f * f := by
  let := Real.Extension.linearOrder h.orderValid
  let := h.orderValid.strictOrderedRing
  exact mul_self_nonneg f
```

Mathlib facts about `RationalFn K` use `Field.toGrindField`, selected above.
`HexRationalFnTheory.ratField_eq` transports results between that dictionary
and the native rational dictionary.

# Functionality

- `Oracle.Contains` proves containment through the actual bound operations.
  `Contains.inter_isSome` proves nonempty intersection from a shared subject.
  `ApproximationCorrect` binds the precise provider, embedding and subject.
- `Infinitesimal.embed` injects canonical fractions into ordered Laurent/Hahn
  series. Lowest-coefficient signs, normalization and comparisons agree with
  that model. Scoped order instances give an ordered field.
- `Infinitesimal.X_pos`, `X_lt_C` and `X_lt_pow` characterize positive and
  successive infinitesimals. `mapHom_sign` and `mapHom_strictMono` preserve
  signs and order through an ordered coefficient-field embedding.
- `Real.eval` is total real division. `evalHom` is an injective field
  homomorphism under relative transcendence over the whole predecessor field.
- `Real.horner_converges`, `attempt_progress` and `approx_progress` prove
  shrinking bounds and total-search progress from containment, width guarantees
  and relative transcendence. `sign_of_attempt` uses a finite successful trial
  without reducing an opaque accessibility proof.
- `Real.registration` derives erased termination proofs from `Valid`.
  `registration_source` identifies its provider; `Valid.orderValid` supplies
  its order hypothesis; `OrderValid.strictOrderedRing` and `orderedRing` supply
  the ordered-ring laws. `Extension.coreField_eq` preserves the native field
  dictionary, while `transport_lt` checks both providers against one subject.

# Verification

Containment suffices for successful-trial soundness. Total field registration
additionally needs shrinking widths and relative transcendence. Preserving an
already chosen predecessor order also requires a strictly monotone embedding;
`Valid` does not impose that extra hypothesis.

The headline laws in `Hex.OrderedFn.Real.Extension` connect the executable sign
and comparisons to the same real evaluation. Their statements, with proofs
omitted, are:

```lean
theorem sign_eq (ha : ApproximationCorrect ι τ r.source)
    (ht : RelativeTranscendence ι τ) (f : Extension r) :
    sign f = sgn (evalHom ht f)

theorem eval_lt (ha : ApproximationCorrect ι τ r.source)
    (ht : RelativeTranscendence ι τ) (f g : Extension r) :
    f < g ↔ evalHom ht f < evalHom ht g
```

`finiteAttempt_sound` and `sign?_sound` certify the stored denominator is nonzero.
They do not discharge source-expression divisor guards erased by cancellation.
Infinitesimal interpretation uses Hahn series; it does not give a global
ordinary-real embedding of a positive infinitesimal.

`HexOrderedFnTests` builds ordinary-kernel examples and axiom guards.
`hexorderedfn_liouville_test` runs registered searches after proof erasure using a
test-local Liouville provider; no named constant provider is exported.
The computational [performance report](https://github.com/kim-em/hex-dev/blob/main/reports/hex-ordered-fn-performance.md)
is separate from these proof checks. See [the specification](SPEC/hex-ordered-fn-theory.md)
for the full hypotheses.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
