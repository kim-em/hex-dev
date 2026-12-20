# hex-sturm-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-sturm-theory` is the theory companion of
[`hex-sturm`](https://github.com/kim-em/hex-dev/tree/main/HexSturm). It proves that a
Sturm–Tarski query succeeds exactly on its domain and returns the signed root
sum over a real closed field, that every accepted certificate is sound, and
that the producer's certificates are accepted. It depends on
[`hex-sturm`](https://github.com/kim-em/hex-dev/tree/main/HexSturm),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory) and
[`hex-real-roots-theory`](https://github.com/leanprover/hex-real-roots-theory),
which brings in Mathlib and Tau Ceti. The
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-sturm)
documents the computations alongside their correspondence theorems.

# Quickstart

`hex-sturm-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexSturmTheory`.

```lean
import HexSturmTheory
open Hex HexPolyTheory.Interpret HexRealRootsTheory
open scoped Classical
noncomputable section

-- A query over ℝ returns `v` exactly on its domain, and `v` is the signed root sum.
example (p q : DensePoly ℝ) (a b : Endpoint ℝ) (v : Int) :
    Sturm.query Sturm.orderSign p q a b = some v ↔
      HexSturmTheory.Domain id (fun _ => Iff.rfl) p a b ∧
      v = Tarski.rootSum (interpret id (fun _ => Iff.rfl) p)
        (interpret id (fun _ => Iff.rfl) q) (a.map id) (b.map id) :=
  HexSturmTheory.query_iff id (fun _ => Iff.rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    Sturm.orderSign HexSturmTheory.orderSign_eq
    (fun _ => rfl) (fun _ => rfl) p q a b v
```

# Functionality

- `Domain` states a nonzero squarefree interpreted head, strictly ordered
  endpoints and no root at a finite endpoint. `query_isSome`, `prepare_isSome`
  and `query_iff` characterize that domain exactly.
- `check_sound` proves the domain and the signed root sum for any accepted
  certificate. `certify_checks` and its prepared variants prove that the
  producer's certificates are accepted.
- `queryPrepared_sound`, `countPrepared_sound` and `countPrepared_nonneg`
  identify prepared results on their current interval. `withEndpoints_isSome`
  and `withEndpoints_domain` characterize changing the endpoints.
- `query_count`, `query_sign` and `query_bound` give distinct-root counts,
  the sign at a single root and degree bounds. `rootCount_sturm` relates
  finite dyadic counts to the half-open integer root count of
  `hex-real-roots`.
- `queryReduced_eq` identifies the reduced query with the ordinary one under
  lawful division. `query_congr` compares two coefficient representations at
  corresponding endpoints, allowing positive scaling of both polynomials.
- `query_rat_eq` proves that the rational and integer queries agree on finite
  dyadic intervals after positive denominator clearing.
  `DenominatorClearing.certificate_checks` and `IntCast.certificate_checks`
  prove that translated certificates are accepted.

# Verification

The correspondence theorems are proved, with no `sorry`, for any coefficient
interpretation into an ordered real closed field that respects the arithmetic
and the sign operation; the interpretation need not be injective, and the
storage type needs no field or order instance. Producer results additionally
require lawful negation and inversion. The headline theorem is

```lean
theorem query_iff (p q : DensePoly E) (a b : Endpoint E) (value : Int) :
    Sturm.query sign p q a b = some value ↔
      Domain f hz p a b ∧
        value = Tarski.rootSum (interpret f hz p) (interpret f hz q) (a.map f) (b.map f)
```

and arbitrary certificate replay is covered by

```lean
theorem check_sound {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (p q : DensePoly E) (a b : Endpoint E) (value : Int)
    (certificate : TarskiCertificate E E Ctx)
    (checked : Sturm.check sign context p q a b value certificate = true) :
    Domain f hz p a b ∧
      value = Tarski.rootSum (interpret f hz p) (interpret f hz q) (a.map f) (b.map f)
```

Representation transport compares two supplied interpretations; it does not
construct a common field for arbitrary extensions. See the
[specification](SPEC/hex-sturm-theory.md) for the full hypotheses.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
