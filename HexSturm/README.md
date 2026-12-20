# hex-sturm

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-sturm` computes Sturm–Tarski queries and distinct-root counts for
univariate polynomials over an ordered field, on open intervals with finite
or infinite endpoints, and produces and checks finite certificates for them.
It depends on [`hex-real-roots`](https://github.com/leanprover/hex-real-roots),
whose shared signed pseudo-remainder kernel it runs, and on
[`hex-poly`](https://github.com/leanprover/hex-poly) for `DensePoly`. It does
not import Mathlib. The correspondence with real roots is proved in
[`hex-sturm-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSturmTheory). The
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-sturm)
explains the API with checked examples.

# Quickstart

`hex-sturm` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexSturm`.

```lean
import HexSturm
open Hex

def p : DensePoly Rat := DensePoly.ofCoeffs #[-1, 0, 1]

-- x² - 1 has two real roots, one of them positive
#guard Sturm.query Sturm.orderSign p 1 .negInf .posInf = some 2
#guard Sturm.rootCount Sturm.orderSign p (.finite 0) .posInf = some 1
```

# Functionality

- `Sturm.query` computes the Tarski query, the signed sum of the signs of a
  second polynomial over the distinct roots in an open interval; `rootCount`
  returns the number of distinct roots. Endpoints may be finite or infinite.
  Ordered coefficients use `Sturm.orderSign`; other representations supply
  lawful total arithmetic and a sign operation.
- `prepare`, `queryPrepared` and `countPrepared` reuse a validated squarefree
  Sturm sequence. `PreparedDomain.withEndpoints?` checks new endpoints and
  agrees with fresh preparation.
- The `PreparedDomain` constructor takes its producer equation, endpoint
  validity and constant-terminal proof as fields. `changeOps` transports that
  evidence along proved equalities of coefficient operations.
- `certify`, `certifyPrepared` and `certifyCountPrepared` produce finite
  certificates bound to the caller's context and inputs. `check` replays a
  certificate; `check_bindings` exposes what acceptance establishes.
- `queryRootSum`, `certifyRootSum` and `checkRootSum` compute, certify and
  check the same signed root sum when the head has repeated roots: they need
  a nonzero head but no squarefree one, and the sum still runs over distinct
  roots (see the
  [operations table](SPEC/hex-sturm.md#endpoints-domain-and-public-operations)).
- `queryReduced` and `queryReducedPrepared` compute the query after reducing
  the second polynomial modulo the first.
- `HexSturm.Transport` provides `TarskiCertificate.clearDenominators` for
  finite dyadic intervals and `TarskiCertificate.toRat`, including infinite
  endpoints.

# Verification

The headline theorem, proved in `hex-sturm-theory`, states that a query
returns a value exactly on its domain (a nonzero squarefree head, strictly
ordered endpoints, no root at a finite endpoint), and that the value is the
signed root sum over the distinct roots in the interval. It is stated for any
coefficient interpretation `f : E → R` into a real closed field that respects
the arithmetic and the sign operation:

```lean
theorem query_iff (p q : DensePoly E) (a b : Endpoint E) (value : Int) :
    Sturm.query sign p q a b = some value ↔
      Domain f hz p a b ∧
        value = Tarski.rootSum (interpret f hz p) (interpret f hz q) (a.map f) (b.map f)
```

The companion also proves soundness of arbitrary accepted certificates,
acceptance of produced certificates, the prepared-query and count theorems,
agreement of reduced queries under lawful division, and acceptance-preserving
certificate transport. Counts are of distinct roots, not roots with
multiplicity. See the [specification](SPEC/hex-sturm.md) for the full
contracts.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
