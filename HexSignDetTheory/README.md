# hex-sign-det-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-sign-det-theory` is the theory companion of
[`hex-sign-det`](https://github.com/kim-em/hex-dev/tree/main/HexSignDet). It proves
that the Ben-Or–Kozen–Reif sign tables have the exact root count for every
sign condition, that accepted replay certificates are sound, and that Thom
encodings identify, enumerate and order the roots, over any ordered real
closed field. It depends on
[`hex-sign-det`](https://github.com/kim-em/hex-dev/tree/main/HexSignDet),
[`hex-sturm-theory`](https://github.com/kim-em/hex-dev/tree/main/HexSturmTheory),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory),
[`hex-matrix-theory`](https://github.com/leanprover/hex-matrix-theory),
[`hex-rank-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRankTheory), Mathlib
and Tau Ceti. The [implementation overview](https://github.com/kim-em/hex-dev/blob/main/HexSignDetTheory/OVERVIEW.md) describes the
proof structure in detail.

# Quickstart

`hex-sign-det-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexSignDetTheory`.

```lean
import HexSignDetTheory

open Hex.SignDet

-- A returned sign table has the exact root count for every sign condition.
#check @determine_correct

-- Any accepted replay certificate has the same counts.
#check @Replay.count_roots

-- On a valid domain, the Thom root list is complete, duplicate-free and increasing.
#check @Descriptor.buildRoots_roots

-- Comparing two selected roots agrees with the order of the roots.
#check @Descriptor.compare_correct
```

# Functionality

- `determine_correct` and `determinePrepared_correct`: every count in a
  returned table, including omitted conditions, is the number of roots in
  the interval with that sign condition; `determine_isSome` and
  `buildTablePrepared_success` characterize when the producer succeeds.
- `Replay.check_domain`, `Replay.check_support`, `Replay.check_counts` and
  `Replay.count_roots`: soundness of arbitrary accepted replay certificates,
  independently of the producer.
- `Descriptor.validate_success_iff` and `Descriptor.build_success_iff`: a
  Thom encoding is accepted exactly when it selects one root of a valid
  domain.
- `Descriptor.buildRoots_roots`, `buildRoots_ordered` and
  `buildRoots_coverage`: the Thom root list contains every root exactly
  once, in increasing order; `Descriptor.rootsFrom_coverage` gives the same
  for a supplied accepted table.
- `Descriptor.complete_correct`, `Descriptor.signAt_correct` and
  `Descriptor.compare_correct`: completion of a Thom encoding, the sign of a
  polynomial at a selected root, and the comparison of two selected roots.
- `Reencoding.root_eq_source` and `Reencoding.target_constraints`:
  re-encoding a root as a root of another polynomial preserves it.
- `Descriptor.convert_root`, `determine_convert_counts`,
  `Descriptor.convert_signAt` and `buildRoots_convert_roots`: changes of
  coefficient representation preserve counts, signs, comparisons and root
  lists.

# Verification

All of these are proved, with no `sorry`, for any coefficient
interpretation `f : E → R` into an ordered real closed field `R` that
reflects zero and preserves the arithmetic and the sign operation. The
interpretation need not be injective, `E` needs no field or order instance,
and `R` may be non-Archimedean. Producer theorems also require preservation
of negation and inverse. The headline theorem is

```lean
theorem determine_correct (context : Ctx) (p : DensePoly E) (a b : Endpoint E)
    (qs : List (DensePoly E)) (reduced : Bool) (table : SignTable qs.length)
    (h : determine sign context p a b qs reduced = some table) :
    HexSturmTheory.Domain f hz p a b ∧ ∀ word,
      table.count word = ((Tarski.rootsIn (interpret f hz p) (a.map f) (b.map f)).filter
        (fun x => signsAt f hz qs x = word)).card
```

and the Thom root list is characterized by

```lean
theorem Descriptor.buildRoots_roots (context : Ctx) (p : DensePoly E)
    (a b : Endpoint E) (hdom : HexSturmTheory.Domain f hz p a b) :
    ∃ out, Descriptor.buildRoots sign context p a b = .ok (some out) ∧
      (∀ x, x ∈ Tarski.rootsIn (interpret f hz p) (a.map f) (b.map f) ↔
        x ∈ out.map (fun d => d.root f hz h1 ha hs hm hnat hsign)) ∧
      (out.map (fun d => d.root f hz h1 ha hs hm hnat hsign)).Nodup ∧
      (out.map (fun d => d.root f hz h1 ha hs hm hnat hsign)).Pairwise (· < ·)
```

The moment identity, support reduction and Thom injectivity rest on Tau
Ceti's real-algebra foundations. These theorems relate the supplied
coefficient operations to one model; they do not construct an embedding
of an arbitrary nested tower into the ordinary reals, which is the concern
of [`hex-real-closure-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosureTheory).

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
