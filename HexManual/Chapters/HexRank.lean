/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexRank
import HexRankTheory
import HexMatrix.Notation
import HexResultant.ExactDiv
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexRank: certified matrix rank" =>
%%%
tag := "hex-rank"
%%%

# Introduction
%%%
tag := "hex-rank-intro"
%%%

`HexRank` computes the rank of a matrix over a nontrivial integral domain
together with a certificate that bounds the rank from both sides. The
certificate names an `r × r` submatrix `B` of `A`, a matrix `adj` and a
nonzero scalar `d` with `B * adj = d • 1`, so `B` is nonsingular and the
rank is at least `r`. The checker also verifies `d • A = C * (adj * P)`,
where `C` and `P` are the selected columns and rows of `A`. Dividing by `d`
in the fraction field, every column of `A` is a combination of the `r`
selected columns, so the rank is at most `r`. Checking needs only ring
arithmetic and equality tests: no division, no determinant and no search.

The producer is rectangular fraction-free Gauss-Jordan elimination, run with
a caller-supplied exact quotient. It scans the columns in order, takes as
pivot the first unused row with a nonzero entry in the column, skips a column
with none, and eliminates the column in every other row. It builds on {ref "hex-matrix"}[HexMatrix],
{ref "hex-determinant"}[HexDeterminant] and the array layer of
{ref "hex-bareiss"}[HexBareiss]. `HexRank` is Mathlib-free; the theorem that
a checked certificate determines Mathlib's {name _root_.Matrix.rank}`Matrix.rank`
is in the {ref "hex-rank-theory"}[last section].

# Certificates and the checker
%%%
tag := "hex-rank-cert"
%%%

{docstring Hex.Matrix.RankCert}

{docstring Hex.Matrix.checkRank}

The three identities are the whole contract. A passing check does not
establish that `denom` is `det B` or that `adj` is the adjugate of `B`: for
the `2 × 2` integer matrix `A = B = 2 • 1`, the fields `denom = 2` and
`adj = 1` pass all three tests.
A repeated row index fails the check over every commutative ring: two equal
rows of `B` give two equal rows of `d • 1`, so `d = 0`. Over a domain a
repeated column index makes `B` singular and fails too. Without a domain it
need not: over `ℚ[x, y]/(x², y²)`, the matrix `[[x, x], [y, y]]` with rows
`[0, 1]`, columns `[0, 0]`, `adj = [[y, x], [0, 0]]` and `denom = xy`
passes.

# Producing a certificate
%%%
tag := "hex-rank-produce"
%%%

One elimination pass over `A` returns the rank profile: the pivot rows in
elimination order and the pivot columns in increasing order.

{docstring Hex.Matrix.RankProfile}

{docstring Hex.Matrix.rankProfileWith}

{docstring Hex.Matrix.rankWith}

The certificate takes `rows` and `cols` from that pass. A second pass over
`[B | 1]` supplies `denom` and `adj` together. With an exact quotient over a
nontrivial ring every leading minor of `B` is nonzero, so the second pass
picks its pivot rows in the order `0, 1, …` and the fields are `det B` and
`adjugate B`.

{docstring Hex.Matrix.rankCertWith}

{docstring Hex.Matrix.certifyRankWith}

The integer entry points specialize the generic ones to the GMP-backed exact
quotient `HexArith.Int.exactDiv`.

{docstring Hex.Matrix.rank}

{docstring Hex.Matrix.rankCert}

{docstring Hex.Matrix.certifyRank}

{docstring Hex.Matrix.rankProfile}

# Worked example
%%%
tag := "hex-rank-worked"
%%%

The matrix below has rank `2`: its second row is twice its first. The
producer finds pivots in rows `0` and `2` and columns `0` and `1`, and the
certificate it emits checks, with `denom = det B = -2`. A hand-written
certificate for the same block with both fields doubled also checks: the
check does not pin down `denom` and `adj`.

```lean
open Hex Hex.Matrix

namespace HexRankChapterExample

-- Rank 2: the second row is twice the first.
private def A : Hex.Matrix Int 3 4 :=
  #m[1, 2, 3, 4; 2, 4, 6, 8; 1, 0, 1, 0]

#guard rank A = 2
#guard (rankProfile A).rows.toList.map (·.val)
  = [0, 2]
#guard (rankProfile A).cols.toList.map (·.val)
  = [0, 1]

-- The produced certificate checks.
#guard checkRank A (rankCert A)
#guard (certifyRank A).isSome
#guard (rankCert A).denom = -2

-- Both fields doubled.
private def c : RankCert Int 3 4 :=
  ⟨2, #v[0, 2], #v[0, 1], -4, #m[0, -4; -2, 2]⟩

#guard checkRank A c

-- Claiming rank 3 fails.
private def bad : RankCert Int 3 4 :=
  ⟨3, #v[0, 1, 2], #v[0, 1, 2], 1,
    #m[1, 0, 0; 0, 1, 0; 0, 0, 1]⟩

#guard !checkRank A bad

end HexRankChapterExample
```

# Other coefficient rings
%%%
tag := "hex-rank-carriers"
%%%

The generic entry points take the exact quotient as an argument. Over a
field such as `Rat` or `ZMod64 p` it is `Hex.exactDiv`, which divides. Over
`DensePoly F`, `ZPoly` and `MvPoly` it is exact polynomial division; for dense
polynomials the instance comes from `HexResultant.ExactDiv`.

Over a polynomial ring the certified rank is the rank over the fraction field:
over `F(x)` for `DensePoly F`, and the generic rank over the rational function
field for `MvPoly`. It need not be the rank at a particular point. The rank
survives every specialization at which the certificate's `denom` stays
nonzero ({ref "hex-rank-theory"}[below]), and can drop where `denom`
vanishes. In the example the polynomial matrix has rank `2` with
`denom = x`, and setting `x = 0` gives rank `1`.

```lean
open Hex Hex.Matrix

namespace HexRankChapterCarriers

private def Q : Hex.Matrix Rat 2 2 :=
  #m[1 / 2, 1 / 3; 1 / 4, 1 / 6]

#guard rankWith Hex.exactDiv Q = 1

private def x : DensePoly Rat := DensePoly.ofList [0, 1]

private def P : Hex.Matrix (DensePoly Rat) 2 2 :=
  #m[x, 0; 0, 1]

#guard rankWith Hex.exactDiv P = 2
#guard (rankCertWith Hex.exactDiv P).denom = x
#guard rankWith Hex.exactDiv
  (#m[0, 0; 0, 1] : Hex.Matrix Rat 2 2) = 1

end HexRankChapterCarriers
```

# The Mathlib correspondence
%%%
tag := "hex-rank-theory"
%%%

Everything above is executable and Mathlib-free. `HexRankTheory` connects
it to Mathlib's {name _root_.Matrix.rank}`Matrix.rank` through the matrix
equivalence `matrixEquiv`. The headline theorem is soundness of the checker
over a domain.

{docstring HexMatrixTheory.checkRank_sound}

The same certificate determines the rank after a ring homomorphism into a
domain, wherever its denominator stays nonzero, so the source ring need not
be a domain. This is how a certificate over a polynomial or modular ring
transfers to a specialization.

{docstring HexMatrixTheory.checkRank_sound_at}

{docstring HexMatrixTheory.checkRank_sound_map}

The same route proves that extending scalars from a domain to a fraction
field does not change the rank, so the rank a polynomial carrier certifies is
the rank of the polynomial matrix itself. Over `ℤ` the producer decides rank
equations.

{docstring HexMatrixTheory.rank_map_eq}

{docstring HexMatrixTheory.rank_eq_ratFunc_rank'}

{docstring HexMatrixTheory.instDecidableRankEq}

The producer is correct and complete. With an exact quotient over a
nontrivial commutative ring, every certificate `rankCertWith` emits checks,
and the unchecked rank is Mathlib's rank. Over any domain a checking
certificate exists.

{docstring HexMatrixTheory.rankCertWith_check}

{docstring HexMatrixTheory.rankWith_eq}

{docstring HexMatrixTheory.exists_rankCert}

{docstring HexMatrixTheory.Rank.rank_eq}

With an exact quotient over a nontrivial commutative ring (which forces a
domain), the producer's `denom` and `adj` are exactly `det B` and
`adjugate B`.

{docstring HexMatrixTheory.rankCertWith_denom}

{docstring HexMatrixTheory.rankCertWith_adj}

With the same hypotheses, the pivot rows and columns of the first pass are
the row and column rank profiles: an index belongs to the profile exactly when it raises the rank of
the rows, or columns, before it.

{docstring HexMatrixTheory.IsRowRankProfile}

{docstring HexMatrixTheory.IsColRankProfile}

{docstring HexMatrixTheory.rowReduceWith_rows_eq_rowProfile}

{docstring HexMatrixTheory.rowReduceWith_cols_eq_colProfile}

Checked certificates and Mathlib's echelon decompositions
({name _root_.Echelon.Decomposition}`Echelon.Decomposition`) are related in
both directions. Over any commutative ring, a checked certificate together
with a lower triangular transform `T` of its pivot rows, with nonzero diagonal
and putting them in echelon form at the certificate's columns, is a
decomposition with `c.rank` pivots. A certificate alone is not: on `[[1, 1]]` the certificate
at column `1` checks, but every echelon form has its pivot in column `0`.
Over a domain every matrix has a decomposition, built from the producer's
elimination states, and every decomposition's pivot count has a checking
certificate. Without a domain the pivot counts need not agree with a checked
rank: over `ℤ/4ℤ` the matrix `[2]` has checked certificates of rank `0` and
of rank `1`.

{docstring HexMatrixTheory.RankCert.decomposition}

{docstring HexMatrixTheory.RankCert.decomposition_pivot_card}

{docstring HexMatrixTheory.exists_decomposition}

{docstring HexMatrixTheory.exists_decomposition_of_checkRank}

{docstring HexMatrixTheory.exists_rankCert_of_decomposition}

The `rank` tactic closes `M.rank = r`, `M.rank ≤ r` and `r ≤ M.rank` for a
closed numeral `r` and a closed integer or rational matrix literal whose
entries reduce to numerals in the kernel. It produces a certificate at
elaboration time and the kernel checks it.

```lean
example :
    (!![1, 2, 3, 4; 2, 4, 6, 8; 1, 0, 1, 0] :
      Matrix (Fin 3) (Fin 4) ℤ).rank = 2 := by
  rank
```

The tactic also handles entries in a quadratic integer ring `Zsqrtd d` with
an `IsDomain` instance, such as the Gaussian integers. Importing
`HexRankTheory.NumberFieldTactic`, which the `HexRankTheory` umbrella does not
import, adds matrices over a number field `PolyQuot p x` or `QAdjoin a` whose
defining polynomial reduces to literal coefficients. For integer and rational
entries the witness is a modular certificate checked by integer arithmetic.
For the other carriers it is a {name Hex.Matrix.PolyWitness}`PolyWitness`,
checked by {name Hex.Matrix.checkRankPoly}`checkRankPoly` modulo the defining
polynomial and an integer modulus. In both cases the kernel replays the check,
and {name HexMatrixTheory.PolyWitness.rank_eq_of_check}`rank_eq_of_check`
transfers a passing polynomial check to the rank.

```lean
example :
    Matrix.rank (R := GaussianInt)
      !![⟨0, 1⟩, 1; 1, ⟨0, -1⟩] = 1 := by
  rank
```

# Cross-references
%%%
tag := "hex-rank-cross-references"
%%%

* {ref "hex-bareiss"}[HexBareiss] computes the determinant with the same
  fraction-free recurrence, updating only the trailing submatrix below each
  pivot; `HexRank` eliminates in every other row and reuses its array layer.
* {ref "hex-row-reduce"}[HexRowReduce] row-reduces over a field. The two are
  independent algorithms.
