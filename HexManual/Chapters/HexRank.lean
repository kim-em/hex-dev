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
is in the section on the {ref "hex-rank-theory"}[Mathlib correspondence].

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

Readers who need the eliminated matrix itself, not only the rank, call the
pass directly. Its output records the profile, the last pivot and the
scaled reduced row echelon form.

{docstring Hex.Matrix.ReducedForm}

{docstring Hex.Matrix.rowReduceWith}

{docstring Hex.Matrix.rowReduceFF}

For integer matrices there is also a certificate built for kernel replay. A
{name Hex.Matrix.RankWitness}`RankWitness` stores the pivot rows and columns,
a nonzero integer `denom`, the coefficients `z` of the non-pivot rows over
the pivot rows, and the columns of a matrix `V` reduced modulo a stated
modulus. {name Hex.Matrix.checkRankList}`checkRankList` checks the lower bound
modulo that modulus, that `B * V` is lower triangular with unit diagonal for
the pivot block `B`, so `det B` is nonzero over `ℤ`. It checks the upper bound
as exact integer identities: `denom` times each non-pivot row is the
combination of the pivot rows with coefficients `z`. It uses only structural
recursion on lists of numbers. {name Hex.Matrix.rankWitness}`rankWitness`
tries a fixed list of three moduli in turn. It eliminates the pivot block
modulo each without pivoting, so it moves on as soon as a leading principal
minor of the block is not a unit, and returns an error if that happens for
all three. This is rare but possible even for an invertible block: with `P`
the product of the three moduli, `[[P, 1], [1, 0]]` has determinant `-1`,
but its first leading minor `P` vanishes modulo each.
The `rank` tactic below uses it, and
{name HexMatrixTheory.rank_eq_of_checkList}`rank_eq_of_checkList` proves a
passing witness sound.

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

-- Claiming rank 3 fails: the selected block
-- is singular, so `B * adj = B` is not `1 • 1`.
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

The generic entry points take the exact quotient as an argument; on every
carrier below it is `Hex.exactDiv`, and the carrier decides which instance
supplies it. Over `Rat` it divides. Over `ZMod64 p` it divides once
`HexPolyFp.PrimeField` (or `HexModArith.Field`) is imported and `p` has both
a `ZMod64.Bounds` instance (`0 < p < 2^31`) and a `ZMod64.PrimeModulus`
instance. Over `DensePoly F` for a field `F`, and over
`ZPoly`, it is exact polynomial division from `HexResultant.ExactDiv`. Over
`MvPoly` it is exact multivariate division from `HexMvGcd.Divide`, under a
monomial order (`IsMonomialOrder cmp`); its exact-division law, which the
correctness theorems use, also needs `LawfulGcdOps R`.

Over a polynomial ring the certified rank is the rank over the fraction field:
over `F(x)` for `DensePoly F`, over `ℚ(x)` for `ZPoly`, and the generic rank
over the rational function field for `MvPoly`. It need not be the rank at a
particular point. Specializing into a domain can only lower the rank. The rank
is unchanged at every specialization where the certificate's `denom` stays
nonzero ({ref "hex-rank-theory"}[below]), and can drop where `denom`
vanishes. In the example the polynomial matrix has rank `2` with
`denom = x`, and setting `x = 0` gives rank `1`.

```lean
open Hex Hex.Matrix

namespace HexRankChapterCarriers

private def Q : Hex.Matrix Rat 2 2 :=
  #m[1 / 2, 1 / 3; 1 / 4, 1 / 6]

#guard rankWith Hex.exactDiv Q = 1

private def x : DensePoly Rat :=
  .ofList [0, 1]

private def P :
    Hex.Matrix (DensePoly Rat) 2 2 :=
  #m[x, 0; 0, 1]

#guard rankWith Hex.exactDiv P = 2
#guard
  (rankCertWith Hex.exactDiv P).denom = x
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

The `rank` tactic targets `M.rank = r`, `r = M.rank`, `M.rank ≤ r` and
`r ≤ M.rank` (with `≥` for the mirror images) for a closed natural number
`r` and a closed `Fin`-indexed Mathlib matrix literal, written `!![…]`,
`Matrix.of ![…]`, `fun i j => …` or `Matrix.ofArray`, possibly behind
definitions, whose entries are closed integer or rational expressions that
evaluate to numerals. It produces a {name Hex.Matrix.RankWitness}`RankWitness`
at elaboration time, after scaling rational rows to integer rows. The kernel
must then identify the literal's entries with their evaluated numerals and
decide the comparison with `r`, so a true goal is closed when witness
production succeeds, the entries reduce to those numerals in the kernel, and
the comparison is kernel-decidable. Otherwise the tactic declines. By default
the kernel evaluates the packed checker `checkRankListPacked`, which computes
dot products on Kronecker-packed rows (one packed multiplication for each
modular dot product, four for each signed integer one), and derives
{name Hex.Matrix.checkRankList}`checkRankList` from it; `rank -packing`
evaluates `checkRankList` directly. Either way
{name HexMatrixTheory.rank_eq_of_checkList}`rank_eq_of_checkList` gives the
rank; for a rational matrix,
{name HexMatrixTheory.rank_eq_of_scaledRows}`rank_eq_of_scaledRows` transfers
it from the scaled integer rows.

```lean
example :
    (!![1, 2, 3, 4; 2, 4, 6, 8; 1, 0, 1, 0] :
      Matrix (Fin 3) (Fin 4) ℤ).rank = 2 := by
  rank
```

The tactic also handles entries in a quadratic integer ring `Zsqrtd d` with
an `IsDomain` instance, such as the Gaussian integers. Importing
`HexRankTheory.NumberFieldTactic`, which the `HexRankTheory` umbrella does not
import, adds matrices over a number field `PolyQuot p x` or `QAdjoin a`. The
defining polynomial must carry a checked irreducibility instance and reduce to
literal coefficients; for a `QAdjoin` presentation that does not reduce, build
the number with `AlgebraicNumber.ofNormalized`. The field instances are
scoped: write `open scoped Hex.PolyQuot.QAdjoinField`.

On these carriers the checker sees each row as integer polynomials in a
generator `x` with defining polynomial `f`. Number-field entries may have
rational coordinates; the handler first clears denominators row by row, which
does not change the rank. The witness is a
{name Hex.Matrix.PolyWitness}`PolyWitness`, checked by
{name Hex.Matrix.checkRankPoly}`checkRankPoly`. The lower-bound check works
modulo `f` and an integer modulus, after checking that the leading
coefficient of `f` is a unit modulo that modulus, which keeps the modular
quotient nontrivial even when `f` is not monic: the pivot block times the stored matrix is
lower triangular with unit diagonal in that modular quotient. The upper-bound
check works modulo `f` alone: for each entry `a` of a non-pivot row it verifies
`denom * a = dot z p + f * q` as an exact polynomial identity over `ℤ`, where `z` are the row's coefficients, `p` the matching column of the
pivot rows and `q` a stored quotient. A relation that holds only modulo an
integer would not bound the rank in characteristic zero.
{name HexMatrixTheory.PolyWitness.rank_eq_of_check}`rank_eq_of_check` turns a
passing check into the rank over a characteristic-zero domain containing a
root `x` of `f`, given a homomorphism to a nontrivial commutative ring in which
the modulus vanishes. For the quadratic carrier that domain is `Zsqrtd d`
itself. A number field has no homomorphism to a nontrivial ring of positive
characteristic, so the number-field handler applies the theorem to the
integral quotient `ℤ[X]/(f)` and transfers the rank to the field along its
injective embedding, which irreducibility and primitivity of `f` provide. The
kernel replays the check.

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
