# hex-rank-theory

Correspondence between the executable rank certificate of
[hex-rank](../../HexRank/SPEC/hex-rank.md) and Mathlib's `Matrix.rank`: a checked certificate
determines the rank over the domain itself, the rank is unchanged by
extension of scalars to any fraction field (`IsFractionRing`), the
producer's certificate checks, the producer's index sets are the row and
column rank profiles, and a Hex certificate and a Mathlib
`Echelon.Decomposition` each determine the other. The kernel certificate
of hex-rank determines the rank of a Mathlib integer matrix given as a
row list, and the `rank` tactic closes rank equalities and inequalities
on closed integer, rational, quadratic-integer and number-field literals. Dependencies are `HexRank`,
`HexBareissTheory`, `HexDeterminantTheory`, `HexMatrixTheory` and
`HexNumberFieldTheory` (the optional number-field handler), plus
Mathlib. The certificate shapes, the checkers, the Mathlib-free soundness
statements and the producers are in the computational SPEC and are not
restated here.

This library owns no runtime search, conformance driver or compiled
benchmark. Its proof-side surface, the `rank` tactic and its certificate
construction and kernel replay, uses representative example files under the
manifest's `bench/HexRankTheory/ProofProbe` root. CI builds them through
`HexRankTheoryProofProbe`: integer full/deficient/low-rank literals, rational
and quadratic full/deficient literals, and a number-field literal through the
optional `NumberFieldTactic` import.
The result declarations print their axiom dependencies; accepted proofs use
only `propext`, `Classical.choice` and `Quot.sound`. Ordinary correspondence
theorems and decidability instances use build-only correctness examples in
`HexRankTheory/Tests.lean` and the carrier tests.

Under [Phase 4](../../PLAN/Phase4.md), these CI builds are the required proof
track evidence. There is no compiled executable, tactic complexity verdict,
required timing sweep, comparator ratio or profile for this library. Representative integer and field-carrier examples below are built by CI.

Throughout, `e` is `HexMatrixTheory.matrixEquiv`, `A : Hex.Matrix R n m`,
`c : Hex.Matrix.RankCert R n m`, and `B`, `C`, `P`, `U`, `d`, `r` are as
in [hex-rank §The certificate](../../HexRank/SPEC/hex-rank.md#the-certificate).

## Headline correctness theorem

`HexMatrixTheory.checkRank_sound` in `Sound.lean` is the headline theorem of
hex-rank and this companion:

```lean
theorem checkRank_sound [CommRing R] [IsDomain R] [DecidableEq R]
    (h : Hex.Matrix.checkRank A c = true) : (e A).rank = c.rank
```

It states the post-condition of the library's trusted interface: over any
integral domain, a certificate accepted by `checkRank` determines
`Matrix.rank`, whatever produced it. Its mapped form `checkRank_sound_at`
(a ring homomorphism into a domain that keeps the denominator nonzero), with
the injective corollary `checkRank_sound_map`, is the form used for
specialisation. The consumers in hex-generic-rank and hex-sign-det, the
certificate branch of hex-modular-matrix, and the scalar transport
`rank_map_of_injective` (`Modular.lean`) used by the number-field handler go
through these statements.

The producer's contract is independently required public API:
`rankCertWith_check` (the producer's certificate checks), `rankWith_eq` and
its `Int` instance `Rank.rank_eq` (the unchecked rank is `Matrix.rank`), and
`exists_rankCert` (completeness of the certificate shape). The kernel
certificates check their own modular identities rather than a `RankCert`:
the integer `rank_eq_of_checkList` and the polynomial `rank_eq_of_check`
(through `rank_eq_of_modular`) are further public contracts, as are the rank
profile, `Echelon.Decomposition` and scalar-extension theorems, each stated in
its section.

## Transport

Over `[CommRing R]`, entrywise lemmas in the style of
`HexMatrixTheory.matrixEquiv_mul`:

```lean
theorem matrixEquiv_selectRows (A : Hex.Matrix R n m) (rows : Vector (Fin n) k) :
    e (Hex.Matrix.selectRows A rows) = (e A).submatrix rows.get id
theorem matrixEquiv_selectCols (A : Hex.Matrix R n m) (cols : Vector (Fin m) k) :
    e (Hex.Matrix.selectCols A cols) = (e A).submatrix id cols.get
theorem matrixEquiv_selectedSubmatrix (A : Hex.Matrix R n m)
    (rows : Vector (Fin n) k) (cols : Vector (Fin m) k) :
    e (Hex.Matrix.selectedSubmatrix A rows cols) = (e A).submatrix rows.get cols.get
```

together with the existing `matrixEquiv_smul` and `matrixEquiv_one` in
`HexMatrixTheory/Algebra.lean`. The two selection lemmas belong in
`HexMatrixTheory` (released, regenerated from this monorepo) beside
`matrixEquiv_mul`. `matrixEquiv_selectedSubmatrix` cannot, because
`selectedSubmatrix` is defined in `HexDeterminant/Minor.lean`, above
`HexMatrix`; it belongs in `HexDeterminantTheory`, is also specified by
[hex-determinantal-ideal-theory](../../SPEC/Libraries/hex-determinantal-ideal-theory.md),
and whichever of the two planned companions lands first adds it there.

With these, `checkRank A c = true` transports to three facts about
`M := e A : Matrix (Fin n) (Fin m) R`:

```text
d ≠ 0
(M.submatrix c.rows.get c.cols.get) * e c.adj = d • 1
d • M = (M.submatrix id c.cols.get) * (e c.adj * M.submatrix c.rows.get id)
```

## Soundness for `Matrix.rank`

Over `[CommRing R] [IsDomain R] [DecidableEq R]`:

```lean
theorem checkRank_sound (h : Hex.Matrix.checkRank A c = true) :
    (e A).rank = c.rank
```

Proof, from the pinned Mathlib's `Mathlib/LinearAlgebra/Matrix/Rank.lean`:

- **Lower bound.** From the second transported identity,
  `Matrix.det_mul` and `Matrix.det_smul` with `Matrix.det_one` give
  `det B · det (e c.adj) = d ^ r`, and `pow_ne_zero` in a domain gives
  `det B ≠ 0`. `Matrix.rank_of_det_ne_zero` gives `B.rank = r`, and
  `Matrix.rank_submatrix_le` gives `r = B.rank ≤ (e A).rank`.
- **Upper bound.** `d ∈ nonZeroDivisors R` by
  `mem_nonZeroDivisors_of_ne_zero`, so
  `Matrix.rank_smul_of_mem_nonZeroDivisors` gives `(d • M).rank = M.rank`.
  The third identity and `Matrix.rank_mul_le_left` give
  `(d • M).rank ≤ (M.submatrix id c.cols.get).rank`, and
  `Matrix.rank_le_card_width` bounds that by `Fintype.card (Fin r) = r`.
  The strong rank condition these lemmas assume is
  `commRing_strongRankCondition`
  (`Mathlib/LinearAlgebra/FreeModule/StrongRankCondition.lean`) from
  `IsDomain.toNontrivial`.

The boundary cases need no separate treatment. At `r = 0` the lower bound
is `0 ≤ rank` and the upper bound is `Matrix.rank_le_card_width` at width
`0`. At `n = 0` or `m = 0` both `Matrix.rank` and `c.rank` are `0`.

The same argument goes through a ring homomorphism into a domain whenever
its image of the certificate denominator is nonzero. The source need only be
a commutative ring:

```lean
theorem checkRank_sound_at [CommRing R] [CommRing S] [IsDomain S] [DecidableEq R]
    (φ : R →+* S) (h : Hex.Matrix.checkRank A c = true) (hd : φ c.denom ≠ 0) :
    ((e A).map φ).rank = c.rank
```

`φ.mapMatrix` preserves the two identities. The hypothesis `hd` gives the
remaining nonvanishing fact, so the two rank bounds apply over `S`. This is
the form used for polynomial specialisation. Injectivity supplies `hd` as a
corollary:

```lean
theorem checkRank_sound_map [CommRing R] [CommRing S] [IsDomain S] [DecidableEq R]
    (φ : R →+* S) (hφ : Function.Injective φ)
    (h : Hex.Matrix.checkRank A c = true) :
    ((e A).map φ).rank = c.rank
```

`checkRank_sound_map` derives `φ d ≠ 0` by injectivity and applies
`checkRank_sound_at`. `checkRank_sound` is the case
`φ = RingHom.id R`. Note the shape `(e A).map φ` rather than
`e (A.map φ)`: `HexMatrix` has no entrywise map today, and a consumer
holding a Mathlib matrix rewrites once.

## Scalar extension

```lean
theorem rank_map_eq [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Matrix (Fin n) (Fin m) R) :
    (M.map (algebraMap R K)).rank = M.rank
```

This is the one reusable scalar-extension theorem, parameterised by
`IsFractionRing R K` (`Mathlib/RingTheory/Localization/FractionRing.lean`,
an abbreviation for `IsLocalization (nonZeroDivisors R) K`), so that a
consumer is not forced through `FractionRing R`: `Rat.isFractionRing :
IsFractionRing ℤ ℚ` (same file) and the instance
`IsFractionRing K[X] (RatFunc K)` (`Mathlib/FieldTheory/RatFunc/Basic.lean`)
apply directly, and `FractionRing R` is one more instance. The pinned
Mathlib has no `Matrix.rank_map` and no statement relating `Matrix.rank`
over a domain to `Matrix.rank` over a fraction field; the closest are
`IsFractionRing.finrank_right_eq` and `IsLocalization.finrank_eq`
(`Mathlib/LinearAlgebra/Dimension/Localization.lean`), which are about a
module already over the fraction field and do not mention matrices.

Proof, through the certificate. Every domain has an exact quotient
classically: `quot a b := if h : ∃ q, a = q * b then Classical.choose h else 0`
satisfies `quot (a * b) b = a` for `b ≠ 0` by `mul_right_cancel₀`. With
`Classical.decEq R` and `IsDomain.toNontrivial`, `rankCertWith_check`
below gives a certificate `c` for `e.symm M` that checks. Then
`checkRank_sound` gives `M.rank = c.rank`, and `checkRank_sound_map` at
`φ = algebraMap R K`, injective by `IsFractionRing.injective`, gives
`(M.map φ).rank = c.rank`. The certificate is used as a proof device and
never computed.

Two consequences worth stating as corollaries:

```lean
theorem rank_map_eq_rank_fractionRing [CommRing R] [IsDomain R] (M : Matrix (Fin n) (Fin m) R) :
    (M.map (algebraMap R (FractionRing R))).rank = M.rank
theorem rank_eq_ratFunc_rank' [Field F] (M : Matrix (Fin n) (Fin m) (Polynomial F)) :
    (M.map (algebraMap (Polynomial F) (RatFunc F))).rank = M.rank
```

The second makes `HexPolySmithTheory.rank_eq_ratFunc_rank` a statement
about `Matrix.rank` over `Polynomial F` itself, and identifies `snfRank`
with `rankWith Hex.exactDiv` over `DensePoly F` through `polyMatrixEquiv`
and `rankWith_eq` below.

A direct proof through `IsLocalizedModule` (the `K`-span of the columns of
`M.map φ` as the localisation of the `R`-span of the columns of `M`) is
possible and would not need the producer. It is not required, and the
certificate route reuses theorems this library proves anyway.

## Producer correctness

Over `[CommRing R] [DecidableEq R] [Nontrivial R]` with
`(quot : R → R → R) (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)`.
`HexMatrixTheory.isDomain_of_quot` (`HexBareissTheory/Bareiss.lean`)
supplies the `IsDomain R` instance inside every proof.

```lean
theorem rowReduceWith_spec (A : Hex.Matrix R n m) :
    let D := Hex.Matrix.rowReduceWith quot A
    let B := (e A).submatrix D.profile.rows.get D.profile.cols.get
    D.denom = B.det ∧
    (∀ k : Fin D.profile.rank,
      (e D.matrix) (D.profile.rows.get k) = (B.adjugate * (e A).submatrix D.profile.rows.get id) k) ∧
    (∀ i, i ∉ D.profile.rows.toList → (e D.matrix) i = 0)
theorem rankCertWith_check (A : Hex.Matrix R n m) :
    Hex.Matrix.checkRank A (Hex.Matrix.rankCertWith quot A) = true
theorem rankWith_eq (A : Hex.Matrix R n m) :
    Hex.Matrix.rankWith quot A = (e A).rank
theorem Rank.rank_eq (A : Hex.Matrix Int n m) :
    Hex.Matrix.rank A = (e A).rank
theorem exists_rankCert [CommRing R] [IsDomain R] [DecidableEq R] (A : Hex.Matrix R n m) :
    ∃ c : Hex.Matrix.RankCert R n m, Hex.Matrix.checkRank A c = true
```

`exists_rankCert` is completeness with no quotient hypothesis: the
classical exact quotient of [Scalar extension](#scalar-extension) and
`rankCertWith_check` supply the witness. The adjugate argument of
[hex-rank §Completeness](../../HexRank/SPEC/hex-rank.md#completeness) is an alternative proof
that does not go through the producer.

`rowReduceWith_spec` is proved by induction along the column loop with the
invariant of
[hex-rank §Exactness and producer correctness](../../HexRank/SPEC/hex-rank.md#exactness-and-producer-correctness):
after `k` pivots with block `B_k` and `p = B_k.det`, the pivot rows of the
state are `B_k.adjugate * P_k` and each non-pivot row `i` is
`p • A[i, :] − A[i, cols] * (B_k.adjugate * P_k)`. The pivot step first
identifies the new pivot with `B_{k+1}.det` by the bordered-determinant
identity `det [[B_k, u], [vᵀ, x]] = x · det B_k − vᵀ * B_k.adjugate * u`
(Laplace expansion along the last row, `Matrix.det_succ_row` and
`Matrix.adjugate_apply`), so that `B_{k+1}` is nonsingular, and then
verifies the update against the invariant by left-multiplying by
`B_{k+1}` and cancelling the nonzero scalar `B_{k+1}.det` in a domain,
using `Matrix.mul_adjugate` (`Mathlib/LinearAlgebra/Matrix/Adjugate.lean`).
Those are the only determinant facts used. That equality is what turns each
`quot (…) prev` into the primed invariant value through `hquot`, so
exactness of every division is a consequence of the invariant and not a
separate hypothesis. The skip step changes nothing. `denom = B.det` is the
invariant's `prev = p` at the end. No Desnanot-Jacobi or Sylvester
identity is used, and `HexMatrixTheory.desnanot_jacobi_borderedMinor` is
not imported for this proof.

`rankCertWith_check` applies `rowReduceWith_spec` to the pass over `A`
(for `rows`, `cols`) and to the pass over `[B | 1]` (for `adj` and
`denom`): the second pass has every column a pivot column and every row a
pivot row in some order `π`, its reported pivot rows restricted to the
right block are `(B.submatrix π id).adjugate * (1 : Matrix).submatrix π id`,
which is `sign π • B.adjugate` by `Matrix.adjugate_mul_distrib` and the
adjugate of a permutation matrix, and its `denom` is
`(B.submatrix π id).det = sign π • B.det`. The three identities then hold
with the common sign. Identity 3 for a non-pivot row is the "non-pivot
rows are zero" clause of the first pass, read as
`p • A[i, :] = A[i, cols] * (B.adjugate * P)`.

`rankWith_eq` follows from the same row-reduction invariant: the reported
rank is the size of a nonsingular pivot block that every row of `A` depends
on, which gives `Matrix.rank` by the two bounds of
[Soundness](#soundness-for-matrixrank). `Rank.rank_eq` is its instance at `quot := HexArith.Int.exactDiv`,
`hquot := Int.mul_ediv_cancel`.

### The rank profile

Over `[CommRing R] [IsDomain R]`, for `M : Matrix (Fin n) (Fin m) R`, define
the two profiles as predicates on index lists:

```lean
def IsColRankProfile (M : Matrix (Fin n) (Fin m) R) (J : List (Fin m)) : Prop :=
  ∀ j, j ∈ J ↔ (M.submatrix id (Fin.castLE (Nat.succ_le_of_lt j.isLt))).rank
                = (M.submatrix id (Fin.castLE j.isLt.le)).rank + 1
def IsRowRankProfile (M : Matrix (Fin n) (Fin m) R) (I : List (Fin n)) : Prop :=
  ∀ i, i ∈ I ↔ (M.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) id).rank
                = (M.submatrix (Fin.castLE i.isLt.le) id).rank + 1

theorem rowReduceWith_cols_eq_colProfile (A : Hex.Matrix R n m) :
    IsColRankProfile (e A) (Hex.Matrix.rowReduceWith quot A).profile.cols.toList
theorem rowReduceWith_rows_eq_rowProfile (A : Hex.Matrix R n m) :
    IsRowRankProfile (e A) (Hex.Matrix.rowReduceWith quot A).profile.rows.toList
```

(`Fin.castLE` embeds the first `j` or `j + 1` indices.) Both are proved
from `rowReduceWith_spec` and `checkRank_sound`: column `j` is a pivot
column exactly when the reduced form has a nonzero entry in column `j` in
some non-pivot row at the moment column `j` is scanned, and that is
exactly when the rank of the first `j + 1` columns exceeds the rank of the
first `j`. The row statement is the argument in
[hex-rank §The rank profile](../../HexRank/SPEC/hex-rank.md#the-rank-profile), formalised as:
the chosen pivot row at each step is the least-index non-pivot row with a
nonzero eliminated entry, and every smaller-index non-pivot row with a
nonzero eliminated entry would have been chosen first, so the chosen row
is not in the span of the rows before it. Neither theorem is needed for
`Rank.rank_eq`; they are what makes `rankProfileWith` an API rather than an
implementation detail.

## Relation to `Echelon.Decomposition`

The pinned Mathlib's certificate
(`Mathlib/LinearAlgebra/Matrix/Echelon/Decomposition.lean`, namespace
`Echelon`, over `[Fintype m] [LinearOrder m] [Finite n] [LinearOrder n]
[CommRing R]`) is a predicate on its data:

```lean
structure Decomposition (A : Matrix m n R) (L : Matrix m m R) (σ : Equiv.Perm m)
    (pivot : m → WithTop n) : Prop where
  isPivotedBy : (L * (A.submatrix σ id)).IsPivotedBy pivot
  L_lowerTriangular : L.IsLowerTriangular
  L_diag_ne_zero (i : m) : L.diag i ≠ 0
```

with `Decomposition.rank_eq : A.rank = #{i | pivot i ≠ ⊤}` under
`[IsDomain R]`. Its checker is the `Decidable (A.IsPivotedBy l)` instance of
`Mathlib/LinearAlgebra/Matrix/Echelon/Pivot.lean`, run by `decide` in the
kernel on the product `L * A.submatrix σ id` (`certifyCondition` in
`Mathlib/Tactic/Echelon/Bareiss.lean`). It carries a square transform on
the rows and no minor; the Hex certificate carries an `r × r` adjugate
and no transform. Neither is a projection of the other: the forward
adapter below takes the `r × r` transform `T` of the pivot rows as input,
and the reverse direction goes through certificate completeness. The
adapters live in
`HexRankTheory/Decomposition.lean`, with `e := matrixEquiv`.

**From a Hex certificate.** The rows of a certificate passing identity 2
with `denom ≠ 0` are distinct over every commutative ring: two equal rows of
`B` give two equal rows of `denom • 1`. Its columns need not be: over
`ℤ[x, y]/(x², y²)` the certificate of
[hex-rank §Shape](../../HexRank/SPEC/hex-rank.md#shape) on `[[x, x], [y, y]]`
has `cols = [0, 0]` and checks. A checked certificate alone also does not
determine a `Decomposition`, because `checkRank` accepts index sets that
no echelon form has: on `A = [[1, 1]]` the certificate
`rows = [0], cols = [1], denom = 1, adj = [[1]]` checks, but no echelon
form of `A` has its pivot in column `1`; and on `B = [[0, 1], [1, 0]]`
(whose canonical certificate has `rows = [1, 0]`) no lower triangular `T`
with nonzero diagonal makes `T * B` upper triangular with nonzero diagonal,
since the `(1, 0)` entry of `T * B` is the `(1, 1)` entry of `T`. The
adapter therefore takes, besides the certificate, a lower triangular
transform `T` of the pivot block together with the echelon condition it
has to produce, which also forces `c.cols` strictly increasing:

```lean
theorem RankCert.rows_injective (h : Hex.Matrix.checkRank A c = true) :
    Function.Injective c.rows.get
noncomputable def RankCert.perm (h : Hex.Matrix.checkRank A c = true) : Equiv.Perm (Fin n)
noncomputable def RankCert.transform (h : Hex.Matrix.checkRank A c = true)
    (T : Matrix (Fin c.rank) (Fin c.rank) R) : Matrix (Fin n) (Fin n) R
theorem RankCert.decomposition (h : Hex.Matrix.checkRank A c = true)
    (T : Matrix (Fin c.rank) (Fin c.rank) R) (hT : T.IsLowerTriangular)
    (hTd : ∀ i, T.diag i ≠ 0)
    (hTP : (T * (e A).submatrix c.rows.get id).IsPivotedBy (fun k => ↑(c.cols.get k))) :
    Echelon.Decomposition (e A) (RankCert.transform h T) (RankCert.perm h)
      (Decomposition.pivot c.cols.get)
theorem RankCert.decomposition_pivot_card (h : Hex.Matrix.checkRank A c = true) :
    #{i | Decomposition.pivot c.cols.get i ≠ ⊤} = c.rank
```

over `[CommRing R] [DecidableEq R]`, no domain hypothesis, with

```text
σ     := the permutation moving c.rows to positions 0 … r - 1 in order
L i   := row i of T on the pivot block, for i < r
L i   := -(M[σ i, c.cols] * e c.adj) on the pivot block and d at i, for i ≥ r
pivot := fun i => if i < r then ↑(c.cols.get i) else ⊤
```

`L` is block lower triangular with triangular diagonal blocks and diagonal
entries the diagonal of `T` and `d`, all nonzero. The first `r` rows of
`L * M.submatrix σ id` are `T * (M.submatrix c.rows.get id)`, pivoted at
`c.cols` by `hTP`. The remaining rows are
`d • M[σ i, :] − M[σ i, cols] * (e c.adj * P)` for `i ≥ r`, which is `0` by
identity 3 at row `σ i`.
Existence is then a statement about the producer's certificates, not about
arbitrary checked ones:

```lean
theorem exists_decomposition [CommRing R] [IsDomain R] (A : Hex.Matrix R n m) :
    ∃ L σ pivot, Echelon.Decomposition (e A) L σ pivot
theorem exists_decomposition_of_checkRank [IsDomain R]
    (h : Hex.Matrix.checkRank A c = true) :
    ∃ L σ pivot, Echelon.Decomposition (e A) L σ pivot ∧ #{i | pivot i ≠ ⊤} = c.rank
```

Both are in `HexRankTheory/Echelon.lean`. The first is proved on
`rowReduceWith quot A` for the classical quotient. Let `ρ` and `γ` be its
pivot rows and columns and `S_k` the state just before column `γ k` is
scanned. By the loop invariant, row `ρ k` of `S_k` is
`d_k • A[ρ k] - A[ρ k, γ<k] * adjugate B_k * P_k` with `d_k = det B_k ≠ 0`:
zero before column `γ k` and nonzero at it. A non-pivot row of the final
state is zero. Ordering the rows as `ρ 0, …, ρ (r - 1)` and then the
non-pivot rows, these combinations are the rows of a lower triangular `L`
with nonzero diagonal and `L * A.submatrix σ id` is pivoted at `γ`. The
second is the first together with `Decomposition.rank_eq` and
`checkRank_sound`, and does not go through the given certificate's index
sets.

The same invariant fixes the producer's normalisation: with an exact
quotient over a nontrivial ring, the second pass over `[B | 1]` picks its pivot rows in the order
`0, 1, …, r - 1`, since the eliminated entry of row `k` before column `k` is
the leading `(k + 1) × (k + 1)` minor of `B`, nonzero because `B`'s rows are
in elimination order. So

```lean
theorem rankCertWith_denom (hquot : ∀ a b : R, b ≠ 0 → quot (a * b) b = a)
    (h1 : (1 : R) ≠ 0) (A : Hex.Matrix R n m) :
    (rankCertWith quot A).denom = (e (selectedSubmatrix A (rankCertWith quot A).rows
      (rankCertWith quot A).cols)).det
theorem rankCertWith_adj (hquot) (h1) (A : Hex.Matrix R n m) :
    e (rankCertWith quot A).adj = (e (selectedSubmatrix A (rankCertWith quot A).rows
      (rankCertWith quot A).cols)).adjugate
```

`T` is an input because this library does not compute it: it is the
transform of a below-only fraction-free pass over `B`, which
`Hex.Matrix.bareissNoPivotWith` performs without reporting. The
executable adapter that produces `T`, and the `bareiss_ext` model that
lets Hex's producer feed `norm_rank` directly, are follow-ups of this
library under [SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md).

**From a Decomposition.** A decomposition determines the rank by
`Decomposition.rank_eq`, and `exists_rankCert` with `checkRank_sound`
supplies a checking certificate of that rank:

```lean
theorem exists_rankCert_of_decomposition [IsDomain R]
    (hD : Echelon.Decomposition (e A) L σ pivot) :
    ∃ c : Hex.Matrix.RankCert R n m,
      Hex.Matrix.checkRank A c = true ∧ c.rank = #{i | pivot i ≠ ⊤}
```

An executable conversion reads the certificate off the decomposition
instead. With `r := #{i | pivot i ≠ ⊤}`, the rows with a pivot are the
first `r` rows of `L * M.submatrix σ id` (`IsPivotedBy.monotone`), so
`rows := (σ 0, …, σ (r - 1))` and `cols :=` the pivot columns in
order. The `r × r` block of `M.submatrix σ id` at those positions is
`(L.submatrix (first r) (first r))⁻¹ * (echelon block)` over the fraction
field, a product of a lower triangular and an upper triangular matrix
with nonzero diagonals, so its determinant is nonzero. Then
`d := B.det`, `adj := B.adjugate`, and the three identities hold by
`Matrix.mul_adjugate` and the argument of
[hex-rank §Completeness](../../HexRank/SPEC/hex-rank.md#completeness).
It runs `rankCertWith`'s second pass on `[B | 1]` for
`adj` and `denom`, with `rows`, `cols` read off the decomposition; it is
one `O(r³)` pass and no elimination of `A`.

## Kernel certificate

`HexRankTheory/Kernel.lean` proves the kernel certificate of
[hex-rank §The kernel certificate](../../HexRank/SPEC/hex-rank.md#the-kernel-certificate) sound
for `Matrix.rank` over `ℤ`, stated on the Mathlib matrix of a row list
(`ofLists`, from the literal layer of
[hex-matrix-theory](../../HexMatrixTheory/SPEC/hex-matrix-theory.md#matrix-literals)):

```lean
theorem rank_eq_of_checkList (n m) (L) (c : RankWitness)
    (h : checkRankList n m L c = true) : (ofLists n m L).rank = c.rank
theorem rank_eq_of_checkList' (A : Matrix (Fin n) (Fin m) ℤ) (L) (c)
    (hA : A = ofLists n m L) (h : checkRankList n m L c = true) : A.rank = c.rank
theorem rank_le_of_checkList' … (hr : c.rank ≤ r) : A.rank ≤ r
theorem le_rank_of_checkList' … (hr : r ≤ c.rank) : r ≤ A.rank
```

A literal `!![…]` is *definitionally* `ofLists n m [[…], …]` of its own
entry expressions, one unfolding per entry; `hA` is `rfl`, and the kernel
never evaluates an entry through `Matrix.of` and `vecCons` inside the
arithmetic. This matters: reading the entries of a `16 × 16` literal by
kernel evaluation of `A i j` costs about `200 ms`, more than the whole
certificate check, while the definitional identification costs `6 ms`; the
`fun i j => …` and `Matrix.ofArray` forms take the `200 ms` route.

The proof follows `rank_eq_of_cert`. Lower bound: with `B` the pivot block
`A.submatrix rows cols` and `V̄` the matrix of `vt` over `ZMod modulus`
(entries missing from a column are zero, entries past the block width are
ignored), the product `B.map Int.cast * V̄` is lower triangular with unit
diagonal (`Matrix.IsLowerTriangular`,
`det_of_isLowerTriangular`), so its determinant is `1`, `det B` is nonzero
in `ZMod modulus` (`Int.cast_det`, nontrivial since `modulus ≥ 2`) and so
in `ℤ`; then `rank_of_det_ne_zero` and `rank_submatrix_le`. Upper bound:
for every row `i` there are coefficients `w` with `denom * A i j =
Σ_l w l * A (rows l) j`, from the pivot rows themselves or from the
consumed `z` row, so `denom • A = W * A.submatrix rows id` for `W` built
from the chosen coefficients (`Classical.choose`, no injectivity of
`rows` needed), and `rank_smul_of_mem_nonZeroDivisors`, `rank_mul_le_right`,
`rank_le_card_height`. The bridge from lists to sums is
`dotNat_eq_sum`, `combo_getD` and `rowsCheck_spec`, each by induction on
the list the checker recurses on, and `pickCols_eq`, which identifies the
one-pass read of the pivot block with indexed reads for strictly
increasing pivot columns (`strictInc_iff`).

The packed checker of
[hex-rank §Packed evaluation](../../HexRank/SPEC/hex-rank.md#packed-evaluation)
is sound through `checkRankList_of_packed`: `packRow` is `Nat.ofDigits`
at `2^W` (`packRow_eq_ofDigits`, `packCol_eq` for the Horner loop), the
product of two packed lists is `ofDigits` of their convolution
(`ofDigits_conv`), a convolution coefficient of rows with entries below
`M` is at most `r · M²` (`conv_getD_le`), digit `k` of an `ofDigits` with
digits below the base is read off by division and remainder
(`ofDigits_digit`), and the coefficient `r − 1` of a row against a
reversed column is their dot product (`dotNat_eq_conv_reverse`); hence
`dotPacked_eq`, `lowerCheckPacked_eq` and the implication; the upper
bound's `rowSpanPacked_spec` and `rowsCheckPacked_imp` reduce the packed
span check to `combo_getD` through `dotIntPacked_eq` and the columns of the
pivot rows (`columns_bound`, `dotInt_eq_sum_right`); and
`rank_eq_of_checkListPacked'` with its `≤`/`≥` forms are the plain
theorems after the implication.

## The `rank` tactic

`HexRankTheory/Tactic.lean` declares the non-reserved tactic keyword
`rank`, closing

```text
A.rank = r      r = A.rank
A.rank ≤ r      r ≥ A.rank
r ≤ A.rank      A.rank ≥ r
```

for `A : Matrix (Fin n) (Fin m) ℤ` a closed literal in one of the four
syntaxes of the literal layer of `hex-matrix-theory` (`!![…]`,
`Matrix.of ![…]`, `fun i j => …`, `Matrix.ofArray xs h`), possibly behind
definitions (unfolded within a small budget), and
`r` a closed natural number compared in the ordinary order on `Nat`.
Entries are closed integer expressions that `norm_num` evaluates and that
the kernel reduces to their numerals: numerals and arithmetic on them
(`1 - 1` is accepted). The row list `L` holds the numerals; a numeral
entry of the literal is the same expression, so the identification is
`rfl` at no cost, and any other entry is reduced once by the kernel.

The tactic takes the shared configuration structure
`HexMatrixTheory.KernelConfig` as an `optConfig` (`rank -packing`,
`rank (config := { packing := false })`; the default is packed), and is
configured in no other way. It evaluates the entries with Mathlib's
`evalRatEntry`, runs the compiled `Hex.Matrix.rankWitness`, quotes the
witness with `toExpr`, and builds
`rank_eq_of_checkListPacked' A L c W k rfl (of_decide_eq_true rfl)`, or
`rank_eq_of_checkList' A L c rfl (of_decide_eq_true rfl)` with packing
off, composed
with a kernel-decided comparison of `c.rank` with `r`; the whole proof is
added as an auxiliary lemma on the closed target (`addClosedProof` of the
literal layer, with asynchronous checking off) so the kernel checks it
exactly once, with no elaborator type check first, and the tactic sees a
rejection.
Outcomes follow the protocol of [SPEC/matrix-tactics.md](../../SPEC/matrix-tactics.md).
Before evaluating entries or producing a certificate, the handler classifies
a goal outside the rank comparisons, a matrix or bound with free variables
or unresolved metavariables, a carrier outside the integer/rational fragment, and an unrecognized
literal (including a `vecCons` chain not ending in `vecEmpty`) as
`notApplicable`, throwing `throwUnsupportedSyntax`. A last-resort handler
repeats only classification and reports `rank: not applicable: …` with its
reason. It is registered **before** the numeric handler, so Lean's reverse
registration order tries it **after** the numeric one. Later extensions
register on the same syntax kind, use `@[no_fallback]` for their own errors,
and delegate with `throwUnsupportedSyntax` outside their fragments.
The numeric handler has `@[no_fallback]`, so ordinary errors cannot fall
through and be hidden by another handler, while unsupported syntax still
delegates. Entry evaluation and budget errors retain their diagnostics;
a producer failure is declined with its reason. Such a capability decline
is an ordinary error: `rank` has no internal fallback for it;
a false target is reported with the certified rank before any
proof is built; a rejection by the kernel is diagnosed by evaluating the
bound, the certificate check and the identification of the literal in
turn, and reported as a false target, a producer bug, or an entry the
kernel cannot reduce. Accepted theorems depend on `propext`,
`Classical.choice` and `Quot.sound` only.

Representative example files under `bench/HexRankTheory/ProofProbe` exercise
full and deficient integer ranks and rational, quadratic and number-field
carriers. CI builds them through `HexRankTheoryProofProbe` on every PR. These
examples and the ordinary library/conformance tests establish correctness; this
proof surface has no paired timing decision, timing ladder, absolute build-time
gate, profile or headline-report requirement. The computational owner's
LeanBench obligations remain separate.

### Additional entry models

| Carrier | Exact model | Modular model | Import |
| --- | --- | --- | --- |
| `ℚ` | clear positive row denominators to `Int` | existing `ZMod M` witness | `HexRankTheory` |
| `Zsqrtd d`, with `IsDomain` | integer coefficient lists modulo `X² − d` | the same polynomial quotient over `ZMod M` | `HexRankTheory` |
| `PolyQuot p x`, including `QAdjoin a` | clear rational-coordinate row denominators to integer polynomial lists | `AdjoinRoot (C u * p mod M)`, where `u` inverts the leading coefficient | `HexRankTheory.NumberFieldTactic` |

Rationals reuse `DetWitness.scaledRows` and the existing integer checker.
`rank_eq_of_scaledRows` identifies the cleared matrix with a diagonal
multiple of the original, proves the diagonal determinant nonzero, and
uses rank invariance under the injection `ℤ → ℚ`.

The polynomial checker is described in the computational SPEC. Its
soundness theorem `PolyWitness.rank_eq_of_check` is parametrised by a ring
homomorphism to any nontrivial commutative ring. It requires only a domain
of characteristic zero for the source and the defining polynomial relation
at the chosen generator. `rank_eq_of_modular` contains the underlying
matrix argument; `rank_map_of_injective` transports rank along any
injective homomorphism between domains.

For `Zsqrtd d`, `Zsqrtd.lift` supplies the reduction homomorphism and
`Zsqrtd.dmuld` supplies the source relation. The frontend requires a
synthesizable `IsDomain (Zsqrtd d)` instance. Transport into a quadratic
field uses `rank_map_of_injective` with its embedding.

For a number field, there is no homomorphism from the characteristic-zero
field to a nontrivial finite-characteristic ring. The source of reduction
is instead `AdjoinRoot p` over `Int`. Primitivity and irreducibility of
`p`, via Gauss's lemma, make its evaluation homomorphism into `PolyQuot p x`
injective. The defining polynomial need not be monic: its leading
coefficient must be a unit modulo the selected modulus. The normalized
modular polynomial is monic of positive degree, proving the target
quotient nontrivial without primality or modular irreducibility.

The optional frontend evaluates canonical rational coefficient lists,
clears all denominators in each matrix row, and certifies the resulting
integer polynomial rows. `rank_eq_scaled` checks positive row scales and
one entrywise identity over the executable field before using the integral
certificate. No field arithmetic occurs inside the rank checker. Open
`Hex.PolyQuot.QAdjoinField` for the scoped field instances. The ordinary
umbrella does not import this optional number-field dependency.

The defining polynomial must reduce to literal coefficients. For `QAdjoin`,
`AlgebraicNumber.ofNormalized` is the checked constructor for this purpose:
it stores the supplied polynomial directly, with its canonical isolation
obtained from `ofNormalized?` and an explicit success proof. The companion's
`AlgebraicNumber.ofNormalized?_isSome` supplies that proof. A value built by
`rootNear` hides a root search behind an irreducible definition. The handler
first requires the defining polynomial to reduce to a constructor and its
quoted coefficient data, with a local limit of 20,000 heartbeats (or the
smaller ambient limit). It declines presentations that fail this check before
invoking the kernel; use the checked constructor for such presentations.

Tests include quadratic and cubic presentations, a nonmonic primitive
polynomial, fractional coordinates, empty and rectangular shapes, and forged
lower/upper certificates. The carrier examples build in CI with ordinary kernel replay.

Closed carrier proofs use the literal layer’s `addClosedProof`, avoiding a
preliminary elaborator type check. Proofs that depend on local instances are
closed by `mkAuxTheorem` before insertion.

Each handler obtains an equality and derives bounds with `Eq.le`, `Eq.ge`
and transitivity, using a kernel-decided comparison of natural numbers.

Rank goals on `Hex.Matrix` inputs are a later obligation of this
library; the witness cannot certify the executable's own value without a Mathlib-free
rank theory.

## Decidability

```lean
instance (A : Matrix (Fin n) (Fin m) ℤ) (r : Nat) : Decidable (A.rank = r)
```

by `Rank.rank_eq` at `e.symm A`, in the style of hex-berlekamp-theory's
`Decidable (Irreducible f)`. This is the instance
[hex-modular-matrix](../../HexModularMatrix/SPEC/hex-modular-matrix.md) planned for its `rank`, now
supplied here with the direct algorithm; the multi-modular route may
later replace the computation behind it without changing the statement.
A generic instance for every carrier with an executable exact quotient is
not declared, because the quotient is a function argument and not an
instance; a carrier consumer writes the one-line
`decidable_of_iff (rankWith quot A = r)` with `rankWith_eq`.

## Mathlib inventory

Checked against the pinned Mathlib, `v4.34.0-rc2` (Mathlib commit
`85e3a25e006c35636f0e53b0e9296caca2685bc0`), by file path:

- `Mathlib/LinearAlgebra/Matrix/Echelon/Decomposition.lean`:
  `Echelon.Decomposition` and `Echelon.Decomposition.rank_eq`, the only
  declarations in the file, over `[CommRing R] [IsDomain R]`.
- `Mathlib/LinearAlgebra/Matrix/Echelon/Pivot.lean`: `Matrix.IsPivotedBy`,
  `Matrix.IsPivotedBy.rank_eq`, `Matrix.IsPivotedBy.monotone`, and the
  `Decidable (A.IsPivotedBy l)` instance.
- `Mathlib/Tactic/NormRank.lean` and `Mathlib/Tactic/Echelon/{Core,Bareiss,Rat,Zsqrtd,Parsing}.lean`:
  `norm_rank`, `eval_rank`, `certifyCondition`, `bareissDecomp`,
  `BareissExt`, `bareiss_ext`. The elimination invariant there is not a
  theorem; only the final certificate is kernel-checked.
- `Mathlib/LinearAlgebra/Matrix/Rank.lean`: `Matrix.rank`,
  `rank_of_det_ne_zero`, `rank_submatrix_le`, `rank_mul_le_left`,
  `rank_le_card_width`, `rank_smul_of_mem_nonZeroDivisors`,
  `rank_mul_eq_left_of_det_ne_zero`, `rank_mul_eq_right_of_det_ne_zero`.
- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`: `det_mul`,
  `det_smul`, `det_one`, `RingHom.map_det`.
- `Mathlib/LinearAlgebra/Matrix/Adjugate.lean`: `adjugate`,
  `mul_adjugate`, `adjugate_mul`, `adjugate_mul_distrib`.
- `Mathlib/RingTheory/Localization/FractionRing.lean`: `IsFractionRing`
  (an `abbrev` for `IsLocalization (nonZeroDivisors R) K`),
  `IsFractionRing.injective`, `IsFractionRing.to_map_eq_zero_iff`,
  `Rat.isFractionRing`, `FractionRing`.
- `Mathlib/FieldTheory/RatFunc/Basic.lean`: the instance
  `IsFractionRing K[X] (RatFunc K)`.
- `Mathlib/LinearAlgebra/Dimension/Localization.lean`:
  `IsLocalization.finrank_eq`, `IsFractionRing.finrank_right_eq`, about
  modules over the fraction field, not matrices.
- **Absent.** `Matrix.rank_map`, any lemma relating `Matrix.rank A` to
  `Matrix.rank (A.map (algebraMap R K))`, any "rank equals the largest
  nonzero minor" lemma, any rank lemma parameterised over a `RingHom`,
  and any statement about the generic rank of a polynomial matrix.
  `rank_map_eq` and `checkRank_sound_map` are therefore new, and if
  Mathlib gains either, this library should state agreement with it
  rather than a second copy.

An implementer must re-run these searches when the Mathlib pin moves.

## Tests

`HexRankTheory/Tests.lean`, build-only:

- `checkRank_sound` on a closed `Hex.Matrix ℤ 3 4` of rank `2` with a
  hand-written certificate, the check discharged by `decide +kernel`,
  concluding `(e A).rank = 2`;
- `Rank.rank_eq` on the same matrix through `Hex.Matrix.rank`, and the
  `Decidable (A.rank = r)` instance on its Mathlib form by `decide`;
- `rank_map_eq` instantiated at `IsFractionRing ℤ ℚ` and at
  `IsFractionRing ℚ[X] (RatFunc ℚ)`, to check the instances resolve
  without going through `FractionRing`;
- `RankCert.decomposition` and `RankCert.decomposition_pivot_card` on the
  `3 × 4` example with `T = [[1, 0], [-1, 1]]`,
  `exists_decomposition_of_checkRank` on `[[1, 1]]` with its column-`1`
  certificate, and `exists_rankCert_of_decomposition` on a symbolic
  `2 × 3` matrix, to check that the hypotheses are stated in the form a
  consumer has;
- the examples of §Relation to `Echelon.Decomposition`: on `[[1, 1]]` the
  column-`1` certificate checks while every decomposition has its pivot
  elsewhere; on `[[0, 1], [1, 0]]` the canonical rows are `[1, 0]` and the
  `(1, 0)` entry of `T * B` is `T 1 1`; and over `ℤ[x, y]/(x², y²)` (as
  `TSeries (TSeries ℤ 2) 2`) the certificate with `cols = [0, 0]` checks,
  its columns are not injective and its rows are;
- the `rank` tactic in every orientation on the `3 × 4` example, on
  `!![…]` with a compound entry, on `Matrix.of ![…]`, `fun i j => …` and
  `Matrix.ofArray` literals, on the empty shapes,
  on a `16 × 16` full-rank and a `32 × 32` rank-`2` literal, and its
  messages on a false target, a symbolic matrix, an unsupported carrier and a
  closed non-literal (`#guard_msgs`);
- numeric-first dispatch to a test stub for open matrices and bounds, other
  carriers, unrecognized literals and unrelated goals, with the handler order
  asserted explicitly; numeric successes and false-target errors precede the
  stub, and last-resort messages are checked without the stub.

These are not an independent oracle. The conformance stream of `HexRank`
is.
