/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

-- Import the proved compiler replacement before compiling these entry points.
-- Importing it only in the umbrella leaves their generated code on Reduce.
public import HexRank.ReduceImpl

public section

/-!
Entry points of the rank producer.

`rankCertWith` runs `rowReduceWith` on `A` to obtain the pivot rows and
columns, forms `[B | 1]` for the pivot block `B`, runs `rowReduceWith` on it,
and reads the adjugate of `B` off the right block of the pivot rows of that
second pass, with its `denom`. `rankWith` and `rankProfileWith` are unchecked
and fast; `certifyRankWith` returns the certificate together with its check.
-/

namespace Hex.Matrix

universe u

variable {R : Type u} {n m : Nat}

/-- The rank profile: pivot rows in elimination order, pivot columns
increasing. Unchecked. When `quot` is an exact quotient
(`quot (a * b) b = a` for `b ≠ 0`, over a nontrivial commutative ring, which
forces a domain), the companion
proves the set of pivot rows is the row rank profile and the pivot columns
are the column rank profile (`rowReduceWith_rows_eq_rowProfile`,
`rowReduceWith_cols_eq_colProfile`); `rankCertWith_check` with soundness
gives their number. -/
@[expose]
def rankProfileWith [Zero R] [One R] [Sub R] [Mul R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) : RankProfile n m :=
  (rowReduceWith quot A).profile

/-- The block `[B | 1]` on which the second pass of `rankCertWith` runs. -/
@[expose]
def augmentIdentity [Zero R] [One R] {r : Nat} (B : Matrix R r r) : Matrix R r (r + r) :=
  ofFn fun i j =>
    if h : j.val < r then B[(i, (⟨j.val, h⟩ : Fin r))]
    else if i.val + r = j.val then 1 else 0

/-- The row of a second-pass reduced form that carries the `k`-th pivot. The
second pass over `[B | 1]` finds every row of `B` a pivot row (the companion's
`rankCertWith_check` proves the pass has full rank), so the index is always in
range and the default is never read. -/
@[expose]
def pivotRowAt {r : Nat} (D : ReducedForm R r (r + r)) (k : Fin r) : Fin r :=
  D.profile.rows.toArray.getD k.val k

/-- The right block of the pivot rows of a pass over `[B | 1]`, in
elimination order. When `B` is nonsingular and the pass uses an exact
quotient, this is the adjugate of `B` with the sign of the pass's row order;
for singular `B` it need not be. -/
@[expose]
def adjugateOf {r : Nat} (D : ReducedForm R r (r + r)) : Matrix R r r :=
  ofFn fun k l => D.matrix[(pivotRowAt D k, (⟨r + l.val, by omega⟩ : Fin (r + r)))]

/-- The certificate assembled from a first pass `D` over `A`: the profile of
`D`, and the denominator and right block of one pass over `[B | 1]`. With an
exact quotient over a nontrivial ring and `D` the first pass of
`rowReduceWith`, these are exactly `det B` and `adjugate B`; for arbitrary
`D` no such claim is made. -/
@[expose]
def rankCertOf [Zero R] [One R] [Sub R] [Mul R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) (D : ReducedForm R n m) : RankCert R n m :=
  let D₂ := rowReduceWith quot (augmentIdentity (selectedSubmatrix A D.profile.rows D.profile.cols))
  { rank := D.profile.rank
    rows := D.profile.rows
    cols := D.profile.cols
    denom := D₂.denom
    adj := adjugateOf D₂ }

/-- The certificate: the profile of one pass over `A`, and from one pass over
`[B | 1]` its denominator and right block, which with an exact quotient over
a nontrivial ring are exactly `det B` and `adjugate B`: the second pass picks
its pivot rows in the order `0, 1, …`. -/
@[expose]
def rankCertWith [Zero R] [One R] [Sub R] [Mul R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) : RankCert R n m :=
  rankCertOf quot A (rowReduceWith quot A)

/-- The certificate, checked. Under the producer contract (`quot` is an exact
quotient, `quot (a * b) b = a` for `b ≠ 0`, over a nontrivial ring) the `none`
branch is unreachable: the companion's `rankCertWith_check` proves every
produced certificate checks. With a quotient that violates the contract the
certificate can fail the check and `none` is returned. -/
@[expose]
def certifyRankWith [Lean.Grind.CommRing R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) : Option (RankCert R n m) :=
  let c := rankCertWith quot A
  if checkRank A c then some c else none

/-- The rank. Unchecked and fast. -/
@[expose]
def rankWith [Zero R] [One R] [Sub R] [Mul R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) : Nat :=
  (rankProfileWith quot A).rank

/-- The certificate's rank is the size of the first pass's profile. -/
theorem rankCertWith_rank [Zero R] [One R] [Sub R] [Mul R] [DecidableEq R] (quot : R → R → R)
    (A : Matrix R n m) : (rankCertWith quot A).rank = rankWith quot A := rfl

end Hex.Matrix
