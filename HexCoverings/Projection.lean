/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexResultant.Collins
public import HexResultant.Subresultant
public import HexResultant.BlockDeterminant
public import HexMvGcd.Divide

@[expose] public section

/-!
Collins projection over multivariate integer coefficients.

The projection of a family in main variable `x_k` is `HexResultant`'s
`collinsProjectionWith` of the members' dense views in `x_k`: coefficients
of all reducta, and principal subresultant coefficients of each reductum
with its derivative and of each unordered pair of reducta. Its theory
companion identifies that list with Tau Ceti's `Finset.collinsProjection` up
to the sign of each member.

Principal subresultant coefficients are determinants of the subresultant
coefficient matrix, computed by `HexResultant`'s Laplace expansion. It is
structurally recursive, so the kernel reduces it during certificate replay.
A kernel-reducible fraction-free Bareiss elimination, with a fuel-bounded
exact quotient, is within 10% of Laplace in the kernel on the corpus
projections. On dense families it overtakes Laplace only from about `8 × 8`
matrices, where both take tens of seconds or more per family. The comparison
is the manual driver `hexcoverings_det_bench`.

Of the coefficients the native producers evaluate through `Poly.pscM`, the
resultant of nonzero dense views at their degrees (the `j = 0` coefficient) is
computed by Brown's subresultant sequence (`DensePoly.resultantOrdered`), proved
equal to the determinant (`Poly.resultant_eq`); the others use the ticked Laplace
expansion. Self pairs of a Collins projection are in closed form
(`DensePoly.selfPscs`) and reach neither.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

variable {n : Nat}

namespace Poly

/-- Dense univariate view in coordinate `k`. -/
def toDense (k : Nat) (p : Poly n) : DensePoly (Poly n) := DensePoly.ofCoeffs (coeffsIn k p)

/-- The determinant of a square coefficient matrix by Laplace expansion. This is
the determinant parameter of `collinsProjectionWith`. -/
def detSquare {size : Nat} (M : SubresultantMinor.Square (Poly n) size) : Poly n :=
  SubresultantMinor.det M

/-- The `j`-th principal subresultant coefficient of the dense views `f` and
`g` at formal degrees `df` and `dg`: `HexResultant`'s `pscWith` with the
Laplace determinant. -/
def psc (f g : DensePoly (Poly n)) (df dg j : Nat) : Poly n :=
  DensePoly.Subresultant.pscWith detSquare df dg j f g

/-- The products of the term `a` of `p` with the terms of `q`, pushed onto `acc`,
running `tick` before every 1024th product. -/
def productRowM {m : Type → Type} [Monad m] (tick : m Unit) (a : Mono n × Int) :
    List (Mono n × Int) → Nat → Array (Mono n × Int) → m (Array (Mono n × Int))
  | [], _, acc => pure acc
  | b :: rest, k, acc => do
    if k % 1024 == 0 then tick
    productRowM tick a rest (k + 1) (acc.push (Mono.mul a.1 b.1, a.2 * b.2))

theorem productRowM_id (a : Mono n × Int) : ∀ (l : List (Mono n × Int)) (k : Nat)
    (acc : Array (Mono n × Int)),
    (Id.run (productRowM (pure ()) a l k acc)).toList =
      acc.toList ++ l.map fun b => (Mono.mul a.1 b.1, a.2 * b.2)
  | [], _, _ => by simp [productRowM]
  | b :: rest, k, acc => by
    simp only [productRowM]
    split <;> simp [productRowM_id a rest, Array.toList_push]

/-- `ofTerms` of a concatenation is the sum of the two. -/
theorem ofTerms_append (l₁ l₂ : List (Mono n × Int)) :
    (MvPoly.ofTerms (l₁ ++ l₂) : Poly n) = MvPoly.ofTerms l₁ + MvPoly.ofTerms l₂ := by
  have h : ∀ (l : List (Mono n × Int)) (a : Poly n),
      l.foldl (fun p t => MvPoly.addMonomial p t.1 t.2) a =
        a + l.foldl (fun p t => MvPoly.addMonomial p t.1 t.2) 0 := by
    intro l
    induction l with
    | nil => intro a; exact (MvPoly.add_zero a).symm
    | cons t rest ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (MvPoly.addMonomial a t.1 t.2), ih (MvPoly.addMonomial 0 t.1 t.2),
        MvPoly.addMonomial_eq, MvPoly.addMonomial_eq, MvPoly.zero_add, MvPoly.add_assoc]
  unfold MvPoly.ofTerms
  rw [List.foldl_append, h]

/-- The rows of the term products of the terms `l` of `p` with `q`, added into
`acc` through a buffer `buf` of unnormalized products. The buffer is combined
into `acc` through `ofTerms` once it holds at least `acc.termCount + 65536`
products, so the merges cost linear time overall and no single combination
sorts more than that many products. `tick` runs before each row, inside rows
(`productRowM`), and before each combination. -/
def productsM {m : Type → Type} [Monad m] (tick : m Unit) (q : Poly n) :
    List (Mono n × Int) → Poly n → Array (Mono n × Int) → m (Poly n)
  | [], acc, buf => do
    tick
    pure (acc + MvPoly.ofTerms buf.toList)
  | a :: rest, acc, buf => do
    tick
    let buf ← productRowM tick a q.termsList 1 buf
    if acc.termCount + 65536 ≤ buf.size then
      tick
      productsM tick q rest (acc + MvPoly.ofTerms buf.toList) #[]
    else
      productsM tick q rest acc buf

theorem productsM_id (q : Poly n) : ∀ (l : List (Mono n × Int)) (acc : Poly n)
    (buf : Array (Mono n × Int)),
    Id.run (productsM (pure ()) q l acc buf) =
      acc + MvPoly.ofTerms (buf.toList ++
        l.flatMap fun a => q.termsList.map fun b => (Mono.mul a.1 b.1, a.2 * b.2))
  | [], acc, buf => by simp [productsM]
  | a :: rest, acc, buf => by
    have h := productRowM_id a q.termsList 1 buf
    show Id.run (let buf' := Id.run (productRowM (pure ()) a q.termsList 1 buf)
      if acc.termCount + 65536 ≤ buf'.size then
        productsM (pure ()) q rest (acc + MvPoly.ofTerms buf'.toList) #[]
      else productsM (pure ()) q rest acc buf') = _
    dsimp only
    rw [List.flatMap_cons, ← List.append_assoc, ← h]
    split
    · rw [productsM_id q rest, ofTerms_append, MvPoly.add_assoc,
        show (MvPoly.ofTerms (#[] : Array (Mono n × Int)).toList : Poly n) = 0 from rfl,
        MvPoly.zero_add, ← ofTerms_append]
    · rw [productsM_id q rest]

/-- `p * q`, running `tick` before each row of term products, every 1024 term
products within a row, and before each combination of the buffered products
(`productsM`). A product that compiled multiplication accumulates densely, or
that has few term products, runs in one step. -/
def mulM {m : Type → Type} [Monad m] (tick : m Unit) (p q : Poly n) : m (Poly n) :=
  if p.termCount * q.termCount < 32 || p.termCount == 1 || q.termCount == 1 then pure (p * q)
  else
    let cells := MvPoly.DenseMul.size (MvPoly.DenseMul.box p q).toList
    if cells < p.termCount * q.termCount ∧ cells ≤ 2 ^ 22 then pure (p * q)
    else productsM tick q p.termsList 0 #[]

theorem mulM_id (p q : Poly n) : Id.run (mulM (pure ()) p q) = p * q := by
  unfold mulM
  split
  · rfl
  · dsimp only
    split
    · rfl
    · show Id.run (productsM (pure ()) q p.termsList 0 #[]) = MvPoly.mul p q
      rw [productsM_id, MvPoly.mul_eq_ofTerms, MvPoly.zero_add]
      rfl

/-- The minor of `M` on the `size` rows from `r` and the columns `cols`. -/
def minorView {N size : Nat} (M : SubresultantMinor.Square (Poly n) N) (r : Nat)
    (cols : Array (Fin N)) (hr : r + size ≤ N) (hc : cols.size = size) :
    SubresultantMinor.Square (Poly n) size :=
  fun i k => M ⟨r + i.val, by omega⟩ (cols[k.val]'(by omega))

theorem deleteFirst_minorView {N size : Nat} (M : SubresultantMinor.Square (Poly n) N)
    (r : Nat) (cols : Array (Fin N)) (hr : r + (size + 1) ≤ N) (hc : cols.size = size + 1)
    (j : Fin (size + 1)) :
    SubresultantMinor.deleteFirst (minorView M r cols hr hc) j =
      minorView M (r + 1) (cols.eraseIdx j.val (by omega)) (by omega)
        (by simp [hc]) := by
  funext i k
  simp only [SubresultantMinor.deleteFirst, minorView, SubresultantMinor.skipIndex,
    Array.getElem_eraseIdx]
  have hrow : (⟨r + i.succ.val, by omega⟩ : Fin N) = ⟨r + 1 + i.val, by omega⟩ := by
    ext; simp only [Fin.val_succ]; omega
  rw [hrow]
  split <;> rfl

theorem minorView_finRange {N : Nat} (M : SubresultantMinor.Square (Poly n) N) :
    minorView M 0 (Array.finRange N) (by omega) (by simp) = M := by
  funext i k
  simp [minorView]

/-- `detSquare (minorView M r cols hr hc)` in a monad. A minor carries its
rows and columns as indices into `M`, so an entry costs one lookup at every
depth of the expansion, and each cofactor's column array, built for the next
level, allocates in proportion to its row length. `tick` runs as in
`detSquareM`. -/
def detMinorM {m : Type → Type} [Monad m] (tick : m Unit) {N : Nat}
    (M : SubresultantMinor.Square (Poly n) N) :
    (size r : Nat) → (cols : Array (Fin N)) → r + size ≤ N → cols.size = size → m (Poly n)
  | 0, r, cols, hr, hc | 1, r, cols, hr, hc | 2, r, cols, hr, hc =>
    pure (SubresultantMinor.det (minorView M r cols hr hc))
  | size + 3, r, cols, hr, hc => do
    tick
    (List.finRange (size + 3)).foldlM (fun acc j => do
      let d ← detMinorM tick M (size + 2) (r + 1) (cols.eraseIdx j.val (by omega))
        (by omega) (by simp [hc])
      tick
      let product ← mulM tick
        (SubresultantMinor.sign j.val * M ⟨r, by omega⟩ (cols[j.val]'(by omega))) d
      pure (acc + product)) 0

theorem detMinorM_id {N : Nat} (M : SubresultantMinor.Square (Poly n) N) :
    ∀ (size r : Nat) (cols : Array (Fin N)) (hr : r + size ≤ N) (hc : cols.size = size),
      Id.run (detMinorM (pure ()) M size r cols hr hc) =
        SubresultantMinor.det (minorView M r cols hr hc)
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ => rfl
  | size + 3, r, cols, hr, hc => by
    simp only [detMinorM, pure_bind, List.idRun_foldlM]
    rw [SubresultantMinor.det]
    congr 1
    funext acc j
    rw [deleteFirst_minorView, ← detMinorM_id M (size + 2) (r + 1),
      ← mulM_id (SubresultantMinor.sign j.val * minorView M r cols hr hc ⟨0, by omega⟩ j)]
    rfl

/-- `detSquare` in a monad, running `tick` before the first-row expansion of
every minor of size at least three, before each product of an entry with its
cofactor, and through that product (`mulM`), which near the top of a large minor
multiplies large polynomials. The expansion runs on `detMinorM`. -/
def detSquareM {m : Type → Type} [Monad m] (tick : m Unit) {size : Nat}
    (M : SubresultantMinor.Square (Poly n) size) : m (Poly n) :=
  detMinorM tick M size 0 (Array.finRange size) (by omega) (by simp)

theorem detSquareM_id {size : Nat} (M : SubresultantMinor.Square (Poly n) size) :
    Id.run (detSquareM (pure ()) M) = detSquare M := by
  rw [detSquareM, detMinorM_id, minorView_finRange, detSquare]

/-- The resultant `psc f g (deg f) (deg g) 0` of nonzero `f`, `g` by Brown's subresultant
sequence (`DensePoly.resultantOrdered`), with the inputs ordered by degree and the swap sign
`(-1)^{deg f · deg g}`. -/
def resultant (f g : DensePoly (Poly n)) : Poly n :=
  if g.size ≤ f.size then DensePoly.resultantOrdered f g
  else SubresultantMinor.sign (f.natDegree * g.natDegree) * DensePoly.resultantOrdered g f

/-- `psc` in a monad. The resultant of nonzero inputs at their degrees (through `pscsM`, every
`j = 0` coefficient except those of a zero reductum or of a constant reductum with its zero
derivative) is computed by Brown's subresultant sequence
(`resultant`) after one `tick`, with no checkpoint inside it; every other coefficient by
`detSquareM`, which ticks before expanding each minor of size at least three and before and through each entry–cofactor product (`mulM`) (minors of size at most two get no internal
checkpoint). -/
def pscM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n))
    (df dg j : Nat) : m (Poly n) :=
  if j = 0 ∧ df = f.natDegree ∧ dg = g.natDegree ∧ f ≠ 0 ∧ g ≠ 0 then do
    tick
    pure (resultant f g)
  else detSquareM tick (DensePoly.Subresultant.coeffMatrixAt df dg j j f g)

theorem resultant_eq (f g : DensePoly (Poly n)) (hf : f ≠ 0) (hg : g ≠ 0) :
    resultant f g = psc f g f.natDegree g.natDegree 0 := by
  have hpsc : psc f g f.natDegree g.natDegree 0 =
      DensePoly.Subresultant.coeffMinor 0 0 f g := by
    simp only [psc, DensePoly.Subresultant.pscWith, DensePoly.Subresultant.coeffMinor,
      DensePoly.Subresultant.coeffMinorAt, DensePoly.Subresultant.formalDegree, detSquare]
    rw [DensePoly.natDegree_eq_size_sub_one f, DensePoly.natDegree_eq_size_sub_one g]
  rw [hpsc, resultant]
  split
  · exact DensePoly.resultantOrdered_eq_coeffMinor f g hf hg (by assumption)
  · rename_i hlt
    rw [DensePoly.resultantOrdered_eq_coeffMinor g f hg hf (by omega),
      DensePoly.Subresultant.coeffMinor_swap 0 0 f g]
    simp only [DensePoly.Subresultant.formalDegree, DensePoly.natDegree_eq_size_sub_one,
      Nat.sub_zero]

theorem pscM_id (f g : DensePoly (Poly n)) (df dg j : Nat) :
    Id.run (pscM (pure ()) f g df dg j) = psc f g df dg j := by
  unfold pscM
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl, hf, hg⟩ := h
    exact resultant_eq f g hf hg
  · exact detSquareM_id _

end Poly

/-- `DensePoly.Subresultant.pscsWith Poly.detSquare` in a monad. Checkpoints: one `tick` before each coefficient, unconditionally; then, in `Poly.pscM`, a
Brown resultant runs after one more `tick` with none inside Brown's sequence, while a Laplace
determinant (`Poly.detSquareM`) ticks before expanding each minor of size at least three and before and through each entry–cofactor product (`mulM`), so a determinant of size at most two gets just
the outer tick. -/
def pscsM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n)) :
    m (List (Poly n)) :=
  (List.range (min f.natDegree g.natDegree + 1)).mapM fun j => do
    tick
    Poly.pscM tick f g f.natDegree g.natDegree j

theorem pscsM_id (f g : DensePoly (Poly n)) :
    Id.run (pscsM (pure ()) f g) = DensePoly.Subresultant.pscsWith Poly.detSquare f g := by
  have h (j : Nat) :
      Id.run (Poly.pscM (pure ()) f g f.natDegree g.natDegree j) =
        DensePoly.Subresultant.pscWith Poly.detSquare f.natDegree g.natDegree j f g :=
    Poly.pscM_id f g _ _ j
  simp only [pscsM, DensePoly.Subresultant.pscsWith, pure_bind, List.idRun_mapM, h]

/-- `DensePoly.pairPscsWith Poly.detSquare` in a monad, running `tick` as `pscsM` on
each pair of distinct entries; the self pairs are in closed form and need no tick. -/
def pairPscsM {m : Type → Type} [Monad m] (tick : m Unit) :
    List (DensePoly (Poly n)) → m (List (Poly n))
  | [] => pure []
  | r :: rest => do
    let here ← rest.flatMapM (pscsM tick r)
    return DensePoly.selfPscs r ++ here ++ (← pairPscsM tick rest)

theorem pairPscsM_id (T : List (DensePoly (Poly n))) :
    Id.run (pairPscsM (pure ()) T) = DensePoly.pairPscsWith Poly.detSquare T := by
  induction T with
  | nil => rfl
  | cons r rest ih =>
    simp only [pairPscsM, DensePoly.pairPscsWith, Id.run_bind, Id.run_pure, idRun_flatMapM,
      pscsM_id, ih]

/-- The coefficient term lists of a dense view, a hashable key for its `==`. -/
def viewKey (r : DensePoly (Poly n)) : List (List (Mono n × Int)) :=
  r.coeffs.toList.map MvPoly.termsList

theorem beq_viewKey (r s : DensePoly (Poly n)) : (r == s) = (viewKey r == viewKey s) := by
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq]
  constructor
  · rintro rfl; rfl
  · intro h
    have hc : r.coeffs.toList = s.coeffs.toList :=
      (List.map_inj_right fun _ _ => MvPoly.termsList_inj).1 h
    cases r; cases s
    simp only [Array.toList_inj] at hc
    subst hc; rfl

/-- The normalized nonconstant members of `raw`, without duplicates, in order of first
occurrence; runs `tick` before each nonconstant member it collects (the normalization
and the filter before the collection do not tick). -/
def normSetM {m : Type → Type} [Monad m] (tick : m Unit) (raw : List (Poly n)) :
    m (List (Poly n)) :=
  eraseDupsOnM tick MvPoly.termsList
    ((raw.map Poly.normalize).filter fun q => !(q = 0 || Poly.isConst q))

theorem normSetM_id (raw : List (Poly n)) :
    Id.run (normSetM (pure ()) raw) = raw.foldl (fun out p =>
      let q := Poly.normalize p
      if q = 0 || Poly.isConst q then out else insertNew out q) [] := by
  rw [normSetM, eraseDupsOnM_id, eraseDupsOn_eq _ Poly.beq_termsList, ← foldl_insertNew]
  generalize ([] : List (Poly n)) = acc
  induction raw generalizing acc with
  | nil => rfl
  | cons p raw ih =>
    simp only [List.map_cons, List.filter_cons, List.foldl_cons]
    cases hb : (decide (Poly.normalize p = 0) || Poly.isConst (Poly.normalize p)) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, List.foldl_cons,
        ↓reduceIte] <;> exact ih _

/-- `DensePoly.collinsProjectionWith Poly.detSquare` in a monad, running `tick` as `pscsM` on
every coefficient it evaluates (the discriminant pscs and those of distinct pairs); the self
pairs are in closed form and run no tick. -/
def collinsProjectionM {m : Type → Type} [Monad m] (tick : m Unit)
    (F : List (DensePoly (Poly n))) : m (List (Poly n)) := do
  let T ← eraseDupsOnM tick viewKey (F.flatMap DensePoly.reducta)
  let disc ← T.flatMapM fun r => pscsM tick r r.derivative
  let res ← pairPscsM tick T
  return T.flatMap (fun r => (List.range (r.natDegree + 1)).map r.coeff) ++ disc ++ res

theorem collinsProjectionM_id (F : List (DensePoly (Poly n))) :
    Id.run (collinsProjectionM (pure ()) F) =
      DensePoly.collinsProjectionWith Poly.detSquare F := by
  simp only [collinsProjectionM, DensePoly.collinsProjectionWith, Id.run_bind, Id.run_pure,
    eraseDupsOnM_id, eraseDupsOn_eq _ beq_viewKey, idRun_flatMapM, pscsM_id, pairPscsM_id]

/-- Raw Collins projection of a family with respect to coordinate `k`:
`HexResultant`'s `collinsProjectionWith` of the dense views, with the
Laplace determinant, normalized, without constants and duplicates, before
factoring. -/
def collinsRaw (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  (DensePoly.collinsProjectionWith Poly.detSquare views).foldl (fun out p =>
    let q := Poly.normalize p
    if q = 0 || Poly.isConst q then out else insertNew out q) []

/-- Raw Collins cross terms of two polynomials with respect to coordinate `k`:
the principal subresultant coefficients of every reductum of `q` with every
reductum of `d`. Together with `collinsRaw k [q]` and `collinsRaw k [d]` they
make up `collinsRaw k [q, d]`, up to the sign of each member, since
`psc s r = ± psc r s`. Normalized, without constants and duplicates. -/
def crossRaw (k : Nat) (q d : Poly n) : List (Poly n) :=
  let tq := (DensePoly.reducta (Poly.toDense k (Poly.normalize q))).eraseDups
  let td := (DensePoly.reducta (Poly.toDense k (Poly.normalize d))).eraseDups
  (tq.flatMap fun r => td.flatMap fun s =>
    DensePoly.Subresultant.pscsWith Poly.detSquare r s).foldl (fun out p =>
    let p := Poly.normalize p
    if p = 0 || Poly.isConst p then out else insertNew out p) []

/-- `crossRaw` in a monad, running `tick` as `pscsM`. -/
def crossRawM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (q d : Poly n) :
    m (List (Poly n)) := do
  let tq := (DensePoly.reducta (Poly.toDense k (Poly.normalize q))).eraseDups
  let td := (DensePoly.reducta (Poly.toDense k (Poly.normalize d))).eraseDups
  let raw ← tq.flatMapM fun r => td.flatMapM fun s => pscsM tick r s
  normSetM tick raw

theorem crossRawM_id (k : Nat) (q d : Poly n) :
    Id.run (crossRawM (pure ()) k q d) = crossRaw k q d := by
  simp only [crossRawM, crossRaw, Id.run_bind, idRun_flatMapM, pscsM_id, normSetM_id]

/-- Determinant work of the principal subresultant coefficients of reducta
pairs of degrees `(a, b)`: the number of coefficient minors and the largest matrix
size, where the `j`-th coefficient is a minor of size `a + b - 2 j`. The count is
the same whether the executable evaluates a coefficient by its determinant or, for
`j = 0`, by Brown's sequence.
Pairs with a constant or zero reductum are not counted, although the
executable still evaluates them: their coefficients are powers of a single
coefficient. A counted pair contributes `min a b + 1` minors, including the
size-`|a - b|` minor at `j = min a b` (size 0, determinant `1`, when `a = b`). -/
def pscWork (pairs : List (Nat × Nat)) : Nat × Nat :=
  pairs.foldl (fun (count, size) (a, b) =>
    if a = 0 || b = 0 then (count, size) else (count + min a b + 1, max size (a + b))) (0, 0)

/-- Degrees of the reducta of `p` in coordinate `k`, without duplicates
(the zero reductum and the constant reductum both have degree zero). -/
def reductaDegrees (k : Nat) (p : Poly n) : List Nat :=
  (DensePoly.reducta (Poly.toDense k (Poly.normalize p))).eraseDups.map (·.natDegree)

/-- Degree pairs `(a, b)` of each unordered pair of distinct positions of `ds`,
as `DensePoly.pairPscsWith` computes them; it lists self pairs in closed form. -/
def unorderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ unorderedPairs rest

/-- Determinant work of `collinsRaw k [q]`: each reductum with its derivative,
and each unordered pair of reducta of `q`. -/
def singleWork (k : Nat) (q : Poly n) : Nat × Nat :=
  let ds := reductaDegrees k q
  pscWork (ds.map (fun a => (a, a - 1)) ++ unorderedPairs ds)

/-- Determinant work of `crossRaw k q d`. -/
def crossWork (k : Nat) (q d : Poly n) : Nat × Nat :=
  let dq := reductaDegrees k q
  let dd := reductaDegrees k d
  pscWork (dq.flatMap fun a => dd.map (a, ·))

/-- Determinant work of `collinsRaw k family`. -/
def collinsWork (k : Nat) (family : List (Poly n)) : Nat × Nat :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  let ds := (views.flatMap DensePoly.reducta).eraseDups.map (·.natDegree)
  pscWork (ds.map (fun a => (a, a - 1)) ++ unorderedPairs ds)

/-- `collinsRaw` in a monad, running `tick` through the projection. -/
def collinsRawM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat)
    (family : List (Poly n)) : m (List (Poly n)) := do
  let views ← eraseDupsOnM tick MvPoly.termsList (family.map Poly.normalize)
  normSetM tick (← collinsProjectionM tick (views.map (Poly.toDense k)))

theorem collinsRawM_id (k : Nat) (family : List (Poly n)) :
    Id.run (collinsRawM (pure ()) k family) = collinsRaw k family := by
  simp only [collinsRawM, collinsRaw, Id.run_bind, eraseDupsOnM_id,
    eraseDupsOn_eq _ Poly.beq_termsList, normSetM_id, collinsProjectionM_id]

/-- Collins projection of a family with respect to coordinate `k`, stored as
normalized factors without duplicates (`factorSet`); the factors need not be irreducible,
since only their products are checked. -/
def project (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  factorSet (collinsRaw k family)

/-- `project` in a monad, running `tick` through the projection and before
each factorization. -/
def projectM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (family : List (Poly n)) :
    m (List (Poly n)) := do
  factorSetM tick (← collinsRawM tick k family)

theorem projectM_id (k : Nat) (family : List (Poly n)) :
    Id.run (projectM (pure ()) k family) = project k family := by
  simp only [projectM, project, ← collinsRawM_id, ← factorSetM_id]
  rfl

end Hex.Coverings
