/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexResultant.Collins
public import HexResultant.Pscs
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

Compiled code avoids determinants beyond `2 × 2`. `pscsM` lists the principal
subresultant coefficients of a pair, all from one Brown subresultant run
(`DensePoly.pscs`, equal to the determinants by `DensePoly.pscsWith_det`), in
`O((m + 1) (n + 1))` coefficient operations for degrees `m` and `n`.
`Poly.pscM` computes a single coefficient: a matrix of at most `2 × 2` by direct
expansion, the coefficient of nonzero views at their degrees at the smaller degree in
closed form (`topPsc`), the resultant of nonzero dense views
at their degrees by Brown's sequence (`DensePoly.resultantOrdered`,
`Poly.resultant_eq`), and any other coefficient at their degrees with index at
most the smaller degree from `DensePoly.pscsM` (a zero input in closed form,
without a tick). Self pairs of a Collins projection are in
closed form (`DensePoly.selfPscs`) and reach neither. The Laplace-bodied
definitions `psc`, `collinsRaw` and `crossRaw` are compiled through the same runs
(`psc_eq_impl`, `collinsRaw_eq_impl`, `crossRaw_eq_impl`; `project` through
`collinsRaw`), as are `Cert.projection` and `Covering.cross`. Their kernel
bodies are unchanged. In `HexCoverings` and `HexCAD`, compiled code
expands a Laplace determinant larger than `2 × 2` only in `detSquare`,
`detSquareM` and `detMinorM` themselves, and in `psc` and `pscM` at formal
degrees other than the inputs' degrees or at an index above the smaller one. No
compiled caller in those libraries asks for these: every caller passes the
degrees of its dense views (`natDegree_toDense` for views built by `toDense`)
and index `0`.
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

/-- The principal subresultant coefficient of nonzero `f` and `g` at the smaller degree
(`psc_top`): `lc(g)^(deg f - deg g)` when `deg g ≤ deg f`, else `lc(f)^(deg g - deg f)`, by
repeated squaring. -/
def topPsc (f g : DensePoly (Poly n)) : Poly n :=
  if g.size ≤ f.size then powNat g.leadingCoeff (f.size - g.size)
  else powNat f.leadingCoeff (g.size - f.size)

theorem psc_top (f g : DensePoly (Poly n)) (hf : f ≠ 0) (hg : g ≠ 0) :
    psc f g f.natDegree g.natDegree (min f.natDegree g.natDegree) = topPsc f g := by
  have hpsc (j : Nat) : psc f g f.natDegree g.natDegree j =
      DensePoly.Subresultant.coeffMinor j j f g := by
    simp only [psc, DensePoly.Subresultant.pscWith, DensePoly.Subresultant.coeffMinor,
      DensePoly.Subresultant.coeffMinorAt, DensePoly.Subresultant.formalDegree, detSquare]
    rw [DensePoly.natDegree_eq_size_sub_one f, DensePoly.natDegree_eq_size_sub_one g]
  rw [hpsc, topPsc, DensePoly.natDegree_eq_size_sub_one f, DensePoly.natDegree_eq_size_sub_one g]
  split
  · rename_i h
    rw [show min (f.size - 1) (g.size - 1) = g.size - 1 by omega]
    exact DensePoly.coeffMinor_top f g hg h
  · rename_i h
    rw [show min (f.size - 1) (g.size - 1) = f.size - 1 by omega,
      DensePoly.Subresultant.coeffMinor_swap, DensePoly.coeffMinor_top g f hf (by omega)]
    simp only [DensePoly.Subresultant.formalDegree, Nat.sub_self, Nat.zero_mul,
      SubresultantMinor.sign, Nat.zero_mod, ↓reduceIte]
    exact Lean.Grind.Semiring.one_mul _

/-- `psc` as a Laplace expansion when its matrix is at most `2 × 2`, in a bounded number of
coefficient operations. Otherwise, when `df` and `dg` are the degrees of `f` and `g`: at
`j = min df dg` for nonzero inputs the closed form `topPsc`, a power of a leading coefficient;
at any other `j ≤ min df dg` read off one Brown subresultant run (`DensePoly.pscs`), in
`O((df + 1) (dg + 1))` coefficient operations. Otherwise the Laplace expansion. The compiled
`psc` (`psc_eq_impl`). -/
def pscImpl (f g : DensePoly (Poly n)) (df dg j : Nat) : Poly n :=
  if (df - j) + (dg - j) ≤ 2 then detSquare (DensePoly.Subresultant.coeffMatrixAt df dg j j f g)
  else if df = f.natDegree ∧ dg = g.natDegree ∧ j = min df dg ∧ f ≠ 0 ∧ g ≠ 0 then topPsc f g
  else if df = f.natDegree ∧ dg = g.natDegree ∧ j ≤ min df dg then (DensePoly.pscs f g).getD j 0
  else detSquare (DensePoly.Subresultant.coeffMatrixAt df dg j j f g)

/-- At the degrees of `f` and `g`, every principal subresultant coefficient up to the smaller
degree is read off one Brown run (`DensePoly.pscsWith_det`). -/
theorem psc_eq_getD (f g : DensePoly (Poly n)) {j : Nat}
    (hj : j ≤ min f.natDegree g.natDegree) :
    psc f g f.natDegree g.natDegree j = (DensePoly.pscs f g).getD j 0 := by
  rw [← DensePoly.pscsWith_det, DensePoly.Subresultant.pscsWith, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  rfl

@[csimp] theorem psc_eq_impl : @psc = @pscImpl := by
  funext n f g df dg j
  unfold pscImpl
  split
  · rfl
  · split
    · rename_i h
      obtain ⟨rfl, rfl, rfl, hf, hg⟩ := h
      exact psc_top f g hf hg
    · split
      · rename_i h
        obtain ⟨rfl, rfl, hj⟩ := h
        exact psc_eq_getD f g hj
      · rfl

theorem eq_of_setExp_eq {k : Nat} {a b : Mono n} (hs : setExp k 0 a = setExp k 0 b)
    (he : expAt k a = expAt k b) : a = b := by
  apply Vector.ext
  intro i hi
  by_cases hik : k = i
  · subst hik
    simpa [expAt, hi] using he
  · have := congrArg (fun v : Mono n => v[i]) hs
    simpa [setExp, Vector.getElem_setIfInBounds_ne hi hik] using this

/-- The terms of `l` with exponent `e` in coordinate `k`, that exponent set to zero, in reverse
order, followed by the bucket `acc[e]`: the bucket of `coeffsIn`. -/
theorem getElem?_foldl_modify (k e : Nat) (l : List (Mono n × Int))
    (acc : Array (List (Mono n × Int))) :
    (l.foldl (fun acc (t : Mono n × Int) =>
        acc.modify (expAt k t.1) ((setExp k 0 t.1, t.2) :: ·)) acc)[e]? =
      acc[e]?.map fun b =>
        ((l.filter fun t => expAt k t.1 = e).map fun t => (setExp k 0 t.1, t.2)).reverse ++ b := by
  induction l generalizing acc with
  | nil => cases h : acc[e]? <;> simp [h]
  | cons t l ih =>
    rw [List.foldl_cons, ih, Array.getElem?_modify]
    by_cases h : expAt k t.1 = e
    · simp only [h, ↓reduceIte, Option.map_map]
      cases acc[e]? <;> simp [h]
    · simp only [h, ↓reduceIte]
      cases acc[e]? <;> simp [h]

theorem filter_fst_eq {l : List (Mono n × Int)} (hl : (l.map Prod.fst).Nodup) {m : Mono n}
    {c : Int} (hm : (m, c) ∈ l) : l.filter (fun t => t.1 = m) = [(m, c)] := by
  induction l with
  | nil => cases hm
  | cons t l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    by_cases ht : t.1 = m
    · have hn : l.filter (fun t => t.1 = m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu hum
        exact hl.1 (by rw [ht, ← of_decide_eq_true hum]; exact List.mem_map_of_mem hu)
      rcases List.mem_cons.1 hm with h | h
      · subst h; simp [hn]
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) (by rw [← ht]; exact hl.1)
    · rcases List.mem_cons.1 hm with h | h
      · subst h; exact absurd rfl ht
      · simp [ht, ih hl.2 h]

theorem foldl_max_cases {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), l.foldl (fun acc t => max acc (f t)) init = init ∨
      ∃ t ∈ l, l.foldl (fun acc t => max acc (f t)) init = f t
  | [], _ => .inl rfl
  | t :: l, init => by
    rw [List.foldl_cons]
    rcases foldl_max_cases f l (max init (f t)) with h | ⟨u, hu, h⟩
    · rw [h]
      by_cases hle : init ≤ f t
      · exact .inr ⟨t, List.mem_cons_self .., Nat.max_eq_right hle⟩
      · exact .inl (Nat.max_eq_left (by omega))
    · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc t => max acc (f t)) init ∧
      ∀ t ∈ l, f t ≤ l.foldl (fun acc t => max acc (f t)) init
  | [], _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | t :: l, init => by
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := le_foldl_max f l (max init (f t))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h₁, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact Nat.le_trans (Nat.le_max_right _ _) h₁
    · exact h₂ u hu

/-- A term of a nonzero `p` of top exponent in coordinate `k`. -/
theorem exists_degIn (k : Nat) (p : Poly n) (hp : p.termsList ≠ []) :
    ∃ t ∈ p.termsList, expAt k t.1 = degIn k p := by
  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hp
  rcases foldl_max_cases (fun t : Mono n × Int => expAt k t.1) p.termsList 0 with h | ⟨t, ht, h⟩
  · refine ⟨t₀, ht₀, ?_⟩
    have := (le_foldl_max (fun t : Mono n × Int => expAt k t.1) p.termsList 0).2 t₀ ht₀
    simp only [degIn] at h ⊢
    omega
  · exact ⟨t, ht, h.symm⟩

/-- The dense view in coordinate `k` has degree `degIn k p`: the top entry of `coeffsIn` is
nonzero for nonzero `p`. -/
theorem natDegree_toDense (k : Nat) (p : Poly n) : (toDense k p).natDegree = degIn k p := by
  have hsz : ∀ (l : List (Mono n × Int)) (acc : Array (List (Mono n × Int))),
      (l.foldl (fun acc (t : Mono n × Int) =>
        acc.modify (expAt k t.1) ((setExp k 0 t.1, t.2) :: ·)) acc).size = acc.size := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons t l ih => intro acc; rw [List.foldl_cons, ih, Array.size_modify]
  have hsize : (coeffsIn k p).size = degIn k p + 1 := by
    simp only [coeffsIn, Array.size_map, hsz, Array.size_replicate]
  have hle : (toDense k p).natDegree ≤ degIn k p := by
    have := DensePoly.size_ofCoeffs_le (coeffsIn k p)
    rw [toDense, DensePoly.natDegree_eq_size_sub_one]
    omega
  by_cases hp : p.termsList = []
  · have : degIn k p = 0 := by simp only [degIn, hp, List.foldl_nil]
    omega
  obtain ⟨⟨m, c⟩, hm, hmd⟩ := exists_degIn k p hp
  have hc : c ≠ 0 := p.ne_zero_of_mem_termsList hm
  generalize hd : degIn k p = d at hmd hsize hle
  let l := (p.termsList.filter fun t => expAt k t.1 = d).map fun t => (setExp k 0 t.1, t.2)
  have hentry : (coeffsIn k p)[d]? = some (MvPoly.ofTerms (l.reverse ++ [])) := by
    simp only [coeffsIn, hd, Array.getElem?_map, getElem?_foldl_modify,
      Array.getElem?_replicate, show d < d + 1 from Nat.lt_succ_self d, ↓reduceIte,
      Option.map_some, l]
  have hnodup : ((l.reverse ++ []).map Prod.fst).Nodup := by
    rw [List.append_nil, List.map_reverse, (List.reverse_perm _).nodup_iff]
    simp only [l, List.map_map]
    have hf : ((p.termsList.filter fun t => expAt k t.1 = d).map Prod.fst).Nodup :=
      (MvPoly.Terms.nodup_map_fst p.sorted_termsList).sublist (List.filter_sublist.map _)
    rw [show ((fun t : Mono n × Int => t.1) ∘ fun t : Mono n × Int => (setExp k 0 t.1, t.2)) =
      (setExp k 0) ∘ Prod.fst from rfl, ← List.map_map]
    rw [List.Nodup, List.pairwise_map]
    refine hf.imp_of_mem ?_
    intro a b ha hb hne hab
    obtain ⟨ta, hta, rfl⟩ := List.mem_map.1 ha
    obtain ⟨tb, htb, rfl⟩ := List.mem_map.1 hb
    have ea := of_decide_eq_true (List.mem_filter.1 hta).2
    have eb := of_decide_eq_true (List.mem_filter.1 htb).2
    exact hne (eq_of_setExp_eq hab (by rw [ea, eb]))
  have hmem : (setExp k 0 m, c) ∈ l.reverse ++ [] := by
    rw [List.append_nil, List.mem_reverse]
    exact List.mem_map.2 ⟨(m, c), List.mem_filter.2 ⟨hm, decide_eq_true hmd⟩, rfl⟩
  have hcoeff : MvPoly.coeff (setExp k 0 m) (MvPoly.ofTerms (l.reverse ++ []) : Poly n) = c := by
    rw [MvPoly.coeff_ofTerms, filter_fst_eq hnodup hmem]
    simp
  have hne : (MvPoly.ofTerms (l.reverse ++ []) : Poly n) ≠ 0 := by
    intro h
    rw [h] at hcoeff
    exact hc (hcoeff.symm.trans rfl)
  have htop : (toDense k p).coeff d ≠ 0 := by
    rw [toDense, DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, hentry]
    exact hne
  have hgt : d < (toDense k p).size :=
    Nat.lt_of_not_le fun h => htop (DensePoly.coeff_eq_zero_of_size_le _ h)
  rw [DensePoly.natDegree_eq_size_sub_one]
  rw [DensePoly.natDegree_eq_size_sub_one] at hle
  omega

/-- `p * q`, running `tick` before each batch of up to `1024` term products read
by heap multiplication (`MvPoly.HeapMul.mulHeapM`). Building the heap of the
`min s t` rows and the final pass over the output, both linear, run without a
checkpoint, as does the fallback sort, which a monomial order never reaches.
A product with fewer than `32` term products, a single-term factor, or a
product that compiled multiplication accumulates densely runs in one step. -/
def mulM {m : Type → Type} [Monad m] (tick : m Unit) (p q : Poly n) : m (Poly n) :=
  if p.termCount * q.termCount < 32 || p.termCount == 1 || q.termCount == 1 then pure (p * q)
  else
    let cells := MvPoly.DenseMul.size (MvPoly.DenseMul.box p q).toList
    if cells < p.termCount * q.termCount ∧ cells ≤ 2 ^ 22 then pure (p * q)
    else MvPoly.HeapMul.mulHeapM tick p q

theorem mulM_id (p q : Poly n) : Id.run (mulM (pure ()) p q) = p * q := by
  unfold mulM
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rw [MvPoly.HeapMul.mulHeapM_id, MvPoly.HeapMul.mulHeap_eq, ← MvPoly.mul_eq_ofTerms]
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

/-- `psc` in a monad. A matrix of at most `2 × 2` is expanded directly (`detSquareM`, no
checkpoint), in a bounded number of coefficient operations. Otherwise, at the degrees of `f`
and `g`, the case of every compiled caller, the coefficient of nonzero inputs at
`j = min df dg` is the closed form `topPsc` (no checkpoint), the resultant of nonzero inputs is computed by
Brown's subresultant sequence (`resultant`) after one `tick`, with no checkpoint inside it,
and any other coefficient with `j ≤ min df dg` is read off one Brown run (`DensePoly.pscsM`,
ticking before every step; a zero input in closed form without a tick), in
`O((df + 1) (dg + 1))` coefficient operations. At other formal degrees, or `j > min df dg`,
the coefficient is the Laplace expansion `detSquareM`, which ticks before expanding each
minor of size at least three and before and through each entry–cofactor product (`mulM`). -/
def pscM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n))
    (df dg j : Nat) : m (Poly n) :=
  if (df - j) + (dg - j) ≤ 2 then
    detSquareM tick (DensePoly.Subresultant.coeffMatrixAt df dg j j f g)
  else if df = f.natDegree ∧ dg = g.natDegree ∧ j = min df dg ∧ f ≠ 0 ∧ g ≠ 0 then
    pure (topPsc f g)
  else if j = 0 ∧ df = f.natDegree ∧ dg = g.natDegree ∧ f ≠ 0 ∧ g ≠ 0 then do
    tick
    pure (resultant f g)
  else if df = f.natDegree ∧ dg = g.natDegree ∧ j ≤ min df dg then do
    return (← DensePoly.pscsM tick f g).getD j 0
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
  · exact detSquareM_id _
  · split
    · rename_i h
      obtain ⟨rfl, rfl, rfl, hf, hg⟩ := h
      exact (psc_top f g hf hg).symm
    · split
      · rename_i h
        obtain ⟨rfl, rfl, rfl, hf, hg⟩ := h
        exact resultant_eq f g hf hg
      · split
        · rename_i h
          obtain ⟨rfl, rfl, hj⟩ := h
          exact (psc_eq_getD f g hj).symm
        · exact detSquareM_id _

end Poly

/-- `DensePoly.Subresultant.pscsWith Poly.detSquare` in a monad: every principal
subresultant coefficient of the pair from one Brown run (`DensePoly.pscsM`), running
`tick` before every step of the run. -/
def pscsM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n)) :
    m (List (Poly n)) :=
  DensePoly.pscsM tick f g

theorem pscsM_id (f g : DensePoly (Poly n)) :
    Id.run (pscsM (pure ()) f g) = DensePoly.Subresultant.pscsWith Poly.detSquare f g :=
  (DensePoly.pscsWith_det f g).symm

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

/-- `DensePoly.collinsProjectionWith Poly.detSquare` in a monad, computing each pair's
principal subresultant coefficients by `pscsM` and running `tick` before every Brown step;
the self pairs are in closed form and run no tick. -/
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

/-- The compiled `crossRaw`: `crossRawM` without interruption points, every principal
subresultant coefficient of a pair read off one Brown run. -/
def crossRawImpl (k : Nat) (q d : Poly n) : List (Poly n) := Id.run (crossRawM (pure ()) k q d)

@[csimp] theorem crossRaw_eq_impl : @crossRaw = @crossRawImpl := by
  funext n k q d
  exact (crossRawM_id k q d).symm

/-- Determinant work of the principal subresultant coefficients of reducta
pairs of degrees `(a, b)`: the number of coefficient minors and the largest matrix
size, where the `j`-th coefficient is a minor of size `a + b - 2 j` (formal Collins
minors; the executable reads every coefficient of a pair off one Brown run, `pscsM`).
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

/-- The compiled `collinsRaw`, and through it `project`: `collinsRawM` without interruption
points, every principal subresultant coefficient of a pair read off one Brown run. -/
def collinsRawImpl (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  Id.run (collinsRawM (pure ()) k family)

@[csimp] theorem collinsRaw_eq_impl : @collinsRaw = @collinsRawImpl := by
  funext n k family
  exact (collinsRawM_id k family).symm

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
