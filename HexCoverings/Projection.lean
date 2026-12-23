/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexResultant.Collins
public import HexResultant.Pscs
public import HexResultant.PscsWith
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

Compiled code avoids determinants beyond `3 × 3`. `detSquare` and `psc`, and the
checker's definitions built on them, are kernel-only specifications, `noncomputable`
with no compiled body. `pscsM` lists the principal subresultant coefficients of a pair,
all from one Brown subresultant run (`DensePoly.pscs`, equal to the determinants by
`DensePoly.pscsWith_det`), in `O((m + 1) (n + 1))` coefficient operations for degrees `m`
and `n`. `Poly.pscM` (pure form `Poly.pscAt`) computes a single coefficient of dense views
at their degrees: a matrix of at most `2 × 2` by direct expansion, the coefficient of
nonzero views at the smaller degree in closed form (`topPsc`), their resultant by Brown's
sequence (`DensePoly.resultantOrdered`, `Poly.resultant_eq`), any other index up to the
smaller degree by direct expansion up to `3 × 3` for a positive index and otherwise from a
Brown run stopped at that degree (`DensePoly.pscAtM`; a zero input in closed form, without a
tick), and above it `0` for a nonempty matrix (`DensePoly.coeffMinor_above`) or, from the
larger degree on, the empty determinant `1`. Self
pairs of a Collins projection are in closed form (`DensePoly.selfPscs`) and reach neither.
`collinsRaw`, `crossRaw`, `Cert.projection`, `Covering.cross` and `Chain.laplace` are
compiled through the same runs by `@[csimp]` twins (`collinsRaw_eq_impl`,
`crossRaw_eq_impl`; `project` through `collinsRaw`). Their kernel bodies are unchanged.
`psc` at formal degrees other than the inputs' degrees has no compiled form: its matrix
reads the stored coefficients above a smaller bound, so it is not the coefficient matrix of
the inputs at their degrees, and neither a Brown run nor a closed form computes it.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

variable {n : Nat}

namespace Poly

/-- Dense univariate view in coordinate `k`. -/
def toDense (k : Nat) (p : Poly n) : DensePoly (Poly n) := DensePoly.ofCoeffs (coeffsIn k p)

/-- The determinant of a square coefficient matrix by Laplace expansion. This is
the determinant parameter of `collinsProjectionWith`, a kernel-only specification. -/
noncomputable def detSquare {size : Nat} (M : SubresultantMinor.Square (Poly n) size) : Poly n :=
  SubresultantMinor.det M

/-- The `j`-th principal subresultant coefficient of the dense views `f` and
`g` at formal degrees `df` and `dg`: `HexResultant`'s `pscWith` with the
Laplace determinant, a kernel-only specification. Compiled code computes it at the
views' degrees with `pscAt` (`pscAt_eq`). -/
noncomputable def psc (f g : DensePoly (Poly n)) (df dg j : Nat) : Poly n :=
  DensePoly.Subresultant.pscWith detSquare df dg j f g

/-- The principal subresultant coefficient of nonzero `f` and `g` at the smaller degree
(`psc_top`): `lc(g)^(deg f - deg g)` when `deg g ≤ deg f`, else `lc(f)^(deg g - deg f)`, by
repeated squaring. -/
def topPsc (f g : DensePoly (Poly n)) : Poly n :=
  if g.size ≤ f.size then powNat g.leadingCoeff (f.size - g.size)
  else powNat f.leadingCoeff (g.size - f.size)

/-- For nonzero `f` and `g` (`hf`, `hg`), the principal subresultant coefficient at their degrees
and index `min (deg f) (deg g)` is `topPsc f g`. -/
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

/-- At the degrees of `f` and `g`, every principal subresultant coefficient up to the smaller
degree is read off one Brown run (`DensePoly.pscsWith_det`). -/
theorem psc_eq_getD (f g : DensePoly (Poly n)) {j : Nat}
    (hj : j ≤ min f.natDegree g.natDegree) :
    psc f g f.natDegree g.natDegree j = (DensePoly.pscs f g).getD j 0 := by
  rw [← DensePoly.pscsWith_det, DensePoly.Subresultant.pscsWith, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- Two monomials that agree once coordinate `k` is set to zero (`hs`) and have the same exponent
in coordinate `k` (`he`) are equal. -/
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

/-- If the monomials of `l` are distinct (`hl`) and `(m, c) ∈ l`, the terms of `l` with monomial
`m` are exactly `[(m, c)]`. -/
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

/-- A left fold of `max` over the values `f t` starting at `init` returns either `init` or `f t`
for some `t ∈ l`. -/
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

/-- A left fold of `max` over the values `f t` starting at `init` is at least `init` and at least
`f t` for every `t ∈ l`. -/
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

/-- If `k < n`, the exponent in coordinate `k` of `setExp k e m` is `e`. -/
theorem expAt_setExp {k e : Nat} (m : Mono n) (hk : k < n) : expAt k (setExp k e m) = e := by
  simp [expAt, setExp, hk]

/-- Setting coordinate `k` to zero discards an earlier `setExp k e`. -/
theorem setExp_zero_setExp {k e : Nat} (m : Mono n) : setExp k 0 (setExp k e m) = setExp k 0 m := by
  apply Vector.ext
  intro i hi
  by_cases hik : k = i
  · subst hik
    simp [setExp]
  · simp [setExp, Vector.getElem_setIfInBounds_ne hi hik]

/-- A nonzero exponent in coordinate `k` forces `k < n`. -/
theorem lt_of_expAt_ne_zero {k : Nat} {m : Mono n} (h : expAt k m ≠ 0) : k < n :=
  Nat.lt_of_not_le fun hk => h (by simp [expAt, hk])

/-- Differentiation in coordinate `k` lowers the degree in `x_k` by one: over `ℤ` a term
`c x_k^e` with `e > 0` becomes `e c x_k^(e - 1)` with `e c ≠ 0`, and distinct terms stay
distinct, so the top terms do not cancel. -/
theorem degIn_derivIn (k : Nat) (p : Poly n) : degIn k (derivIn k p) = degIn k p - 1 := by
  let G : Mono n → Option (Mono n) := fun m =>
    if expAt k m = 0 then none else some (setExp k (expAt k m - 1) m)
  let F : Mono n × Int → Option (Mono n × Int) := fun t =>
    if expAt k t.1 = 0 then none
    else some (setExp k (expAt k t.1 - 1) t.1, t.2 * (expAt k t.1 : Int))
  have hd : derivIn k p = MvPoly.ofTerms (p.termsList.filterMap F) := rfl
  have hsupp : ∀ t ∈ (derivIn k p).termsList, ∃ u ∈ p.termsList, expAt k u.1 ≠ 0 ∧
      t.1 = setExp k (expAt k u.1 - 1) u.1 := by
    intro t ht
    have hmon : t.1 ∈ (derivIn k p).monomials := List.mem_map_of_mem ht
    rw [hd] at hmon
    obtain ⟨v, hv, hvt⟩ := MvPoly.mem_monomials_ofTerms hmon
    obtain ⟨u, hu, hFu⟩ := List.mem_filterMap.1 hv
    simp only [F] at hFu
    split at hFu
    · cases hFu
    · rename_i h0
      cases hFu
      exact ⟨u, hu, h0, hvt.symm⟩
  have hle : degIn k (derivIn k p) ≤ degIn k p - 1 := by
    rcases foldl_max_cases (fun t : Mono n × Int => expAt k t.1) (derivIn k p).termsList 0 with
      h | ⟨t, ht, h⟩
    · simp only [degIn]
      rw [h]
      exact Nat.zero_le _
    · simp only [degIn]
      rw [h]
      obtain ⟨u, hu, h0, hut⟩ := hsupp t ht
      have hub := (le_foldl_max (fun t : Mono n × Int => expAt k t.1) p.termsList 0).2 u hu
      rw [hut, expAt_setExp _ (lt_of_expAt_ne_zero h0)]
      omega
  apply Nat.le_antisymm hle
  by_cases h0 : degIn k p = 0
  · rw [h0]
    exact Nat.zero_le _
  have hp : p.termsList ≠ [] := by
    intro h
    apply h0
    simp [degIn, h]
  obtain ⟨⟨m, c⟩, hm, hmd⟩ := exists_degIn k p hp
  have hc : c ≠ 0 := p.ne_zero_of_mem_termsList hm
  simp only at hmd
  have he : expAt k m ≠ 0 := by omega
  have hk := lt_of_expAt_ne_zero he
  have hmem : (setExp k (expAt k m - 1) m, c * (expAt k m : Int)) ∈
      p.termsList.filterMap F :=
    List.mem_filterMap.2 ⟨(m, c), hm, by simp [F, he]⟩
  have hnodup : ((p.termsList.filterMap F).map Prod.fst).Nodup := by
    rw [List.map_filterMap]
    have hFG : (fun x => (F x).map Prod.fst) = G ∘ Prod.fst := by
      funext t
      simp only [F, G, Function.comp]
      split <;> rfl
    rw [hFG, ← List.filterMap_map]
    refine List.Pairwise.filterMap G ?_ (MvPoly.Terms.nodup_map_fst p.sorted_termsList)
    intro a a' hne b hb b' hb' hbb
    simp only [G] at hb hb'
    split at hb
    · cases hb
    split at hb'
    · cases hb'
    rename_i ha ha'
    cases hb
    cases hb'
    apply hne
    have e1 := congrArg (expAt k) hbb
    rw [expAt_setExp _ (lt_of_expAt_ne_zero ha), expAt_setExp _ (lt_of_expAt_ne_zero ha')] at e1
    have e2 := congrArg (setExp k 0) hbb
    rw [setExp_zero_setExp, setExp_zero_setExp] at e2
    exact eq_of_setExp_eq e2 (by omega)
  have hcoeff : MvPoly.coeff (setExp k (expAt k m - 1) m) (derivIn k p) =
      c * (expAt k m : Int) := by
    rw [hd, MvPoly.coeff_ofTerms, filter_fst_eq hnodup hmem]
    simp
  have hmon : setExp k (expAt k m - 1) m ∈ (derivIn k p).monomials := by
    rw [MvPoly.mem_monomials_iff, hcoeff]
    exact Int.mul_ne_zero hc (by omega)
  obtain ⟨t, ht, htm⟩ := List.mem_map.1 hmon
  have hge := (le_foldl_max (fun t : Mono n × Int => expAt k t.1) (derivIn k p).termsList 0).2 t ht
  rw [htm, expAt_setExp _ hk] at hge
  simp only [degIn] at hmd ⊢
  omega

/-- The dense view of the derivative in `x_k` has degree `degIn k p - 1` (`degIn_derivIn`). -/
theorem natDegree_toDense_derivIn (k : Nat) (p : Poly n) :
    (toDense k (derivIn k p)).natDegree = degIn k p - 1 := by
  rw [natDegree_toDense, degIn_derivIn]

/-- The resultant `psc f g (deg f) (deg g) 0` of nonzero `f`, `g` by Brown's subresultant
sequence (`DensePoly.resultantOrdered`), with the inputs ordered by degree and the swap sign
`(-1)^{deg f · deg g}`. -/
def resultant (f g : DensePoly (Poly n)) : Poly n :=
  if g.size ≤ f.size then DensePoly.resultantOrdered f g
  else SubresultantMinor.sign (f.natDegree * g.natDegree) * DensePoly.resultantOrdered g f

/-- `resultant` in a monad, by `DensePoly.resultantOrderedM`, which runs `tick` before each Brown
step and each coefficient product and exact division other than sign changes. With
`tick = pure ()` in `Id` it is `resultant` (`resultantM_pure`). -/
def resultantM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : DensePoly (Poly n)) :
    m (Poly n) :=
  if g.size ≤ f.size then DensePoly.resultantOrderedM tick f g
  else do
    let r ← DensePoly.resultantOrderedM tick g f
    tick
    pure (SubresultantMinor.sign (f.natDegree * g.natDegree) * r)

/-- With `tick := pure ()` in `Id`, `resultantM` is `resultant`. -/
theorem resultantM_pure (f g : DensePoly (Poly n)) :
    Id.run (resultantM (pure ()) f g) = resultant f g := by
  unfold resultantM resultant
  split
  · exact DensePoly.resultantOrderedM_pure f g
  · simp [DensePoly.resultantOrderedM_pure]

/-- `psc f g (deg f) (deg g) j` of the dense views `f` and `g` at their degrees (`pscM_id`), in
a monad: the compiled principal subresultant coefficient. A matrix of at most `2 × 2` is
expanded directly (no checkpoint), in a bounded number of coefficient operations. Otherwise, for
nonzero inputs, the coefficient at `j = min (deg f) (deg g)` is the closed form `topPsc` (no
checkpoint) and the resultant (`j = 0`) is computed by Brown's subresultant sequence
(`resultantM`) after one `tick`, ticking inside it before each step and each coefficient
product and exact division other than sign changes. At any other
`j ≤ min (deg f) (deg g)` a matrix of at most `3 × 3` with `0 < j` is expanded directly (no
checkpoint); otherwise the coefficient is read off a Brown run from the top down to the first
polynomial of degree at most `j` (`DensePoly.pscAtM`, ticking before every step; a zero input
in closed form without a tick), with no pseudo-division below degree `j`. The crossover, for
`0 < j < min (deg f) (deg g)`, is measured on bivariate views with coefficients of degree at
most 3 in the base variable (exactly 3 in the leading coefficient) (`reports/data/hexcoverings-psc-single`): the direct expansion takes
0.35–0.50 times the stopped run at size 3, 0.42–1.48 times at size 4, and 1.8–106 times from
size 5 to 8. Above the smaller degree the coefficient is the closed form `0` when the matrix
is nonempty (`DensePoly.coeffMinor_above`), and the empty determinant `1`, expanded directly,
from the larger degree on. -/
def pscM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : DensePoly (Poly n)) (j : Nat) :
    m (Poly n) :=
  if (f.natDegree - j) + (g.natDegree - j) ≤ 2 then
    pure (SubresultantMinor.det
      (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g))
  else if j = min f.natDegree g.natDegree ∧ f ≠ 0 ∧ g ≠ 0 then
    pure (topPsc f g)
  else if j = 0 ∧ f ≠ 0 ∧ g ≠ 0 then do
    tick
    resultantM tick f g
  else if j ≤ min f.natDegree g.natDegree then
    if 0 < j ∧ (f.natDegree - j) + (g.natDegree - j) ≤ 3 then
      pure (SubresultantMinor.det
        (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g))
    else DensePoly.pscAtM tick f g j
  else pure 0

/-- For nonzero `f` and `g` (`hf`, `hg`), `resultant f g` is the resultant
`psc f g (deg f) (deg g) 0` of the views at their degrees. -/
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

/-- With `tick := pure ()` in `Id`, `pscM` is `psc f g (deg f) (deg g) j`, the principal
subresultant coefficient of the views at their degrees. -/
theorem pscM_id (f g : DensePoly (Poly n)) (j : Nat) :
    Id.run (pscM (pure ()) f g j) = psc f g f.natDegree g.natDegree j := by
  have hpsc : psc f g f.natDegree g.natDegree j = DensePoly.Subresultant.coeffMinor j j f g := by
    simp only [psc, DensePoly.Subresultant.pscWith, DensePoly.Subresultant.coeffMinor,
      DensePoly.Subresultant.coeffMinorAt, DensePoly.Subresultant.formalDegree, detSquare]
    rw [DensePoly.natDegree_eq_size_sub_one f, DensePoly.natDegree_eq_size_sub_one g]
  unfold pscM
  split
  · rfl
  · split
    · rename_i h
      obtain ⟨rfl, hf, hg⟩ := h
      exact (psc_top f g hf hg).symm
    · split
      · rename_i h
        obtain ⟨rfl, hf, hg⟩ := h
        exact (resultantM_pure f g).trans (resultant_eq f g hf hg)
      · split
        · rename_i hj
          split
          · rfl
          · rw [psc_eq_getD f g hj, ← DensePoly.pscAt_eq]
            rfl
        · rename_i hsize _ _ hj
          rw [hpsc, DensePoly.coeffMinor_above f g j
            (by rw [← DensePoly.natDegree_eq_size_sub_one f, ← DensePoly.natDegree_eq_size_sub_one g]
                omega)
            (by rw [← DensePoly.natDegree_eq_size_sub_one f, ← DensePoly.natDegree_eq_size_sub_one g]
                omega)]
          rfl

/-- `pscM` without interruption points: the compiled `psc` of the dense views at their
degrees (`pscAt_eq`). -/
def pscAt (f g : DensePoly (Poly n)) (j : Nat) : Poly n := Id.run (pscM (pure ()) f g j)

/-- `pscAt f g j` is the principal subresultant coefficient `psc f g (deg f) (deg g) j`. -/
theorem pscAt_eq (f g : DensePoly (Poly n)) (j : Nat) :
    pscAt f g j = psc f g f.natDegree g.natDegree j :=
  pscM_id f g j

private theorem mulM_pure :
    (MvPoly.mulM (m := Id) (pure PUnit.unit) : Poly n → Poly n → Id (Poly n)) =
      fun a b => pure (a * b) :=
  funext fun a => funext fun b => MvPoly.mulM_id a b

private theorem divM_pure :
    (MvPoly.divM (m := Id) (pure PUnit.unit) : Poly n → Poly n → Id (Poly n)) =
      fun a b => pure (a / b) :=
  funext fun a => funext fun b => MvPoly.divM_id a b

/-- `pscM` with the coefficient products and exact quotients of its Brown runs through
`MvPoly.mulM tick` and `MvPoly.divM tick` (`DensePoly.resultantOrderedWithM`,
`DensePoly.pscAtWithM`), so it polls inside each Brown step, the power of the closed form
`topPsc` through `DensePoly.powNatWith`, and the direct expansions of matrices of at most
`3 × 3` through `SubresultantMinor.detWith`. Between two polls there remain the bounds of
`MvPoly.mulM` and `MvPoly.divM` and the additions of the expansions and of each
pseudo-division. -/
def pscWithM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n)) (j : Nat) :
    m (Poly n) :=
  if (f.natDegree - j) + (g.natDegree - j) ≤ 2 then
    SubresultantMinor.detWith (MvPoly.mulM tick)
      (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g)
  else if j = min f.natDegree g.natDegree ∧ f ≠ 0 ∧ g ≠ 0 then
    if g.size ≤ f.size then DensePoly.powNatWith (MvPoly.mulM tick) g.leadingCoeff (f.size - g.size)
    else DensePoly.powNatWith (MvPoly.mulM tick) f.leadingCoeff (g.size - f.size)
  else if j = 0 ∧ f ≠ 0 ∧ g ≠ 0 then do
    tick
    if g.size ≤ f.size then
      DensePoly.resultantOrderedWithM tick (MvPoly.mulM tick) (MvPoly.divM tick) f g
    else
      let r ← DensePoly.resultantOrderedWithM tick (MvPoly.mulM tick) (MvPoly.divM tick) g f
      MvPoly.mulM tick (SubresultantMinor.sign (f.natDegree * g.natDegree)) r
  else if j ≤ min f.natDegree g.natDegree then
    if 0 < j ∧ (f.natDegree - j) + (g.natDegree - j) ≤ 3 then
      SubresultantMinor.detWith (MvPoly.mulM tick)
        (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g)
    else DensePoly.pscAtWithM tick (MvPoly.mulM tick) (MvPoly.divM tick) f g j
  else pure 0

/-- With the trivial tick in `Id`, `pscWithM` is `pscAt`. -/
theorem pscWithM_id (f g : DensePoly (Poly n)) (j : Nat) :
    Id.run (pscWithM (pure ()) f g j) = pscAt f g j := by
  rw [pscAt]
  unfold pscWithM pscM
  simp only [mulM_pure, divM_pure]
  split
  · exact SubresultantMinor.detWith_pure _
  · split
    · unfold topPsc
      split
      · exact DensePoly.powNatWith_pure _ _
      · exact DensePoly.powNatWith_pure _ _
    · split
      · simp only [Id.run_bind, resultantM_pure]
        unfold resultant
        split
        · exact DensePoly.resultantOrderedWithM_pure f g
        · exact congrArg (SubresultantMinor.sign (f.natDegree * g.natDegree) * ·)
            (DensePoly.resultantOrderedWithM_pure g f)
      · split
        · split
          · exact SubresultantMinor.detWith_pure _
          · exact DensePoly.pscAtWithM_pure f g j
        · rfl

end Poly

/-- `DensePoly.Subresultant.pscsWith Poly.detSquare` in a monad: every principal
subresultant coefficient of the pair from one Brown run (`DensePoly.pscsM`), running
`tick` before every step of the run. -/
def pscsM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n)) :
    m (List (Poly n)) :=
  DensePoly.pscsM tick f g

/-- With `tick := pure ()` in `Id`, `pscsM` is `DensePoly.Subresultant.pscsWith Poly.detSquare`:
the Brown run yields the Laplace determinants, and a zero input has the same closed form. -/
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

/-- With `tick := pure ()` in `Id`, `pairPscsM` is `DensePoly.pairPscsWith Poly.detSquare`. -/
theorem pairPscsM_id (T : List (DensePoly (Poly n))) :
    Id.run (pairPscsM (pure ()) T) = DensePoly.pairPscsWith Poly.detSquare T := by
  induction T with
  | nil => rfl
  | cons r rest ih =>
    simp only [pairPscsM, DensePoly.pairPscsWith, Id.run_bind, Id.run_pure, idRun_flatMapM,
      pscsM_id, ih]

/-- `pscsM` with the coefficient products and exact quotients of the Brown run through
`MvPoly.mulM tick` and `MvPoly.divM tick` (`DensePoly.pscsWithM`): it runs `tick` before every
Brown step, before every coefficient product of a pseudo-division, and within coefficient
products and quotients as `MvPoly.mulM` (rows or heap batches, once for a small product or a
single-term factor) and `MvPoly.divM` (each monomial of the remainder) do. -/
def pscsWithM {m : Type → Type} [Monad m] (tick : m Unit) (f g : DensePoly (Poly n)) :
    m (List (Poly n)) :=
  DensePoly.pscsWithM tick (MvPoly.mulM tick) (MvPoly.divM tick) f g

/-- With `tick := pure ()` in `Id`, `pscsWithM` is
`DensePoly.Subresultant.pscsWith Poly.detSquare`. -/
theorem pscsWithM_id (f g : DensePoly (Poly n)) :
    Id.run (pscsWithM (pure ()) f g) = DensePoly.Subresultant.pscsWith Poly.detSquare f g := by
  rw [pscsWithM, Poly.mulM_pure, Poly.divM_pure, DensePoly.pscsWithM_pure, ← pscsM_id]
  rfl

/-- `pairPscsM` through `pscsWithM`. -/
def pairPscsWithM {m : Type → Type} [Monad m] (tick : m Unit) :
    List (DensePoly (Poly n)) → m (List (Poly n))
  | [] => pure []
  | r :: rest => do
    let here ← rest.flatMapM (pscsWithM tick r)
    return DensePoly.selfPscs r ++ here ++ (← pairPscsWithM tick rest)

/-- With `tick := pure ()` in `Id`, `pairPscsWithM` is `DensePoly.pairPscsWith Poly.detSquare`. -/
theorem pairPscsWithM_id (T : List (DensePoly (Poly n))) :
    Id.run (pairPscsWithM (pure ()) T) = DensePoly.pairPscsWith Poly.detSquare T := by
  induction T with
  | nil => rfl
  | cons r rest ih =>
    simp only [pairPscsWithM, DensePoly.pairPscsWith, Id.run_bind, Id.run_pure, idRun_flatMapM,
      pscsWithM_id, ih]

/-- The coefficient term lists of a dense view, a hashable key for its `==`. -/
def viewKey (r : DensePoly (Poly n)) : List (List (Mono n × Int)) :=
  r.coeffs.toList.map MvPoly.termsList

/-- Two dense views are equal under `==` exactly when their `viewKey`s are. -/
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

/-- With `tick := pure ()` in `Id`, `normSetM` is the left fold that normalizes each member,
drops zero and constant ones and inserts the rest with `insertNew`. -/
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

/-- With `tick := pure ()` in `Id`, `collinsProjectionM` is
`DensePoly.collinsProjectionWith Poly.detSquare`. -/
theorem collinsProjectionM_id (F : List (DensePoly (Poly n))) :
    Id.run (collinsProjectionM (pure ()) F) =
      DensePoly.collinsProjectionWith Poly.detSquare F := by
  simp only [collinsProjectionM, DensePoly.collinsProjectionWith, Id.run_bind, Id.run_pure,
    eraseDupsOnM_id, eraseDupsOn_eq _ beq_viewKey, idRun_flatMapM, pscsM_id, pairPscsM_id]

/-- Raw Collins projection of a family with respect to coordinate `k`:
`HexResultant`'s `collinsProjectionWith` of the dense views, with the
Laplace determinant, normalized, without constants and duplicates, before
factoring. -/
noncomputable def collinsRaw (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  (DensePoly.collinsProjectionWith Poly.detSquare views).foldl (fun out p =>
    let q := Poly.normalize p
    if q = 0 || Poly.isConst q then out else insertNew out q) []

/-- Raw Collins cross terms of two polynomials with respect to coordinate `k`:
the principal subresultant coefficients of every reductum of `q` with every
reductum of `d`. Together with `collinsRaw k [q]` and `collinsRaw k [d]` they
make up `collinsRaw k [q, d]`, up to the sign of each member, since
`psc s r = ± psc r s`. Normalized, without constants and duplicates. -/
noncomputable def crossRaw (k : Nat) (q d : Poly n) : List (Poly n) :=
  let tq := (DensePoly.reducta (Poly.toDense k (Poly.normalize q))).eraseDups
  let td := (DensePoly.reducta (Poly.toDense k (Poly.normalize d))).eraseDups
  (tq.flatMap fun r => td.flatMap fun s =>
    DensePoly.Subresultant.pscsWith Poly.detSquare r s).foldl (fun out p =>
    let p := Poly.normalize p
    if p = 0 || Poly.isConst p then out else insertNew out p) []

/-- `crossRaw` in a monad, running `tick` as `pscsM`, deduplicating the reducta with a hash set
(`eraseDupsOn`). -/
def crossRawM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (q d : Poly n) :
    m (List (Poly n)) := do
  let tq := eraseDupsOn viewKey (DensePoly.reducta (Poly.toDense k (Poly.normalize q)))
  let td := eraseDupsOn viewKey (DensePoly.reducta (Poly.toDense k (Poly.normalize d)))
  let raw ← tq.flatMapM fun r => td.flatMapM fun s => pscsM tick r s
  normSetM tick raw

/-- With `tick := pure ()` in `Id`, `crossRawM` is `crossRaw`. -/
theorem crossRawM_id (k : Nat) (q d : Poly n) :
    Id.run (crossRawM (pure ()) k q d) = crossRaw k q d := by
  simp only [crossRawM, crossRaw, Id.run_bind, eraseDupsOn_eq _ beq_viewKey, idRun_flatMapM,
    pscsM_id, normSetM_id]

/-- The compiled `crossRaw`: `crossRawM` without interruption points, every principal
subresultant coefficient of a pair read off one Brown run. -/
def crossRawImpl (k : Nat) (q d : Poly n) : List (Poly n) := Id.run (crossRawM (pure ()) k q d)

/-- `crossRaw` and `crossRawImpl` agree, so compiled code computes `crossRaw` with `pscsM`:
Brown runs, and a closed form for a zero input. -/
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

/-- With `tick := pure ()` in `Id`, `collinsRawM` is `collinsRaw`. -/
theorem collinsRawM_id (k : Nat) (family : List (Poly n)) :
    Id.run (collinsRawM (pure ()) k family) = collinsRaw k family := by
  simp only [collinsRawM, collinsRaw, Id.run_bind, eraseDupsOnM_id,
    eraseDupsOn_eq _ Poly.beq_termsList, normSetM_id, collinsProjectionM_id]

/-- The compiled `collinsRaw`, and through it `project`: `collinsRawM` without interruption
points, every principal subresultant coefficient of a pair read off one Brown run. -/
def collinsRawImpl (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  Id.run (collinsRawM (pure ()) k family)

/-- `collinsRaw` and `collinsRawImpl` agree, so compiled code computes `collinsRaw` with
`pscsM` on distinct entries and derivative pairs and closed forms for self pairs. -/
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
def projectM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) (k : Nat) (family : List (Poly n)) :
    m (List (Poly n)) := do
  factorSetM tick (← collinsRawM tick k family)

/-- With `tick := pure ()` in `Id`, `projectM` is `project`. -/
theorem projectM_id (k : Nat) (family : List (Poly n)) :
    Id.run (projectM (pure ()) k family) = project k family := by
  simp only [projectM, project, ← collinsRawM_id, ← factorSetM_id]
  rfl

end Hex.Coverings
