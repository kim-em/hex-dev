/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Resultant
public import HexCoverings.Refute
public import HexCoverings.DegreeSort

@[expose] public section

/-!
McCallum's and Lazard's projections of a family, as checked by McCallum and Lazard certificates
(`Hex.CAD.Cert`): `mcProjection` and `lzProjection`, the primitivity check `primIn`, and the
subresultant-chain certificates of their resultants (`ResCerts`, `resCerts`). The checks read
the members' coefficient lists off their kernel lists (`split`, `splitIn`, `deriv`), not dense
views.
-/

namespace Hex.CAD.Cert

open Hex Hex.RealFormula Hex.Coverings.Cert

/-- Kernel term lists with integer coefficients (`Hex.Coverings.KPoly`). -/
abbrev KPoly := Hex.Coverings.KPoly

/-- Subresultant-chain certificates (`Hex.Coverings.Chain.Cert`) for the resultants of a McCallum
or Lazard projection: `args[i]` for the `i`-th resultant argument (`mcArgs`), and `prim[m][j][i]`
for the `i`-th pair (`pairs`) of member `m`'s coefficients read in `x_j` (`primIn`). A resultant
with a linear input is a substitution and needs none; a missing or rejected certificate leaves
any other to the Laplace determinant (`Hex.Coverings.Chain.resultant`), so the certificates never
change what is checked. -/
structure ResCerts where
  /-- The certificate of the `i`-th resultant argument (`mcArgs`), if any. -/
  args : List (Option Hex.Coverings.Chain.Witness) := []
  /-- `prim[m][j][i]`: the certificate, if any, of the `i`-th pair (`pairs`) of member `m`'s
  nonzero main-variable coefficients, each read as a polynomial in `x_j` (`splitIn`, `primIn`). -/
  prim : List (List (List (Option Hex.Coverings.Chain.Witness))) := []
  deriving Inhabited

/-- Every point of `rc`, the certificates of a projection of a family in `k + 1` variables, is
`Kron.pointFor`'s (`Hex.Coverings.Chain.Witness.canonical`): the resultant arguments are read in
`k` variables and the primitivity pairs in `k - 1`. It runs `tick` before each present witness,
whose check may recompute `Kron.pointFor`; `ResCerts.canonical` is its run at `Id` with the no-op
tick. -/
def ResCerts.canonicalM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (rc : ResCerts) :
    m Bool := do
  let ok (j : Nat) : Option Hex.Coverings.Chain.Witness → m Bool
    | none => pure true
    | some w => do tick; pure (w.canonical j)
  if !(← rc.args.allM (ok k)) then return false
  rc.prim.allM (·.allM (·.allM (ok (k - 1))))

/-- `ResCerts.canonicalM` at `Id` with the no-op tick. -/
def ResCerts.canonical (k : Nat) (rc : ResCerts) : Bool :=
  Id.run (rc.canonicalM (pure ()) k)

/-- The name reported when a certificate is declined because a resultant witness's point is not
`Kron.pointFor`'s (`ResCerts.canonical`). The kernel's `Kron.check` accepts other points within
`Kron.maxBits`, and a wider point widens the integers it multiplies, each product a single GMP
call that neither heartbeats nor cancellation stops: on one CPU, compiled `Kron.check` of
`Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)` takes 1.4 ms at `pointFor`'s point (63580 bits)
and 487 s at `2^32` bits. -/
def canonicalPointName : String := "resultant witness point (uninterruptible-evaluation guard)"

/-- The decline for a certificate with a resultant witness whose point is not `Kron.pointFor`'s. -/
def nonCanonical : String := s!"{canonicalPointName}: a point is not `Kron.pointFor`'s"

/-- Largest Sylvester matrix that the primitivity check `primIn` expands. A coefficient whose
degree in a base variable is above half this size is refused before it is read in that variable,
so a McCallum or Lazard cover with such a member is not accepted, and a run that needs one falls
back to Collins' operator (`Hex.CAD.Cert.certify`). The cap does not bound the main variable:
the members' coefficient lists in it (`members`) are read first. For a canonical member with
`T` terms in `k + 1` variables and main degree `D`, the compiled split (`bucketsImpl`) costs
`O(T (k + 1) + D + 1)` list and array operations and materializes `D + 1` slots; the kernel's
`buckets` sorts the terms by that degree instead, `O(T (1 + log R) + D)` list steps for `R` runs
of descending degree. A non-canonical
member goes through its dense view instead. -/
def replayDetSize : Nat := 8

/-- Degree of a kernel polynomial in coordinate `k`. -/
def degIn (k : Nat) (f : KPoly) : Nat := f.foldl (fun d t => max d (t.1.getD k 0)) 0

/-- The dense view of a member in `k + 1` variables, with the main variable moved to coordinate
`0`, as in `projection`. -/
def viewK (k : Nat) (f : KPoly) : DensePoly (Poly k) :=
  MvPoly.toUnivariate 0 Mono.lex
    (MvPoly.rename Mono.lex (Hex.Coverings.Cert.toFront k)
      (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-! # Coefficient lists

The checker reads a member's coefficients in its main variable `x_k` off its kernel list, by
sorting its terms by their degree in `x_k`, instead of building its dense view: the denotation, renaming and
coefficient extraction of `viewK` dominate kernel replay. For a canonical member the lists are
the kernel lists of the dense view's coefficients (`HexCoveringsTheory.split_eq`). -/

/-- The coefficient of `x_k ^ d` of `f`, its exponents truncated to `x_0, …, x_{k-1}`. -/
def bucket (k d : Nat) (f : KPoly) : KPoly :=
  f.filterMap fun t => if Nat.beq (t.1.getD k 0) d then some (t.1.take k, t.2) else none

/-- `l` cut or padded with empty lists to length `n`. -/
def pad (n : Nat) (l : List KPoly) : List KPoly := l.take n ++ List.replicate (n - l.length) []

/-- The coefficients of `f` in `x_k`, constant first: `buckets k f` has length `degIn k f + 1`,
and its `d`-th entry is `bucket k d f` (`getD_buckets`). The terms are sorted by their degree
in `x_k` (`Hex.Coverings.DegreeSort.sort`) and grouped in one pass (`DegreeSort.groups`): for
`T` terms in `R` runs and degree `D` this takes `O(T (1 + log R) + D)` list steps besides
reading the exponents. Compiled code uses `bucketsImpl` (`@[csimp]`), which places each term in
an array slot: for `T` terms of arity `k + 1` it costs `O(T (k + 1) + D + 1)` operations (the
exponent reads `getD` and `take` included). -/
def buckets (k : Nat) (f : KPoly) : List KPoly :=
  pad (degIn k f + 1) (Hex.Coverings.DegreeSort.groups
    (Hex.Coverings.DegreeSort.sort (f.map fun t => (t.1.getD k 0, (t.1.take k, t.2)))))

/-- `buckets` with the coefficient lists in an array. -/
def bucketsImpl (k : Nat) (f : KPoly) : List KPoly :=
  (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
    (Array.replicate (degIn k f + 1) [])).toList

private theorem foldr_modify_toList (k : Nat) (f : KPoly) (a : Array KPoly) :
    (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·)) a).toList =
      f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·)) a.toList := by
  induction f with
  | nil => rfl
  | cons t f ih => simp only [List.foldr_cons, Array.toList_modify, ih]

/-- The maximum-exponent fold in `x_k` bounds its initial value and every term's exponent. -/
private theorem le_foldl_degIn (k : Nat) (f : KPoly) :
    ∀ d, d ≤ f.foldl (fun d t => max d (t.1.getD k 0)) d ∧
      ∀ t ∈ f, t.1.getD k 0 ≤ f.foldl (fun d t => max d (t.1.getD k 0)) d := by
  induction f with
  | nil => intro d; simp
  | cons u f ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (max d (u.1.getD k 0))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 t ht

private theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem bucket_cons (k d : Nat) (t : List Nat × Int) (f : KPoly) :
    bucket k d (t :: f) =
      if t.1.getD k 0 = d then (t.1.take k, t.2) :: bucket k d f else bucket k d f := by
  by_cases h : t.1.getD k 0 = d
  · simp only [bucket, List.filterMap_cons, h, Nat.beq_refl, ite_true]
  · simp only [bucket, List.filterMap_cons, beq_false h, h, Bool.false_eq_true, ite_false]

private theorem bucket_eq_nil {k d : Nat} {f : KPoly} (hd : degIn k f < d) : bucket k d f = [] := by
  simp only [bucket, List.filterMap_eq_nil_iff]
  intro t ht
  have h1 := (le_foldl_degIn k f 0).2 t ht
  have h2 : t.1.getD k 0 ≠ d := by unfold degIn at hd; omega
  simp only [beq_false h2, Bool.false_eq_true, ite_false]

private theorem map_ofDeg (k d : Nat) (f : KPoly) :
    (Hex.Coverings.DegreeSort.ofDeg d (f.map fun t => (t.1.getD k 0, (t.1.take k, t.2)))).map
      (·.2) = bucket k d f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rw [bucket_cons, ← ih]
    simp only [List.map_cons, Hex.Coverings.DegreeSort.ofDeg, List.filter_cons]
    by_cases h : t.1.getD k 0 = d
    · simp only [h, beq_self_eq_true, ite_true, List.map_cons]
    · simp only [beq_false_of_ne h, h, Bool.false_eq_true, ite_false]

private theorem getD_pad (n d : Nat) (l : List KPoly) :
    (pad n l).getD d [] = if d < n then l.getD d [] else [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, pad, List.getElem?_append,
    List.length_take]
  by_cases h1 : d < min n l.length
  · have hdn : d < n := (Nat.lt_min.1 h1).1
    rw [ite_eq_left h1, List.getElem?_take, ite_eq_left hdn, ite_eq_left hdn]
  · rw [ite_eq_right h1, List.getElem?_replicate]
    by_cases h2 : d < n
    · have h3 : l.length ≤ d := by omega
      rw [ite_eq_left h2, List.getElem?_eq_none h3]
      split <;> rfl
    · rw [ite_eq_right h2]
      split <;> rfl

/-- The `d`-th entry of `buckets k f`, defaulting to `[]`, is `bucket k d f`. -/
theorem getD_buckets (k : Nat) (f : KPoly) (d : Nat) :
    (buckets k f).getD d [] = bucket k d f := by
  rw [buckets, getD_pad]
  split
  · rw [Hex.Coverings.DegreeSort.getD_groups (Hex.Coverings.DegreeSort.sorted_sort _),
      Hex.Coverings.DegreeSort.ofDeg_sort, List.map_reverse, List.reverse_reverse, map_ofDeg]
  · rw [bucket_eq_nil (by omega)]

/-- `buckets k f` has length `degIn k f + 1`. -/
theorem length_buckets (k : Nat) (f : KPoly) : (buckets k f).length = degIn k f + 1 := by
  simp only [buckets, pad, List.length_append, List.length_take, List.length_replicate]
  omega

/-- If every term's exponent in `x_k` is below `n`, folding the terms into `n` empty buckets
gives `bucket k d f` at index `d` (default `[]`) and keeps the length `n`. -/
private theorem getD_foldr (k : Nat) (f : KPoly) {n : Nat} (hf : ∀ t ∈ f, t.1.getD k 0 < n)
    (d : Nat) :
    (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
      (List.replicate n [])).getD d [] = bucket k d f ∧
    (f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
      (List.replicate n [])).length = n := by
  induction f generalizing d with
  | nil =>
    refine ⟨?_, by simp⟩
    simp only [List.foldr_nil, bucket, List.filterMap_nil]
    rw [List.getD_eq_getElem?_getD]
    by_cases hd : d < n <;> simp [hd]
  | cons u f ih =>
    have ih' := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    have hu := hf u (List.mem_cons_self ..)
    simp only [List.foldr_cons]
    refine ⟨?_, by rw [List.length_modify, (ih' d).2]⟩
    have hb := bucket_cons k d u f
    rw [hb, ← (ih' d).1]
    have hlen := (ih' d).2
    generalize List.foldr _ _ f = L at hlen ⊢
    generalize u.1.getD k 0 = i at hu ⊢
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
    by_cases he : i = d
    · subst he
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · simp only [he, ite_false]
      cases (L[d]?) <;> rfl

/-- `buckets` is `bucketsImpl`; used to compile `buckets`. -/
@[csimp] theorem buckets_eq_impl : @buckets = @bucketsImpl := by
  funext k f
  have hf : ∀ t ∈ f, t.1.getD k 0 < degIn k f + 1 :=
    fun t ht => Nat.lt_succ_of_le ((le_foldl_degIn k f 0).2 t ht)
  have himpl : bucketsImpl k f = f.foldr
      (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
      (List.replicate (degIn k f + 1) []) := by
    simp only [bucketsImpl, foldr_modify_toList, Array.toList_replicate]
  rw [himpl]
  apply List.ext_getElem
  · rw [length_buckets, (getD_foldr k f hf 0).2]
  · intro n h1 h2
    rw [List.getElem_eq_getD [], getD_buckets, List.getElem_eq_getD [], (getD_foldr k f hf n).1]

/-- `trim` for compiled code, in one pass. -/
def trimImpl : List KPoly → List KPoly
  | [] => []
  | x :: xs => match trimImpl xs with
    | [] => if x.isEmpty then [] else [x]
    | ys => x :: ys

/-- Drop the trailing empty lists (`trim_cons`). The reversed list is scanned from its front,
so the kernel's recursion depth does not grow with the length, the member's degree plus one.
Compiled code runs `trimImpl` (`trim_eq_impl`). -/
def trim : List KPoly → List KPoly
  | [] => []
  | x :: xs => ((x :: xs).reverse.dropWhile (·.isEmpty)).reverse

/-- `trim L` drops the trailing empty lists of `L`: it reverses `L`, drops the leading empty
lists and reverses back. -/
theorem trim_eq (L : List KPoly) : trim L = (L.reverse.dropWhile (·.isEmpty)).reverse := by
  cases L <;> rfl

/-- `trim` of a cons, by recursion on the tail: `x :: trim xs`, unless `trim xs` is empty, in
which case `[x]`, or `[]` when `x` is empty. -/
theorem trim_cons (x : KPoly) (xs : List KPoly) :
    trim (x :: xs) = match trim xs with
      | [] => if x.isEmpty then [] else [x]
      | ys => x :: ys := by
  simp only [trim_eq, List.reverse_cons, List.dropWhile_append]
  by_cases h : xs.reverse.dropWhile (·.isEmpty) = []
  · by_cases hx : x.isEmpty <;> simp [h, hx]
  · simp only [List.isEmpty_iff, h, ite_false]
    split
    · next h' => exact absurd (List.reverse_eq_nil_iff.mp h') h
    · simp

/-- `trim` is `trimImpl`; used to compile `trim`. -/
@[csimp]
theorem trim_eq_impl : @trim = @trimImpl := by
  funext L
  induction L with
  | nil => rfl
  | cons x xs ih => rw [trim_cons, trimImpl, ih]

/-- The coefficient lists of a member in its main variable `x_k`, constant first, with a nonempty
last entry: `[]` for `f = []`. -/
def split (k : Nat) (f : KPoly) : List KPoly := trim (buckets k f)

/-- Swap coordinates `i` and `j` of a kernel list. -/
def swapK (i j : Nat) (f : KPoly) : KPoly :=
  f.map fun (e, c) => ((e.set i (e.getD j 0)).set j (e.getD i 0), c)

/-- The coefficient lists of `q`, a kernel list in `k` variables, read in `x_j`: `x_j` and
`x_{k-1}` swapped, then split in `x_{k-1}`. Truncation reorders the terms (`x_{k-1}` takes the
place of `x_j`), so each coefficient is sorted (`MvPoly.Kernel.normalize`). -/
def splitIn (k j : Nat) (q : KPoly) : List KPoly :=
  trim ((buckets (k - 1) (swapK j (k - 1) q)).map MvPoly.Kernel.normalize)

/-- The coefficient lists of each member of a family in `k + 1` variables: `split` of a
canonical member, and otherwise those of its dense view. Either way they are the kernel lists of
the dense view's coefficients (`HexCoveringsTheory.members_eq`). -/
def members (k : Nat) (family : List KPoly) : List (List KPoly) :=
  family.map fun f =>
    if MvPoly.Kernel.isCanonical (k + 1) f then split k f
    else Hex.Coverings.Chain.coeffLists (viewK k f)

/-- The coefficient list of the derivative: `c₀` dropped, `(i + 1) · c_{i+1}` at index `i`. -/
def deriv (c : List KPoly) : List KPoly :=
  c.tail.zipIdx.map fun (x, i) => MvPoly.Kernel.smul ((i + 1 : Nat) : Int) x

/-- The pairs `(vs[i], vs[j])` with `i < j`, in list order. -/
def pairs {α : Type} (vs : List α) : List (α × α) :=
  vs.zipIdx.flatMap fun (v, i) => (vs.drop (i + 1)).map (v, ·)

/-- Some pair of `ps` has a nonzero resultant, the `i`-th computed with the chain certificate
`cs[i]` when there is one (`Hex.Coverings.Chain.resultant`). -/
def anyNonzero (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) → Bool
  | [], _ => false
  | (v, w) :: rest, cs =>
    !(Hex.Coverings.Chain.resultant k cs.head?.join v w).isEmpty || anyNonzero k rest cs.tail

/-- Primitivity in coordinate `x_j` of a member whose nonzero coefficients in its main variable
are `cs`, kernel lists in `k` variables: read in `x_j` (`splitIn`), some coefficient has degree
zero, or two have a nonzero resultant, computed with the chain certificates `ps`, one per pair
(`anyNonzero`). Either way no common divisor of the coefficients has positive degree in `x_j`.
Coefficients above the replay bound in `x_j` are refused before any is read in `x_j`. -/
def primIn (k j : Nat) (cs : List KPoly) (ps : List (Option Hex.Coverings.Chain.Witness) := []) :
    Bool :=
  (cs.all fun q => 2 * degIn j q ≤ replayDetSize) &&
  (let vs := cs.map (splitIn k j)
   vs.any (·.length ≤ 1) || anyNonzero (k - 1) (pairs vs) ps)

/-- The resultant arguments of McCallum's projection of the members with coefficient lists
`cs`: `(f, f′)` for each member of degree at least two, and each pair `(f, g)` in list order. -/
def mcArgs (cs : List (List KPoly)) : List (List KPoly × List KPoly) :=
  cs.filterMap (fun c => if 3 ≤ c.length then some (c, deriv c) else none) ++ pairs cs

/-- The resultants of the arguments `args`, the `i`-th computed with the chain certificate
`cs[i]` when there is one (`Hex.Coverings.Chain.resultant`), or `none` at the first that
vanishes. -/
def nonzeroRes (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) →
      Option (List KPoly)
  | [], _ => some []
  | (f, g) :: rest, cs =>
    let r := Hex.Coverings.Chain.resultant k cs.head?.join f g
    if r.isEmpty then none else (nonzeroRes k rest cs.tail).map (r :: ·)

/-- The members of a family pass the basis checks of McCallum's and Lazard's projections: each
member has positive degree in the main variable and is primitive, certified one base variable
at a time (`primIn`) on its nonzero coefficients. -/
def basisOK (k : Nat) (cs : List (List KPoly)) (rc : ResCerts) : Bool :=
  cs.zipIdx.all fun (c, m) => 1 < c.length &&
    (List.range k).all fun j => primIn k j (c.filter (!·.isEmpty)) ((rc.prim.getD m []).getD j [])

/-- McCallum's projection of a family in `k + 1` variables, as kernel lists in `k` variables, or
`none` unless the family is a basis that a McCallum certificate accepts. Every member must have
positive degree in the main variable and be primitive, certified one base variable at a time
(`primIn`); every resultant `Res(f, f′)` of a member of degree at least two, and `Res(f, g)` of
every pair of members, must be nonzero. The members are the nonzero coefficients of each member
and these resultants, each computed once. The checks apply at every level, including over `ℝ⁰`
(`k = 0`), where the members are integer constants. The coefficients are read off the members'
kernel lists (`members`), and the resultants are computed with the chain certificates `rc` where
there are any (`ResCerts`). -/
def mcProjection (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let cs := members k family
  if !basisOK k cs rc then none else
  (nonzeroRes k (mcArgs cs) rc.args).map fun rs =>
    ((cs.flatten.filter (!·.isEmpty)) ++ rs).eraseDups

/-- `mcProjection` deduplicating with a hash set (`eraseDupsOn`). The compiled `mcProjection`
(`mcProjection_eq_impl`). -/
def mcProjectionImpl (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let cs := members k family
  if !basisOK k cs rc then none else
  (nonzeroRes k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id ((cs.flatten.filter (!·.isEmpty)) ++ rs)

/-- `mcProjection` is `mcProjectionImpl`; used to compile `mcProjection`. -/
@[csimp] theorem mcProjection_eq_impl : @mcProjection = @mcProjectionImpl := by
  funext k family rc
  simp only [mcProjection, mcProjectionImpl, Coverings.eraseDupsOn_eq id (fun _ _ => rfl)]

/-- Lazard's projection of a family in `k + 1` variables, as kernel lists in `k` variables, or
`none` unless the family is a basis that a Lazard certificate accepts. Every member must have
positive degree in the main variable and be primitive, certified one base variable at a time
(`primIn`); every resultant `Res(f, f′)` of a member of degree at least two, and `Res(f, g)` of
every pair of members, must be nonzero. The members are the leading and trailing (lowest
nonzero) coefficients of each member and these resultants. The resultants are computed as in
`mcProjection`. -/
def lzProjection (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let cs := members k family
  if !basisOK k cs rc then none else
  (nonzeroRes k (mcArgs cs) rc.args).map fun rs =>
    ((cs.flatMap fun c => let c := c.filter (!·.isEmpty); c.head?.toList ++ c.getLast?.toList) ++
      rs).eraseDups

/-- `lzProjection` deduplicating with a hash set (`eraseDupsOn`). The compiled `lzProjection`
(`lzProjection_eq_impl`). -/
def lzProjectionImpl (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let cs := members k family
  if !basisOK k cs rc then none else
  (nonzeroRes k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id
      ((cs.flatMap fun c => let c := c.filter (!·.isEmpty); c.head?.toList ++ c.getLast?.toList) ++
        rs)

/-- `lzProjection` is `lzProjectionImpl`; used to compile `lzProjection`. -/
@[csimp] theorem lzProjection_eq_impl : @lzProjection = @lzProjectionImpl := by
  funext k family rc
  simp only [lzProjection, lzProjectionImpl, Coverings.eraseDupsOn_eq id (fun _ _ => rfl)]

/-! # Native pre-checks

Ticked copies of the basis checks and projections, for a tactic's native pre-check. With
`tick = pure ()` in `Id` each is its pure function (`mcProjectionM_id`, `lzProjectionM_id`). -/

/-- `anyNonzero` with `Hex.Coverings.Chain.resultantM`. -/
def anyNonzeroM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) → m Bool
  | [], _ => pure false
  | (v, w) :: rest, cs => do
    if !(← Hex.Coverings.Chain.resultantM tick k cs.head?.join v w).isEmpty then return true
    anyNonzeroM tick k rest cs.tail

/-- `primIn` with `anyNonzeroM`. -/
def primInM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k j : Nat) (cs : List KPoly)
    (ps : List (Option Hex.Coverings.Chain.Witness) := []) : m Bool := do
  if !(cs.all fun q => 2 * degIn j q ≤ replayDetSize) then return false
  let vs := cs.map (splitIn k j)
  if vs.any (·.length ≤ 1) then return true
  anyNonzeroM tick (k - 1) (pairs vs) ps

/-- `basisOK` with `primInM`, running `tick` before each primitivity check. -/
def basisOKM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (cs : List (List KPoly))
    (rc : ResCerts) : m Bool :=
  cs.zipIdx.allM fun (c, i) => do
    if !(1 < c.length) then return false
    (List.range k).allM fun j => do
      tick
      primInM tick k j (c.filter (!·.isEmpty)) ((rc.prim.getD i []).getD j [])

/-- `nonzeroRes` with `Hex.Coverings.Chain.resultantM`. -/
def nonzeroResM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) →
      m (Option (List KPoly))
  | [], _ => pure (some [])
  | (f, g) :: rest, cs => do
    let r ← Hex.Coverings.Chain.resultantM tick k cs.head?.join f g
    if r.isEmpty then return none
    return (← nonzeroResM tick k rest cs.tail).map (r :: ·)

/-- `mcProjection` with `basisOKM` and `nonzeroResM`. -/
def mcProjectionM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (family : List KPoly)
    (rc : ResCerts := {}) : m (Option (List KPoly)) := do
  let cs := members k family
  if !(← basisOKM tick k cs rc) then return none
  return (← nonzeroResM tick k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id ((cs.flatten.filter (!·.isEmpty)) ++ rs)

/-- `lzProjection` with `basisOKM` and `nonzeroResM`. -/
def lzProjectionM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (family : List KPoly)
    (rc : ResCerts := {}) : m (Option (List KPoly)) := do
  let cs := members k family
  if !(← basisOKM tick k cs rc) then return none
  return (← nonzeroResM tick k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id
      ((cs.flatMap fun c => let c := c.filter (!·.isEmpty); c.head?.toList ++ c.getLast?.toList) ++
        rs)

/-- `anyNonzeroM` with the trivial tick in `Id` is `anyNonzero`. -/
theorem anyNonzeroM_id (k : Nat) :
    ∀ (ps : List (List KPoly × List KPoly)) (cs : List (Option Hex.Coverings.Chain.Witness)),
      Id.run (anyNonzeroM (pure ()) k ps cs) = anyNonzero k ps cs
  | [], _ => rfl
  | (v, w) :: rest, cs => by
    simp only [anyNonzeroM, anyNonzero, Id.run_bind, Hex.Coverings.Chain.resultantM_id]
    cases (Hex.Coverings.Chain.resultant k cs.head?.join v w).isEmpty <;>
      simp [anyNonzeroM_id k rest cs.tail]

/-- `primInM` with the trivial tick in `Id` is `primIn`. -/
theorem primInM_id (k j : Nat) (cs : List KPoly) (ps : List (Option Hex.Coverings.Chain.Witness)) :
    Id.run (primInM (pure ()) k j cs ps) = primIn k j cs ps := by
  unfold primInM primIn
  by_cases h₁ : (cs.all fun q => 2 * degIn j q ≤ replayDetSize) <;>
    by_cases h₂ : (cs.map (splitIn k j)).any (·.length ≤ 1) <;>
    simp [h₁, h₂, anyNonzeroM_id]

/-- `basisOKM` with the trivial tick in `Id` is `basisOK`. -/
theorem basisOKM_id (k : Nat) (cs : List (List KPoly)) (rc : ResCerts) :
    Id.run (basisOKM (pure ()) k cs rc) = basisOK k cs rc := by
  unfold basisOKM basisOK
  rw [Hex.Coverings.idRun_allM]
  congr 1
  funext ⟨c, i⟩
  by_cases h : 1 < c.length <;>
    simp [h, Hex.Coverings.idRun_allM, primInM_id]

/-- `nonzeroResM` with the trivial tick in `Id` is `nonzeroRes`. -/
theorem nonzeroResM_id (k : Nat) :
    ∀ (ps : List (List KPoly × List KPoly)) (cs : List (Option Hex.Coverings.Chain.Witness)),
      Id.run (nonzeroResM (pure ()) k ps cs) = nonzeroRes k ps cs
  | [], _ => rfl
  | (f, g) :: rest, cs => by
    simp only [nonzeroResM, nonzeroRes, Id.run_bind, Hex.Coverings.Chain.resultantM_id]
    cases (Hex.Coverings.Chain.resultant k cs.head?.join f g).isEmpty <;>
      simp [nonzeroResM_id k rest cs.tail]

/-- `mcProjectionM` with the trivial tick in `Id` is `mcProjection`. -/
theorem mcProjectionM_id (k : Nat) (family : List KPoly) (rc : ResCerts) :
    Id.run (mcProjectionM (pure ()) k family rc) = mcProjection k family rc := by
  rw [mcProjection_eq_impl]
  unfold mcProjectionM mcProjectionImpl
  cases h : basisOK k (members k family) rc <;>
    simp [basisOKM_id, nonzeroResM_id, h]

/-- `lzProjectionM` with the trivial tick in `Id` is `lzProjection`. -/
theorem lzProjectionM_id (k : Nat) (family : List KPoly) (rc : ResCerts) :
    Id.run (lzProjectionM (pure ()) k family rc) = lzProjection k family rc := by
  rw [lzProjection_eq_impl]
  unfold lzProjectionM lzProjectionImpl
  cases h : basisOK k (members k family) rc <;>
    simp [basisOKM_id, nonzeroResM_id, h]

/-! # Chain certificates -/

/-- Chain certificates for the pairs that `primIn k j cs` reads: none when a coefficient is above
the replay bound or has degree zero in `x_j`, and otherwise one per pair up to the first with a
nonzero resultant. Runs `tick` through each certificate (`Hex.Coverings.Chain.certifyM`). -/
def primCertsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k j : Nat) (cs : List KPoly) :
    m (List (Option Hex.Coverings.Chain.Witness)) := do
  if !(cs.all fun q => 2 * degIn j q ≤ replayDetSize) then return []
  let vs := cs.map (splitIn k j)
  if vs.any (·.length ≤ 1) then return []
  let mut out : Array (Option Hex.Coverings.Chain.Witness) := #[]
  for (v, w) in pairs vs do
    let (c, r) ← Hex.Coverings.Chain.certifyM tick (Hex.Coverings.Chain.Fp (k := k - 1) v)
      (Hex.Coverings.Chain.Fp w)
    out := out.push c
    if !r.isEmpty then break
  return out.toList

/-- `primCertsM` without a tick. -/
def primCerts (k j : Nat) (cs : List KPoly) : List (Option Hex.Coverings.Chain.Witness) :=
  Id.run (primCertsM (pure ()) k j cs)

/-- Chain certificates for the resultants of McCallum's or Lazard's projection of a family in
`k + 1` variables (`ResCerts`), each checked by `check` before it is kept
(`Hex.Coverings.Chain.certify`). The projection then checks each once more as it computes the
resultants. Runs `tick` through each certificate (`Hex.Coverings.Chain.certifyM`). -/
def resCertsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (family : List KPoly) :
    m ResCerts := do
  let cs := members k family
  let args ← (mcArgs cs).mapM fun (f, g) => do
    return (← Hex.Coverings.Chain.certifyM tick (Hex.Coverings.Chain.Fp (k := k) f)
      (Hex.Coverings.Chain.Fp g)).1
  let prim ← cs.mapM fun c =>
    (List.range k).mapM fun j => primCertsM tick k j (c.filter (!·.isEmpty))
  return { args, prim }

/-- `resCertsM` without a tick. -/
def resCerts (k : Nat) (family : List KPoly) : ResCerts :=
  Id.run (resCertsM (pure ()) k family)

end Hex.CAD.Cert
