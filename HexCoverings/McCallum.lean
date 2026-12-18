/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Resultant
public import HexCoverings.Refute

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

abbrev KPoly := Hex.Coverings.KPoly

/-- Subresultant-chain certificates (`Hex.Coverings.Chain.Cert`) for the resultants of a McCallum
or Lazard projection: `args[i]` for the `i`-th resultant argument (`mcArgs`), and `prim[m][j][i]`
for the `i`-th pair (`pairs`) of member `m`'s coefficients read in `x_j` (`primIn`). A resultant
with a linear input is a substitution and needs none; a missing or rejected certificate leaves
any other to the Laplace determinant (`Hex.Coverings.Chain.resultant`), so the certificates never
change what is checked. -/
structure ResCerts where
  args : List (Option Hex.Coverings.Chain.Witness) := []
  prim : List (List (List (Option Hex.Coverings.Chain.Witness))) := []
  deriving Inhabited

/-- Largest Sylvester matrix that the primitivity check `primIn` expands. A coefficient whose
degree in a base variable is above half this size is refused before it is read in that variable,
so a McCallum or Lazard cover with such a member is not accepted, and a run that needs one falls
back to Collins' operator (`Hex.CAD.Cert.certify`). The cap does not bound the main variable:
the members' coefficient lists in it (`members`) are read first. For a canonical member with
`T` terms in `k + 1` variables and main degree `D`, the compiled split (`bucketsImpl`) costs
`O(T (k + 1) + D + 1)` list and array operations and materializes `D + 1` slots; the kernel's
`buckets` additionally walks the bucket list to each term's degree, `O(T D)`. A non-canonical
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

The checker reads a member's coefficients in its main variable `x_k` off its kernel list, two
passes over the terms, instead of building its dense view: the denotation, renaming and
coefficient extraction of `viewK` dominate kernel replay. For a canonical member the lists are
the kernel lists of the dense view's coefficients (`HexCoveringsTheory.split_eq`). -/

/-- The coefficient of `x_k ^ d` of `f`, its exponents truncated to `x_0, …, x_{k-1}`. -/
def bucket (k d : Nat) (f : KPoly) : KPoly :=
  f.filterMap fun t => if Nat.beq (t.1.getD k 0) d then some (t.1.take k, t.2) else none

/-- The coefficients of `f` in `x_k`, constant first: `buckets k f` has length `degIn k f + 1`,
and its `d`-th entry is `bucket k d f`. One pass finds the degree and a second places each term,
walking to its entry, so the kernel's cost includes the number of terms times the degree.
Compiled code uses `bucketsImpl` (`@[csimp]`), which places each term in an array slot: for `T`
terms of arity `k + 1` and degree `D` it costs `O(T (k + 1) + D + 1)` operations (the exponent
reads `getD` and `take` included), with no per-term walk. -/
def buckets (k : Nat) (f : KPoly) : List KPoly :=
  f.foldr (fun t acc => acc.modify (t.1.getD k 0) ((t.1.take k, t.2) :: ·))
    (List.replicate (degIn k f + 1) [])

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

@[csimp] theorem buckets_eq_impl : @buckets = @bucketsImpl := by
  funext k f
  simp only [buckets, bucketsImpl, foldr_modify_toList, Array.toList_replicate]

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

theorem trim_eq (L : List KPoly) : trim L = (L.reverse.dropWhile (·.isEmpty)).reverse := by
  cases L <;> rfl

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

@[csimp] theorem lzProjection_eq_impl : @lzProjection = @lzProjectionImpl := by
  funext k family rc
  simp only [lzProjection, lzProjectionImpl, Coverings.eraseDupsOn_eq id (fun _ _ => rfl)]

/-! # Native pre-checks

Ticked copies of the basis checks and projections, for a tactic's native pre-check. They are
native only and are not proved equal to the pure functions: the kernel evaluates the pure
checker independently, so these only decide whether a certificate is rejected early. -/

/-- `anyNonzero` with `Hex.Coverings.Chain.resultantM`. Native only (see the section header). -/
def anyNonzeroM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) → m Bool
  | [], _ => pure false
  | (v, w) :: rest, cs => do
    if !(← Hex.Coverings.Chain.resultantM tick k cs.head?.join v w).isEmpty then return true
    anyNonzeroM tick k rest cs.tail

/-- `primIn` with `anyNonzeroM`. Native only (see the section header). -/
def primInM {m : Type → Type} [Monad m] (tick : m Unit) (k j : Nat) (cs : List KPoly)
    (ps : List (Option Hex.Coverings.Chain.Witness) := []) : m Bool := do
  if !(cs.all fun q => 2 * degIn j q ≤ replayDetSize) then return false
  let vs := cs.map (splitIn k j)
  if vs.any (·.length ≤ 1) then return true
  anyNonzeroM tick (k - 1) (pairs vs) ps

/-- `basisOK` with `primInM`, running `tick` before each primitivity check. Native only (see
the section header). -/
def basisOKM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (cs : List (List KPoly))
    (rc : ResCerts) : m Bool :=
  cs.zipIdx.allM fun (c, i) => do
    if !(1 < c.length) then return false
    (List.range k).allM fun j => do
      tick
      primInM tick k j (c.filter (!·.isEmpty)) ((rc.prim.getD i []).getD j [])

/-- `nonzeroRes` with `Hex.Coverings.Chain.resultantM`. Native only (see the section
header). -/
def nonzeroResM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) :
    List (List KPoly × List KPoly) → List (Option Hex.Coverings.Chain.Witness) →
      m (Option (List KPoly))
  | [], _ => pure (some [])
  | (f, g) :: rest, cs => do
    let r ← Hex.Coverings.Chain.resultantM tick k cs.head?.join f g
    if r.isEmpty then return none
    return (← nonzeroResM tick k rest cs.tail).map (r :: ·)

/-- `mcProjection` with `basisOKM` and `nonzeroResM`. Native only (see the section header). -/
def mcProjectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (family : List KPoly)
    (rc : ResCerts := {}) : m (Option (List KPoly)) := do
  let cs := members k family
  if !(← basisOKM tick k cs rc) then return none
  return (← nonzeroResM tick k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id ((cs.flatten.filter (!·.isEmpty)) ++ rs)

/-- `lzProjection` with `basisOKM` and `nonzeroResM`. Native only (see the section header). -/
def lzProjectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (family : List KPoly)
    (rc : ResCerts := {}) : m (Option (List KPoly)) := do
  let cs := members k family
  if !(← basisOKM tick k cs rc) then return none
  return (← nonzeroResM tick k (mcArgs cs) rc.args).map fun rs =>
    Coverings.eraseDupsOn id
      ((cs.flatMap fun c => let c := c.filter (!·.isEmpty); c.head?.toList ++ c.getLast?.toList) ++
        rs)

/-! # Chain certificates -/

/-- Chain certificates for the pairs that `primIn k j cs` reads: none when a coefficient is above
the replay bound or has degree zero in `x_j`, and otherwise one per pair up to the first with a
nonzero resultant. Runs `tick` through each certificate (`Hex.Coverings.Chain.certifyM`). -/
def primCertsM {m : Type → Type} [Monad m] (tick : m Unit) (k j : Nat) (cs : List KPoly) :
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
def resCertsM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (family : List KPoly) :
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
