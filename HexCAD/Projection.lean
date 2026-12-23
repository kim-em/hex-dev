/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection

@[expose] public section

/-!
The complete projection set of a polynomial family, under Collins', McCallum's or
Lazard's operator.

Coordinates are eliminated from the last to the first. Starting from the
normalized factors of the input, the factors with main variable `x_k` are
projected under the chosen operator, and the resulting factors are added to
the levels below, for `k = N - 1, …, 1`. Row `k` of the result (level `k + 1`)
holds the normalized nonconstant factors with main variable `x_k`. The factorizer is
bounded and may return coarse (reducible) factors; a cylindrical
decomposition sign-invariant for every level is still sign-invariant for the
input family.

The *augmented* projection (Hong 1990) also closes the factor sets of the
levels below a bound under the factors of successive derivatives in the main
variable before they are projected. It is intended to separate the free cells
by their signatures; `qe` checks whether the signatures of the true and the
false cells are disjoint, and otherwise retries.

McCallum's operator (McCallum 1998) is smaller: coefficients, discriminants
and pairwise resultants of the factors. It yields an order-invariant
decomposition provided each level is a squarefree basis and no projection
factor vanishes identically over a cell of positive dimension. Under
McCallum's and Lazard's operators `build` checks the basis of each level it
projects (every level above the first) and refuses one that is not a
squarefree basis of primitive polynomials; McCallum's lifting refuses any
nullified factor, over a point too; and `qe` then retries with Collins'.

Lazard's operator (Lazard 1994, McCallum, Parusiński and Paunescu 2019)
keeps only the leading and trailing coefficients besides discriminants and
resultants, and needs no well-orientedness: a factor nullified over a sample
is replaced in the stack by its Lazard evaluation there. The resulting
decomposition is Lazard-valuation-invariant, hence sign-invariant, for every
squarefree basis.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-- The projection operator. -/
inductive Operator where
  /-- Collins' operator: reducta coefficients and principal subresultant
  coefficients. Valid for every input. -/
  | collins
  /-- McCallum's operator: coefficients, discriminants and pairwise
  resultants. Valid when each projected level is a squarefree basis of
  primitive polynomials, which `build` checks, and no projection factor is
  nullified over a cell of the decomposition, which the lifting checks. -/
  | mcCallum
  /-- Lazard's operator: leading and trailing coefficients, discriminants and
  pairwise resultants. Valid for every squarefree basis (McCallum,
  Parusiński and Paunescu 2019), with stacks over a sample cut at the roots
  of the factors' Lazard evaluations. -/
  | lazard
  deriving DecidableEq, Repr, Inhabited

/-- Normalized nonconstant projection factors (coarse when the bounded factorizer stops early),
indexed by main variable:
`levels[k]` holds the factors of level `k + 1`. -/
structure Projection (N : Nat) where
  /-- `levels[k]` holds the factors of level `k + 1`. -/
  levels : Array (List (Poly N))
  /-- The projection operator that produced the factors. -/
  operator : Operator := .collins
  deriving Inhabited

/-- The error raised when McCallum's or Lazard's operator does not apply: a
projection level is not a squarefree basis of primitive polynomials, a member of a
certified level fails its primitivity certificate (`primCertM`) or, under
McCallum's, a projection factor is nullified. -/
def operatorRefused : String :=
  "projection operator does not apply: not a squarefree basis, or a factor is nullified"

namespace Projection

/-- Factors with main variable `x_k`. -/
def level (P : Projection N) (k : Nat) : List (Poly N) := P.levels.getD k []

/-- Factors of levels `1, …, k`, lowest level first. -/
def below (P : Projection N) (k : Nat) : List (Poly N) :=
  (List.range k).flatMap P.level

/-- Number of factors at each level. -/
def sizes (P : Projection N) : List Nat := P.levels.toList.map List.length

/-- `factorSetM` that first divides each input by the factors this call has already found,
factoring only the cofactor. A found irreducible factor that divides the input is one of its
factors, so with irreducible factors the set is the same; each division is exact and fails
fast. `tick` runs before each input and each division. A factorization that stops at a coarse
factor can make the sets differ, which changes the grouping that projection and lifting use.
Certificate export writes each raw projection polynomial as a product of the projection factors
(`prodOfM`, by exact lookup of its `Factorizer.factors` factors), so a different grouping can
make export fail; `certify` and `proveM` then retry with Collins' operator. This serves only
McCallum's and Lazard's raw projection sets, not the input factors that atoms are looked up
in. -/
def factorSetDivM {m : Type → Type} [Monad m] [Coverings.Factorizer m] (tick : m Unit) (ps : List (Poly N)) :
    m (List (Poly N)) := do
  let mut found : Array (Poly N) := #[]
  for p in ps do
    tick
    if p = 0 then continue
    let mut q := p
    for f in found do
      for _ in [0:p.totalDegree] do
        tick
        match MvPoly.divExact? q f with
        | some q' => q := q'
        | none => break
    found := found ++ (← Coverings.Factorizer.factors tick q)
  return eraseDupsOn MvPoly.termsList found.toList

/-- Hashing through the term list, which determines the polynomial: equal polynomials have
equal hashes under the `BEq` of `MvPoly`, the equality of term lists. -/
local instance : Hashable (Poly N) := ⟨fun p => hash p.termsList⟩

/-- Factors filed under their main variables: `levels[k]` lists those with main variable
`x_k`, in the order they were first filed, and `seen[k]` holds the same factors, so that
filing one is a hash-set lookup rather than a scan of its level. Membership uses the `BEq` of
`MvPoly`, as a list scan would. `Filed.empty` and `Filed.file` keep the two in step; a value
built otherwise need not be. -/
structure Filed (N : Nat) where
  /-- `levels[k]` lists the factors with main variable `x_k`, in filing order. -/
  levels : Array (Array (Poly N))
  /-- `seen[k]` holds the factors of `levels[k]`, for membership tests. -/
  seen : Array (Std.HashSet (Poly N))

namespace Filed

/-- No factor filed. -/
def empty : Filed N := ⟨Array.replicate N #[], Array.replicate N {}⟩

/-- File each nonconstant normalized factor under its main variable, unless that level already
has it. -/
def file (t : Filed N) (fs : List (Poly N)) : Filed N :=
  fs.foldl (fun t f =>
    let l := Poly.level f
    if l = 0 || (t.seen.getD (l - 1) {}).contains f then t
    else ⟨t.levels.modify (l - 1) (·.push f), t.seen.modify (l - 1) (·.insert f)⟩) t

/-- The factors with main variable `x_k`, in filing order. -/
def level (t : Filed N) (k : Nat) : List (Poly N) := (t.levels.getD k #[]).toList

end Filed

/-- File the factors of every successive derivative of `f` in `x_k`, running
`tick` before and inside each factorization. -/
def fileDerivsM {m : Type → Type} [Monad m] [Coverings.Factorizer m] (tick : m Unit) (k : Nat)
    (levels : Filed N) (f : Poly N) : m (Filed N) := do
  let mut levels := levels
  let mut d := Poly.derivIn k f
  for _ in [0:Poly.degIn k f] do
    tick
    levels := levels.file (← Coverings.Factorizer.factors tick d)
    d := Poly.derivIn k d
  return levels

/-- Close the factors with main variable `x_k` under taking the factors of
successive derivatives in `x_k`, running `tick` before each factorization. A
factor of a derivative of `f` has smaller degree in `x_k` than `f`, so
processing the degrees from the top down reaches every factor created on the
way. -/
def closeDerivM {m : Type → Type} [Monad m] [Coverings.Factorizer m] (tick : m Unit) (k : Nat)
    (levels : Filed N) : m (Filed N) := do
  let mut levels := levels
  let maxDeg := (levels.levels.getD k #[]).foldl (fun acc f => max acc (Poly.degIn k f)) 0
  for i in [0:maxDeg] do
    let d := maxDeg - i
    for f in (levels.levels.getD k #[]).filter (Poly.degIn k · == d) do
      levels ← fileDerivsM tick k levels f
  return levels

/-- The resultants `Res(f, f′)` of the factors `f` of degree at least two in `x_k` (each
`±lc(f)` times the discriminant) and the pairwise resultants in `x_k` of the factors `fam`, or
`none` if one is zero, running `tick` before each resultant and inside it
(`Poly.pscM` at the views' degrees, `df` and `dg` by `Poly.natDegree_toDense` and `df - 1`
for the derivative by `Poly.natDegree_toDense_derivIn`: a Sylvester matrix of at most `2 × 2`
expanded directly, a nonzero constant input (`Poly.topPsc`) or a zero input in closed form, all
with no further tick; otherwise Brown's sequence after one more tick, ticking inside it
before each step, coefficient product and exact division other than sign changes). Unlike
`discResM` it does not check that the factors are primitive: it is the projection of a
squarefree basis only for factors whose primitivity is established separately, as `buildM`'s
certified levels do with `primCertM`. -/
def resultantsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  let views := fam.map fun f => (Poly.toDense k f, Poly.degIn k f)
  let mut out : List (Poly N) := []
  let mut rest := views
  for f in fam do
    let (vf, df) :: tl := rest | break
    rest := tl
    if df ≥ 2 then
      tick
      let r ← Poly.pscM tick vf (Poly.toDense k (Poly.derivIn k f)) 0
      if r = 0 then failure
      out := r :: out
    for (vg, _) in rest do
      tick
      let r ← Poly.pscM tick vf vg 0
      if r = 0 then failure
      out := r :: out
  return out

/-- For factors `fam` with main variable `x_k`: check that each factor's content in `x_k` is
constant, then return the resultants `Res(f, f′)` of the factors of degree at least two in `x_k` and
the pairwise resultants in `x_k` (`resultantsM`), or `none` if a content is nonconstant or a
resultant is zero, running `tick` before each content and through `resultantsM`. The bounded
factorizer may return coarse factors: one with a repeated or shared factor of positive degree in
`x_k` has a zero discriminant or resultant, and one with a factor of degree zero in `x_k` has a
nonconstant content. -/
def discResM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  for f in fam do
    tick
    if !Poly.isConst (MvPoly.gcdList (Poly.coeffsIn k f).toList) then failure
  resultantsM tick k fam

/-- The resultants `Res(f, f′)` and pairwise resultants of a McCallum or Lazard level:
`discResM`, or `resultantsM` when `certified` says that primitivity is already certified
(`primCertM`), so that the contents are not recomputed. -/
def basisResM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List (Poly N))
    (certified : Bool) : OptionT m (List (Poly N)) :=
  if certified then resultantsM tick k fam else discResM tick k fam

/-- McCallum's projection of the factors `fam` of level `k + 1` (1998): the
coefficients in `x_k` of each factor and `basisResM`, before factoring. -/
def mcCallumRawM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List (Poly N))
    (certified : Bool := false) : OptionT m (List (Poly N)) := do
  return (← basisResM tick k fam certified) ++ fam.flatMap (fun f => (Poly.coeffsIn k f).toList)

/-- `mcCallumRawM` without interruption points. -/
def mcCallumRaw (k : Nat) (fam : List (Poly N)) (certified : Bool := false) :
    Option (List (Poly N)) :=
  Id.run (mcCallumRawM (pure ()) k fam certified).run

/-- For each factor in `fam`, its lowest nonzero coefficient in `x_k` followed by its highest
(both, even when they coincide); nothing for the zero polynomial. -/
def lazardEnds (k : Nat) (fam : List (Poly N)) : List (Poly N) :=
  fam.flatMap fun f =>
    let cs := (Poly.coeffsIn k f).toList.filter (· != 0)
    cs.head?.toList ++ cs.getLast?.toList

/-- Lazard's projection of the factors `fam` of level `k + 1` (1994; proved
by McCallum, Parusiński and Paunescu 2019): the leading and trailing
(lowest nonzero) coefficients in `x_k` of each factor and `basisResM`, before
factoring. -/
def lazardRawM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List (Poly N))
    (certified : Bool := false) : OptionT m (List (Poly N)) := do
  return (← basisResM tick k fam certified) ++ lazardEnds k fam

/-- `lazardRawM` without interruption points. -/
def lazardRaw (k : Nat) (fam : List (Poly N)) (certified : Bool := false) :
    Option (List (Poly N)) :=
  Id.run (lazardRawM (pure ()) k fam certified).run

/-- Primitivity of `f` in `x_k`, certified one base variable at a time as the certificate
checker does (`Hex.CAD.Cert.primIn`): for each `x_j` with `j < k`, some nonzero coefficient is
free of `x_j`, or two have a nonzero resultant in `x_j`. Certified McCallum and Lazard levels
require it. A coefficient of degree above `bound` in `x_j` is refused before any resultant is
computed, as the checker's `primIn` refuses it. `tick` runs before each resultant and inside
it as in `resultantsM` (`Poly.pscM`). -/
def primCertM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (f : Poly N)
    (bound : Nat) : m Bool := do
  let cs := (Poly.coeffsIn k f).toList.filter (· != 0)
  for j in List.range k do
    unless cs.all (Poly.degIn j · ≤ bound) do return false
    if cs.any (Poly.degIn j · == 0) then continue
    let mut found := false
    for (c, i) in cs.zipIdx do
      for c' in cs.drop (i + 1) do
        tick
        if (← Poly.pscM tick (Poly.toDense j c) (Poly.toDense j c') 0) != 0 then
          found := true
          break
      if found then break
    unless found do return false
  return true

/-- `buildM` from the factor set `fs` of its input (`factorSetM`), so that projections of one
input under several operators or augmentations factor it once. A raw projection with a member
past `limit` dense coefficients (`Poly.denseSize`) is declined by name before it is factored
(`projectionDecline?`). -/
def buildFromM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit)
    (fs : List (Poly N)) (augment : Nat := 0) (op : Operator := .collins)
    (certified : Option Nat := none) (limit : Nat := projectionLimit)
    (remedy : String := "a larger projection limit raises it") :
    ExceptT String m (Projection N) := do
  let mut levels : Filed N := Filed.empty.file fs
  for i in [0:N] do
    tick
    let k := N - 1 - i
    if k < augment then levels ← (closeDerivM tick k levels : m _)
    let fam := levels.level k
    if k = 0 then break
    if fam.isEmpty then continue
    if let some d := certified then
      if op != .collins then
        for f in fam do
          unless ← primCertM tick k f d do throw operatorRefused
    let raw ← match op with
      | .collins => collinsRawM tick k fam
      | .mcCallum => do
        let some r ← (mcCallumRawM tick k fam certified.isSome).run | throw operatorRefused
        pure r
      | .lazard => do
        let some r ← (lazardRawM tick k fam certified.isSome).run | throw operatorRefused
        pure r
    if let some e := projectionDecline? limit remedy raw then throw e
    let proj ← match op with
      | .collins => (factorSetM tick raw : m _)
      | .mcCallum | .lazard => (factorSetDivM tick raw : m _)
    levels := levels.file proj
  return ⟨levels.levels.map (·.toList), op⟩

/-- The projection set of `ps` under `op`, running `tick` before each level and factorization,
before every Brown step of a Collins pair (`pscsM`; self pairs are in closed form and run no
tick), and before each resultant evaluated through `Poly.pscM`. Under McCallum's or Lazard's
operator it throws `operatorRefused` when a level above the first is not a squarefree basis
(the first level is not projected); Collins' operator has no squarefree-basis check. With
`certified = some d`, a McCallum or Lazard level above the first is also refused unless every
member satisfies `primCertM` with coefficient bound `d`, checked before the level's resultants
are computed. The levels of the coordinates below `augment`, `x₀` included (whose factors are
never projected), are closed under the factors of successive derivatives.
Under every operator, a level whose raw projection has a member past `limit` dense coefficients
throws the `projectionName` decline. -/
def buildM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit)
    (ps : List (Poly N)) (augment : Nat := 0) (op : Operator := .collins)
    (certified : Option Nat := none) (limit : Nat := projectionLimit)
    (remedy : String := "a larger projection limit raises it") :
    ExceptT String m (Projection N) := do
  buildFromM tick (← (factorSetM tick ps : m _)) augment op certified limit remedy

/-- `buildM` without interruption points. -/
def build (ps : List (Poly N)) (augment : Nat := 0) (op : Operator := .collins)
    (certified : Option Nat := none) (limit : Nat := projectionLimit)
    (remedy : String := "a larger projection limit raises it") :
    Except String (Projection N) :=
  Id.run (buildM (pure ()) ps augment op certified limit remedy).run

end Projection

end Hex.CAD
