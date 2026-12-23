/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Refute
public import HexMvGcd.Divide

@[expose] public section

/-!
Export of refutation certificates from covering trees.

Root-count chains are computed by Euclid's algorithm over `ℚ[t]/(m)` for the
irreducible defining polynomial `m` of each exported point, then cleared to
integer representatives with the step identities of `Chain`. Brackets around
a coordinate are refined against the real roots computed by the search until
no other root of the member lies in them. Projection members are factored
with the search's factorizer and matched against the ancestor families.

Export is untrusted and fuelled; `checkRefutation` checks the result.
-/

namespace Hex.Coverings.Cert

open Hex Hex.RealFormula

variable {n : Nat}

/-! # Arithmetic in `ℚ[t]/(m)` -/

/-- Rational coefficients of an integer polynomial. -/
def toQ (p : ZPoly) : DensePoly Rat := DensePoly.ofCoeffs (p.toArray.map fun (c : Int) => (c : Rat))

/-- The default rational polynomial is zero. -/
instance instInhabitedDensePolyRat : Inhabited (DensePoly Rat) := ⟨0⟩

/-- Reduce modulo `m`. -/
def red (mQ a : DensePoly Rat) : DensePoly Rat := a % mQ

/-- Inverse modulo an irreducible `m`. -/
def inv (mQ a : DensePoly Rat) : DensePoly Rat :=
  let r := DensePoly.xgcdLeftMonic a mQ
  red mQ (DensePoly.scale r.gcd.leadingCoeff⁻¹ r.left)

/-- Polynomials in `x` over `ℚ[t]/(m)`, trimmed. -/
abbrev KX := Array (DensePoly Rat)

/-- Drop trailing zero coefficients. -/
def trim (p : KX) : KX := Id.run do
  let mut q := p
  while q.size > 0 && q.back!.isZero do q := q.pop
  return q

/-- Difference `a - b` over `ℚ[t]/(m)`, with reduced coefficients, trimmed. -/
def subK (mQ : DensePoly Rat) (a b : KX) : KX :=
  trim ((Array.range (max a.size b.size)).map fun k =>
    red mQ (a.getD k 0 - b.getD k 0))

/-- Derivative in `x`, trimmed. -/
def derivK (p : KX) : KX :=
  trim ((Array.range (p.size - 1)).map fun k => DensePoly.scale ((k + 1 : Nat) : Rat) p[k + 1]!)

/-- Quotient and remainder over `ℚ[t]/(m)`. An empty divisor, or a dividend shorter than the
divisor, gives `(#[], a)` with `a` as supplied. Otherwise the dividend is reduced once and each
step updates only the `b.size` coefficients it changes; both results are trimmed with reduced
coefficients. -/
def divModK (mQ : DensePoly Rat) (a b : KX) : KX × KX := Id.run do
  if b.size == 0 || a.size < b.size then return (#[], a)
  let lb := inv mQ b.back!
  -- Reduce but do not trim: like main, the first step runs on `a`'s raw top slot.
  let mut r := a.map (red mQ)
  let mut q : KX := Array.replicate (a.size + 1 - b.size) 0
  for _ in [0:a.size + 1] do
    if r.size < b.size then break
    let c := red mQ (r.back! * lb)
    let sh := r.size - b.size
    q := q.set! sh (red mQ (q[sh]! + c))
    -- Only the top `b.size` coefficients of `r` change.
    for k in [0:b.size] do
      r := r.set! (sh + k) (red mQ (r[sh + k]! - c * b[k]!))
    r := trim r
  return (trim q, r)

/-- Clear denominators: `(D · p, D)` with `D > 0`. -/
def clearK (p : KX) : BPoly × Nat :=
  let d := p.foldl (fun acc c => c.toArray.foldl (fun acc q => Nat.lcm acc q.den) acc) 1
  (DensePoly.ofCoeffs (p.map fun c =>
    DensePoly.ofCoeffs (c.toArray.map fun q => (q * (d : Rat)).num)), d)

/-- Exact coefficientwise division of an integer `x`-polynomial by `m`. -/
def divM (m : ZPoly) (p : BPoly) : Option BPoly := do
  let mQ := toQ m
  let cs ← p.toArray.mapM fun c =>
    let qr := (toQ c / mQ, toQ c % mQ)
    if !qr.2.isZero then none else
    if qr.1.toArray.all (·.den == 1) then
      some (DensePoly.ofCoeffs (qr.1.toArray.map (·.num)))
    else none
  return DensePoly.ofCoeffs cs

/-! # Witnesses -/

/-- The witness for fields the checker never reads: `Chain.headLead` and `Step.nextLead`
when the polynomial is `[]`, and the side, sign and point witnesses of a fact whose member
specializes to zero (`Fact.check` returns before reading them). -/
def filler (s : LiteralSample) : SignWitness :=
  { scale := 1, quotient := 0, remainder := 0, sign := 0, cert := s.count }

/-- The chain of a specialized member, with its polynomials. -/
def chainOf (s : LiteralSample) (F : BPoly) : Option (Chain × List BPoly) := do
  let m := s.m
  let mQ := toQ m
  let s0 := trim (F.toArray.map fun c => red mQ (toQ c))
  let (z0, d0) := clearK s0
  let h0 ← divM m (DensePoly.scale (LiteralSample.constZ d0) F - z0)
  if s0.size == 0 then
    return ({ scale := d0, head := z0, carry := h0, headLead := filler s, steps := [] }, [])
  let headLead ← valueWitness s z0.lead
  let s1 := derivK s0
  if s1.size == 0 then
    return ({ scale := d0, head := z0, carry := h0, headLead, steps := [] }, [z0])
  -- Euclid over ℚ(θ): Sᵢ₊₁ = -(Sᵢ₋₁ mod Sᵢ).
  let mut prev := s0
  let mut cur := s1
  -- The derivative of the representative `z₀ = d₀ · S₀` represents `S₀'` at
  -- the same scale.
  let z1 := z0.deriv
  let mut zPrev := (z0, d0)
  let mut zCur := (z1, d0)
  let mut steps : Array Step := #[]
  let mut polys : Array BPoly := #[z0, z1]
  for _ in [0:s0.size + 1] do
    let (q, r) := divModK mQ prev cur
    let next := subK mQ #[] r
    let (zq, dq) := clearK q
    let (zn, dn) := if next.size == 0 then ((0 : BPoly), 1) else clearK next
    let l := Nat.lcm (Nat.lcm zPrev.2 dn) (zCur.2 * dq)
    let c : Int := (l / zPrev.2 : Nat)
    let e : Int := (l / dn : Nat)
    let q' := DensePoly.scale (LiteralSample.constZ ((l / (zCur.2 * dq) : Nat) : Int)) zq
    let resid := DensePoly.scale (LiteralSample.constZ c) zPrev.1 - q' * zCur.1 +
      DensePoly.scale (LiteralSample.constZ e) zn
    let carry ← divM m resid
    if next.size == 0 then
      let last : Step := ⟨c, q', 0, e, carry, filler s⟩
      steps := steps.push last
      return ({ scale := d0, head := z0, carry := h0, headLead, steps := steps.toList },
        polys.toList)
    let nextLead ← valueWitness s zn.lead
    let st : Step := ⟨c, q', zn, e, carry, nextLead⟩
    steps := steps.push st
    polys := polys.push zn
    prev := cur
    cur := next
    zPrev := zCur
    zCur := (zn, dn)
  none

/-- An open dyadic bracket around `b` excluding every other real root. -/
def bracket (b : RAN) (roots : Array RAN) : Nat → Int → Option (Dyadic × Dyadic)
  | 0, _ => none
  | fuel + 1, prec =>
    let (lo, hi) := isolatingBox b prec
    let l := lo.toRat
    let h := hi.toRat
    if roots.all (fun r => r == b || r.ltRat l || r.gtRat h) && b.gtRat l && b.ltRat h then
      some (lo, hi)
    else bracket b roots fuel (2 * prec)

/-- The fact for member `p` of level `j` at a point with coordinates `vals`, given the real
roots `roots` of `p` over `vals.extract 0 (j - 1)`. The exporters isolate those roots once per
prefix and member (`rootsOverM`) and share them across the points of a covering. -/
def factOf (s : LiteralSample) (vals : Array RAN) (j : Nat) (p : Poly n) (roots : Array RAN)
    (fuel : Nat) : Except String Fact := do
  let f := toK j p
  let F := LiteralSample.specialize s.coords j f
  let fill := filler s
  let some (chain, ps) := chainOf s F | throw "internal error: no root-count chain"
  if ps.isEmpty then
    return { chain, lo := 0, hi := 0, loSide := fill, hiSide := fill, loSigns := [],
             hiSigns := [], atPoint := fill }
  let some b := vals[j - 1]? | throw "internal error: a fact above the sample"
  let some (lo, hi) := bracket b roots fuel 8
    | throw s!"{exportFuelName} exportFuel = {fuel} exhausted: bracketing a sample coordinate"
  let some fact := (do
      let (a, d) ← s.coords[j - 1]?
      let d := LiteralSample.constZ d
      let (la, ld) := dyadicFrac lo
      let (ha, hd) := dyadicFrac hi
      let loSide ← valueWitness s (a * ld - la * d)
      let hiSide ← valueWitness s (ha * d - a * hd)
      let loSigns ← ps.mapM fun q => valueWitness s (BPoly.evalAt q la ld)
      let hiSigns ← ps.mapM fun q => valueWitness s (BPoly.evalAt q ha hd)
      let atPoint ← valueWitness s (BPoly.evalAt (ps.headD 0) a d)
      return { chain, lo, hi, loSide, hiSide, loSigns, hiSigns, atPoint : Fact })
    | throw "internal error: no sign witness at a bracket"
  return fact
where
  /-- Kernel list of `p` in its first `j` variables. -/
  toK (j : Nat) (p : Poly n) : KPoly := (MvPoly.Kernel.toList p).map fun (e, c) => (e.take j, c)

/-- Kernel list of `p` in its first `j` variables. -/
abbrev toK (j : Nat) (p : Poly n) : KPoly := factOf.toK j p

/-- A requested fact: member `poly` of level `level`, recorded under the kernel list `key`,
with its real roots `roots` over the first `level - 1` coordinates. -/
structure Request (n : Nat) where
  /-- The level `j` at which roots are counted, in `x_{j-1}` over the first `j - 1`
  coordinates; the member's main variable when `Poly.level poly = j`. -/
  level : Nat
  /-- The member whose root count is requested. -/
  poly : Poly n
  /-- The kernel list under which the fact is recorded, `toK level poly` from `Request.of`. -/
  key : KPoly
  /-- The real roots of `poly` over the first `level - 1` coordinates of the point. -/
  roots : Array RAN

/-- The request for member `p` of level `j`, with its real roots `roots` over the prefix and
the kernel list `toK j p`. -/
def Request.of (j : Nat) (p : Poly n) (roots : Array RAN) : Request n :=
  { level := j, poly := p, key := toK j p, roots }

/-- A point with facts for the requests `reqs`, running `tick` before the sample, through its
export (`exportSampleM`) and before each fact. -/
def pointOfM {m : Type → Type} [Monad m] (tick : m Unit) (vals : Array RAN)
    (reqs : List (Request n)) (budget : Budget) : ExceptT String m Point := do
  tick
  let sample ← exportSampleM tick vals budget.exportDegree budget.exportFuel
  let facts ← reqs.mapM fun r => do
    tick
    return (r.level, r.key,
      ← liftExcept (factOf sample vals r.level r.poly r.roots budget.exportFuel))
  return { sample, facts }

/-- The requests for the bounds of a path level's cell: member `i` of the level's family, at
level `j`, with its real roots `roots[i]` over the level's prefix. -/
def boundRequests (j : Nat) (cell : Cell) (family : List (Poly n)) (roots : Array (Array RAN)) :
    List (Request n) :=
  cell.bounds.filterMap fun i => do pure (Request.of j (← family[i]?) (← roots[i]?))

/-- `projection` in a monad, running `tick` before every step of each Brown run
(`collinsProjectionM`), deduplicating with a hash set
(`eraseDupsOn`, equal to `List.eraseDups`). -/
def projectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (family : List KPoly) :
    m (List KPoly) := do
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (← collinsProjectionM tick views).map MvPoly.Kernel.toList
  return eraseDupsOn id (qs.filter fun q => !q.isEmpty)

/-- `projectionM` with a trivial tick in `Id` is `projection`. -/
theorem projectionM_id (k : Nat) (family : List KPoly) :
    Id.run (projectionM (pure ()) k family) = projection k family := by
  simp only [projectionM, projection, Id.run_bind, Id.run_pure, collinsProjectionM_id,
    eraseDupsOn_eq id (fun _ _ => rfl)]

/-- The value of `o`, or the error `why`. -/
def need {m : Type → Type} [Monad m] {α : Type} (o : Option α) (why : String) :
    ExceptT String m α :=
  match o with
  | some a => pure a
  | none => throw why

/-- The value `o` computes in `m`, or the error `why`: `need` for a computation that runs a
tick. -/
def needM {m : Type → Type} [Monad m] {α : Type} (o : OptionT m α) (why : String) :
    ExceptT String m α := do
  match ← (o.run : m (Option α)) with
  | some a => pure a
  | none => throw why

/-! # Tree export -/

/-- An ancestor cell during export, with the real roots `roots[i]` that the exporter isolated
for family member `i` over the level's prefix (HexCAD's exporter isolates a nullified member's
Lazard evaluation instead). -/
structure LevelInfo (n : Nat) where
  /-- The exported cell, over root indices of `family`. -/
  cell : Cell
  /-- The family of the covering containing the cell. -/
  family : List (Poly n)
  /-- The cell's subfamily: indices into `family`. -/
  members : List Nat
  /-- The real roots `roots[i]` isolated for family member `i` over the level's prefix. -/
  roots : Array (Array RAN)

/-- The requests for the bounds of the path's cells: at each level `j`, member `i` of the
level's family with its roots `roots[i]`, for every bound `i` of the level's cell. -/
def pathRequests (path : List (LevelInfo n)) : List (Request n) :=
  (path.zipIdx 1).flatMap fun (l, j) => boundRequests j l.cell l.family l.roots

/-- `projectionDecline?` on the kernel lists `qs` read in `n` variables: the check an export
makes on the projection members it recomputes, before `prodOfM` factors them. -/
def projectionDeclineK? (limit : Nat) (remedy : String) (n : Nat) (qs : List KPoly) :
    Option String :=
  projectionDecline? limit remedy (qs.map fun q => (MvPoly.Kernel.denote (pad n q) : Poly n))

/-- The product record `q = d · ∏ fᵢ^{eᵢ}` (with `c = 1`) of `q` read in `n` variables,
running `tick` through the factorization of `q`. Each factor `fᵢ` is recorded as `(j, k, e)`:
its first entry `k` in the level-`j` family, which must be among that level's `members`, and
its multiplicity `e` by exact division. Fails if a factor is not such a member or the
remaining cofactor `d` is not constant. The supplied factorizers return no factors for a zero
`q`, giving `d = 0`, which `Prod.check` rejects. The argument `v` is unused. -/
def prodOfM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) (path : List (LevelInfo n)) (v : Nat)
    (q : KPoly) : OptionT m Prod := do
  let qP : Poly n := MvPoly.Kernel.denote (pad n q)
  let mut rest := qP
  let mut factors : Array (Nat × Nat × Nat) := #[]
  for g in (← (Factorizer.factors tick qP : m _)) do
    let j := Poly.level g
    let some l := path[j - 1]? | failure
    let some k := l.family.findIdx? (· == g) | failure
    if !l.members.contains k then failure
    let mut e := 0
    for _ in [0:qP.totalDegree + 1] do
      match MvPoly.divExact? rest g with
      | some r => rest := r; e := e + 1
      | none => break
    factors := factors.push (j, k, e)
  if !Poly.isConst rest then failure
  let d := (rest.termsList.head?.map (·.2)).getD 0
  let _ := v
  return { c := 1, d, factors := factors.toList }

/-- `prodOfM` without a tick. -/
def prodOf (path : List (LevelInfo n)) (v : Nat) (q : KPoly) : Option Prod :=
  Id.run (prodOfM (pure ()) path v q).run

/-- Atom polynomials of a formula, left to right (the order of
`Kernel.atomPolys` on `kernelBody`), in one pass that prepends to `acc`. -/
def qfAtoms (φ : QF n) : List (Poly n) := go φ []
where
  /-- `go φ acc` is the atom polynomials of `φ`, left to right, followed by `acc`. -/
  go : QF n → List (Poly n) → List (Poly n)
    | .atom a, acc => a.p :: acc
    | .tt, acc | .ff, acc => acc
    | .not p, acc => go p acc
    | .and p q, acc | .or p q, acc | .iff p q, acc => go p (go q acc)

/-- Member indices in increasing order without repeats, as the checker's walks along the
family read them (`checkSectorWalk`); the checker accepts them in any order. -/
def sortIndices (ms : List Nat) : List Nat := (ms.mergeSort (· ≤ ·)).eraseReps

/-- Chain cell `i` of sorted endpoints lies in a search cell. -/
def chainIn (es : Array RAN) (i : Nat) : Coverings.Cell → Bool
  | .section r => i % 2 == 1 && es[i / 2]? == some r
  | .sector lo hi =>
    if i % 2 == 1 then (Coverings.Cell.sector lo hi).contains es[i / 2]!
    else
      let L := if i == 0 then none else es[i / 2 - 1]?
      let U := es[i / 2]?
      (match lo, L with
        | none, _ => true | some _, none => false | some l, some x => decide (l ≤ x)) &&
      (match hi, U with
        | none, _ => true | some _, none => false | some h, some x => decide (x ≤ h))

/-- Export a covering over the prefix `s`, running `tick` before each sample
point, projection member, cell and atom. A projection member past `budget.projectionSize`
(`projectionDeclineK?`) fails the export before it is factored. -/
def exportCoverM {m : Type → Type} [Monad m] [Factorizer m] [MonadCharge m] (tick : m Unit) (atoms : List (Poly n))
    (budget : Budget) :
    Nat → Array RAN → List (LevelInfo n) → List (Tree n) → OptionT m Cover
  | 0, _, _, _ => failure
  | fuel + 1, s, path, children => do
    tick
    let k := s.size
    let fam := unionAll (children.map (·.info.boundary))
    let famK := fam.map (toK (k + 1))
    let famIdx := indexOf fam
    let roots ← fam.toArray.mapM fun p => do
      return ((← rootsOverM tick s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray
    let es := sortedEndpoints (children.map (·.info.cell))
    -- The aliases of each endpoint `es[j]`: every member `i` with a root equal to it, in
    -- increasing order of `i`, with the index of its first such root. One hashed lookup in
    -- `es` per root.
    let table := endpointTable es
    let aliasesByRank := roots.zipIdx.foldl (init := Array.replicate es.size #[])
      fun t (rs, i) => rs.zipIdx.foldl (init := t) fun t (r, a) =>
        match endpointIndex es table r with
        | some j => if t[j]!.back?.map (·.1) == some i then t else t.modify j (·.push (i, a))
        | none => t
    let aliasesAt (b : RAN) : List (Nat × Nat) :=
      match endpointIndex es table b with
      | some j => aliasesByRank[j]!.toList
      | none => (roots.toList.zipIdx).filterMap fun (rs, i) => (rs.findIdx? (· == b)).map (i, ·)
    -- Every point of this covering needs facts for the path bounds and the family; their
    -- roots were isolated once, over the path prefixes and over `s`.
    let reqs : List (Request n) :=
      pathRequests path ++ (fam.zip roots.toList).map fun (p, rs) => Request.of (k + 1) p rs
    let chain ← es.toList.mapM fun b => do
      tick
      return { aliases := aliasesAt b,
               point := ← liftOption (← ((pointOfM tick (s.push b) reqs budget).run : m _)).toOption }
    let proj ← if k == 0 then pure [] else do
      let qs ← (projectionM tick k famK : m _)
      if (projectionDeclineK? budget.projectionSize budget.projectionRemedy n qs).isSome then
        failure
      qs.mapM fun q => do
        tick
        prodOfM tick path k q
    let nodes ← children.mapM fun t => do
      tick
      let info := t.info
      let members := sortIndices (← liftOption (info.boundary.mapM fun p => famIdx[p.termsList]?))
      let describe (b : RAN) : Option (Nat × Nat) := (aliasesAt b).find? (members.contains ·.1)
      let cell ← liftOption <| match info.cell with
        | .section r => do let (i, a) ← describe r; pure (Cell.root i a)
        | .sector lo hi => do
          let lo' ← lo.mapM describe
          let hi' ← hi.mapM describe
          pure (Cell.sector lo' hi')
      let point ← liftOption (← ((pointOfM tick (s.push info.sample) reqs budget).run : m _)).toOption
      let level : LevelInfo n := { cell, family := fam, members, roots }
      let path' := path ++ [level]
      match t with
      | .conflict _ =>
        let just := info.boundary ++ info.lower
        let known ← atoms.mapM fun a => do
          tick
          -- Factor `a` only once its level qualifies, as the short-circuit `&&` did.
          if Poly.level a ≤ k + 1 then
            if (← (Factorizer.factors tick a : m _)).all just.contains then
              let f := MvPoly.Kernel.toList a
              let sign ← liftOption (signWitness point.sample f)
              let factors ← if f.isEmpty then pure { c := 1, d := 1, factors := [] }
                else prodOfM tick path' n f
              pure (some { sign, factors : Known })
            else pure none
          else pure none
        pure (Node.conflict cell members point known)
      | .split _ cs =>
        let sub ← exportCoverM tick atoms budget fuel (s.push info.sample) path' cs
        pure (Node.split cell members point sub)
    let owners := slotOwners es (children.map (·.info.cell))
    let assign ← liftOption <| (List.range (2 * es.size + 1)).mapM fun i =>
      match owners with
      | some o => o[i]!
      | none => children.findIdx? fun t => chainIn es i t.info.cell
    return .mk famK proj chain nodes assign

/-- Export a refutation certificate from a covering of `x₀`, running `tick`
before each sample point, projection member, cell and atom. -/
def refutationM {m : Type → Type} [Monad m] [Factorizer m] [MonadCharge m] (tick : m Unit) (φ : QF n) (cover : List (Tree n))
    (budget : Budget := {}) : m (Option RefutationCert) :=
  if n = 0 then pure (some (.mk [] [] [] [] [0]))
  else (exportCoverM tick (qfAtoms φ) budget (n + 1) #[] [] cover).run

/-- Export a refutation certificate from a covering of `x₀`. -/
def refutation (φ : QF n) (cover : List (Tree n)) (budget : Budget := {}) :
    Option RefutationCert :=
  Id.run (refutationM (pure ()) φ cover budget)

end Hex.Coverings.Cert
