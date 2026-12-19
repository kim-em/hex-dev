/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraic.Order
public import HexNumberField.Radical

public section

/-! Real polynomials, sorted roots with multiplicities, and square roots. -/

namespace Hex

/-- A normalized canonical algebraic polynomial with real coefficients. -/
@[expose] def RealAlgebraicPoly :=
  {f : AlgebraicPoly // ∀ a ∈ f.coeffs, a.isReal = true}

namespace RealAlgebraicPoly

/-- The existing normalized algebraic polynomial. -/
@[expose] def toAlgebraic (f : RealAlgebraicPoly) : AlgebraicPoly := f.val

/-- Normalize a real coefficient array with the canonical polynomial normalizer. -/
@[expose] def ofArray (coeffs : Array RealAlgebraicNumber) : RealAlgebraicPoly :=
  ⟨AlgebraicPoly.ofArray (coeffs.map RealAlgebraicNumber.toAlgebraic), by
    intro a ha
    rw [AlgebraicPoly.coeffs_ofArray] at ha
    rw [Array.popWhile_map] at ha
    obtain ⟨b, _, rfl⟩ := Array.mem_map.mp ha
    exact b.property⟩

/-- Check every stored coefficient, rejecting polynomials with nonreal coefficients. -/
@[expose] def ofAlgebraic? (f : AlgebraicPoly) : Option RealAlgebraicPoly :=
  if h : f.coeffs.all AlgebraicNumber.isReal = true then
    some ⟨f, Array.all_eq_true_iff_forall_mem.mp h⟩
  else none

/-- Checked conversion succeeds exactly when every coefficient is real. -/
theorem ofAlgebraic?_isSome (f : AlgebraicPoly) :
    (ofAlgebraic? f).isSome = true ↔ ∀ a ∈ f.coeffs, a.isReal = true := by
  unfold ofAlgebraic?
  split
  · rename_i h
    constructor
    · intro _
      exact Array.all_eq_true_iff_forall_mem.mp h
    · intro _
      rfl
  · rename_i h
    constructor
    · intro hfalse
      cases hfalse
    · intro hr
      exact False.elim (h (Array.all_eq_true_iff_forall_mem.mpr hr))

/-- Successful checked conversion returns the input polynomial itself. -/
theorem ofAlgebraic?_eq_some (f : AlgebraicPoly) (g : RealAlgebraicPoly) :
    ofAlgebraic? f = some g ↔ f = g.toAlgebraic := by
  unfold ofAlgebraic?
  split
  · constructor
    · intro h
      exact congrArg Subtype.val (Option.some.inj h)
    · intro h
      subst h
      rfl
  · rename_i h
    constructor
    · intro h'
      cases h'
    intro hf
    subst hf
    exact absurd (Array.all_eq_true_iff_forall_mem.mpr g.property) h

end RealAlgebraicPoly

/-- A canonical real root with its positive polynomial multiplicity. -/
structure RealRootCount where
  /-- The canonical real value. -/
  root : RealAlgebraicNumber
  /-- Its multiplicity in the polynomial. -/
  multiplicity : Nat
  /-- Only positive multiplicities are stored. -/
  multiplicity_pos : 0 < multiplicity

/-- Real roots of a polynomial, retaining the universal root set of zero. -/
inductive RealRootSet where
  /-- Every real algebraic number is a root. -/
  | all
  /-- A finite array of roots with positive multiplicities. The constructor
  imposes no order or distinctness; `RealAlgebraicPoly.roots` returns
  distinct roots in increasing order. -/
  | finite (roots : Array RealRootCount)

namespace RealRootSet

/-- The entries of `.finite`, and `none` for `.all`. -/
@[expose] def finite? : RealRootSet → Option (Array RealRootCount)
  | .all => none
  | .finite roots => some roots

/-- The finite entries; callers needing universal membership must inspect finite?. -/
@[expose] def toArray (roots : RealRootSet) : Array RealRootCount :=
  roots.finite?.getD #[]

/-- Membership, including the universal root set. -/
@[expose] def contains (roots : RealRootSet) (a : RealAlgebraicNumber) : Bool :=
  match roots with
  | .all => true
  | .finite roots => roots.any fun r => r.root == a

end RealRootSet

namespace RealAlgebraicPoly

/-- Exactify and retain a lazy root precisely when it is real, preserving multiplicity. -/
@[expose] def realRoot? (r : RootCount) : Option RealRootCount := do
  let a ← RealAlgebraicNumber.ofRoot? r.root
  return ⟨a, r.multiplicity, r.multiplicity_pos⟩

/-- `realRoot?` attaches the input multiplicity to each successful `ofRoot?`. -/
theorem realRoot?_eq (r : RootCount) :
    realRoot? r = (RealAlgebraicNumber.ofRoot? r.root).map
      fun a => ⟨a, r.multiplicity, r.multiplicity_pos⟩ := by
  unfold realRoot?
  cases RealAlgebraicNumber.ofRoot? r.root <;> rfl

/-- Extract real roots from an existing root set and sort by exact value. -/
@[expose] noncomputable def realRoots : RootSet → RealRootSet
  | .all => .all
  | .finite roots => .finite
    (((roots.filterMap realRoot?).toList.mergeSort
      (fun a b => decide (a.root ≤ b.root))).toArray)

namespace Internal

/-- Reuse a parent's factorization when exactifying its real entries. Factor
checks and canonical isolation use the existing number-field selector. -/
@[expose] def factorPicker (p : ZPoly) (factors : Factorization)
    (hfactor : ZPoly.factorize p = factors)
    (fallback : RootCount → Option RealRootCount) (r : RootCount) :
    Option RealRootCount :=
  if hp : p = r.root.p then
    if r.root.isReal then do
      let work : ZPoly.FactorWork r.root.p := ⟨factors, by rw [← hp, hfactor]⟩
      let exact := work.result.factors.attach.foldl
        (fun found entry => match found with
          | some a => some a
          | none => r.root.exactEntry? work entry.1 entry.2) none
      let canonical := match exact with
        | some a => a
        | none => Hex.panicWith 0 "AlgebraicRoot.exact: certification failed"
      let a ← RealAlgebraicNumber.ofAlgebraic? canonical
      return ⟨a, r.multiplicity, r.multiplicity_pos⟩
    else none
  else fallback r

set_option backward.isDefEq.respectTransparency false in
/-- Sharing the factor array preserves all checked exactification results. -/
theorem factorPicker_eq (p : ZPoly) (factors : Factorization)
    (hfactor : ZPoly.factorize p = factors) :
    factorPicker p factors hfactor realRoot? = realRoot? := by
  funext r
  unfold factorPicker
  split
  · rename_i hp
    subst hp
    subst hfactor
    change (if r.root.isReal then do
      let a ← RealAlgebraicNumber.ofAlgebraic? (match r.root.exact? with
        | some a => a
        | none => Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")
      pure ⟨a, r.multiplicity, r.multiplicity_pos⟩ else none) = realRoot? r
    unfold realRoot? RealAlgebraicNumber.ofRoot? AlgebraicRoot.exact
    split
    · cases r.root.exact? <;> rfl
    · rfl
  · rfl

/-- Select a canonical parent root from one shared Mahler refinement.
The supplied irreducibility and refinement equations retain the existing
number-field selector's exact result and failure behavior. -/
@[expose] def parentExact? (a : AlgebraicRoot)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined)
    (hirred : ZPoly.isIrreducible a.p = true)
    (comparable : Array (RefinedIsolation a.p))
    (_hcomparable : refined.mapM (fun r =>
      (r.refineTo? (mahlerPrec a.p : Int)).unattach) = some comparable) :
    Option AlgebraicNumber := do
  let matching ← comparable.toList.find? fun r =>
    decide ((mahlerPrec a.p : Int) ≤ r.1.square.prec) &&
      r.1.square.discsMeet a.rep.1.square
  AlgebraicNumber.ofNormalizedIn? a.p a.prim a.pos_lc a.pos_degree
    (.ofIsIrreducible hirred (a.pos_degree)) a.squarefree matching isolations refined hisolate hrefine

set_option backward.isDefEq.respectTransparency false in
/-- Cached refinement preserves the existing complete parent selector. -/
theorem parentExact?_eq (a : AlgebraicRoot)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined)
    (hirred : ZPoly.isIrreducible a.p = true)
    (comparable : Array (RefinedIsolation a.p))
    (hcomparable : refined.mapM (fun r =>
      (r.refineTo? (mahlerPrec a.p : Int)).unattach) = some comparable) :
    parentExact? a isolations refined hisolate hrefine hirred comparable hcomparable =
      a.exactParent? isolations refined hisolate hrefine := by
  unfold parentExact? AlgebraicRoot.exactParent? AlgebraicRoot.exactParentWith?
  simp only [hirred, dite_true, hcomparable, Option.bind_eq_bind, Option.bind_some]

/-- Exactify roots of `p` using cached factors and certified parent refinements. Other
polynomials use the supplied selector; nonreal roots retain early rejection.
The factor fold mirrors `exact?` so the equality proof follows its branches. -/
@[expose] def rootPicker (p : ZPoly) (squarefree : HasOnlySimpleRoots p)
    (isolations : Array (DyadicRootIsolation p))
    (refined : Array (RefinedIsolation p))
    (hisolate : ZPoly.isolateComplexRoots? p squarefree (separationDepth p : Int) =
      some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined)
    (factors : Factorization) (hfactor : ZPoly.factorize p = factors)
    (hirred : ZPoly.isIrreducible p = true)
    (comparable : Array (RefinedIsolation p))
    (hcomparable : refined.mapM (fun r =>
      (r.refineTo? (mahlerPrec p : Int)).unattach) = some comparable)
    (fallback : RootCount → Option RealRootCount) (r : RootCount) :
    Option RealRootCount :=
  if hp : p = r.root.p then
    if r.root.isReal then do
      let work : ZPoly.FactorWork r.root.p := ⟨factors, by rw [← hp, hfactor]⟩
      let exact := work.result.factors.attach.foldl (fun found entry =>
        match found with
        | some a => some a
        | none =>
          if entry.1.1 = p then
            parentExact? r.root (hp ▸ isolations) (hp ▸ refined)
              (by cases hp; exact hisolate) (by cases hp; exact hrefine)
              (hp ▸ hirred) (hp ▸ comparable) (by cases hp; exact hcomparable)
          else r.root.exactEntry? work entry.1 entry.2) none
      let canonical := match exact with
        | some a => a
        | none => Hex.panicWith 0 "AlgebraicRoot.exact: certification failed"
      let a ← RealAlgebraicNumber.ofAlgebraic? canonical
      return ⟨a, r.multiplicity, r.multiplicity_pos⟩
    else none
  else fallback r

set_option backward.isDefEq.respectTransparency false in
/-- Cached factors and Mahler refinement preserve the complete selector. -/
theorem rootPicker_eq (p : ZPoly) (squarefree : HasOnlySimpleRoots p)
    (isolations : Array (DyadicRootIsolation p))
    (refined : Array (RefinedIsolation p))
    (hisolate : ZPoly.isolateComplexRoots? p squarefree (separationDepth p : Int) =
      some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined)
    (factors : Factorization) (hfactor : ZPoly.factorize p = factors)
    (hirred : ZPoly.isIrreducible p = true)
    (comparable : Array (RefinedIsolation p))
    (hcomparable : refined.mapM (fun r =>
      (r.refineTo? (mahlerPrec p : Int)).unattach) = some comparable) :
    rootPicker p squarefree isolations refined hisolate hrefine factors hfactor
      hirred comparable hcomparable realRoot? = realRoot? := by
  funext r
  unfold rootPicker
  split
  · rename_i hp
    cases hp
    subst hfactor
    have hexact : (ZPoly.factorWork r.root.p).result.factors.attach.foldl (fun found entry =>
        match found with
        | some a => some a
        | none =>
          if entry.1.1 = r.root.p then
            parentExact? r.root isolations refined hisolate hrefine hirred
              comparable hcomparable
          else r.root.exactEntry? (ZPoly.factorWork r.root.p) entry.1 entry.2) none =
        r.root.exact? := by
      unfold AlgebraicRoot.exact?
      refine congrArg
        (fun f => Array.foldl f none (ZPoly.factorWork r.root.p).result.factors.attach) ?_
      funext found entry
      cases found with
      | some a => rfl
      | none =>
        dsimp only
        split
        · rename_i h
          rw [parentExact?_eq, AlgebraicRoot.exactParent?_eq,
            AlgebraicRoot.exactEntry?_eq_exactFactor? _ _ _ _ (by rw [h]; exact hirred), h]
        · rfl
    change (if r.root.isReal then do
      let a ← RealAlgebraicNumber.ofAlgebraic? (match
        (ZPoly.factorWork r.root.p).result.factors.attach.foldl (fun found entry =>
          match found with
          | some a => some a
          | none =>
            if entry.1.1 = r.root.p then
              parentExact? r.root isolations refined hisolate hrefine hirred
                comparable hcomparable
            else r.root.exactEntry? (ZPoly.factorWork r.root.p) entry.1 entry.2) none with
        | some a => a
        | none => Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")
      pure ⟨a, r.multiplicity, r.multiplicity_pos⟩ else none) = realRoot? r
    rw [hexact]
    unfold realRoot? RealAlgebraicNumber.ofRoot? AlgebraicRoot.exact
    split
    · cases r.root.exact? <;> rfl
    · rfl
  · rfl

/-- Share factorization within groups with at least two real entries, and
parent isolation and Mahler refinement when that parent is irreducible. Other groups
use the original selector. Return a concrete pair and prevent inlining: returning only a
function lets compiler uncurrying rebuild the cache on every application.
The cache contains functions and polynomial keys, without changing root storage. -/
@[noinline, expose] def rootSelectors (roots : Array RootCount) :
    Array ZPoly × (RootCount → Option RealRootCount) :=
  roots.foldl (fun (state : Array ZPoly × (RootCount → Option RealRootCount)) (r : RootCount) =>
    if !r.root.isReal || state.1.contains r.root.p then state
    else
      let seen := state.1.push r.root.p
      if (roots.countP fun s => s.root.isReal && s.root.p == r.root.p) < 2 then
        (seen, state.2)
      else
        let factors := ZPoly.factorize r.root.p
        let fallback := factorPicker r.root.p factors rfl state.2
        if !(factors.factors.any fun entry => entry.1 == r.root.p) then
          (seen, fallback)
        else
          let checked := decide (factors.scalar.natAbs = 1) &&
            factors.factors.size == 1 &&
            match factors.factors.toList with
            | [entry] => decide (entry.2 = 1)
            | _ => false
          if hi : checked = true then
            have hirred : ZPoly.isIrreducible r.root.p = true := by
              have hp : r.root.p ≠ 0 := by
                intro hz
                have hdegree := r.root.pos_degree
                rw [hz] at hdegree
                exact (Nat.lt_irrefl 0) hdegree
              have hd : r.root.p.natDegree ≠ 0 := Nat.ne_of_gt r.root.pos_degree
              simp only [ZPoly.isIrreducible, hp, hd, ite_false]
              exact hi
            match hisolate : ZPoly.isolateComplexRoots? r.root.p r.root.squarefree
                (separationDepth r.root.p : Int) with
            | none => (seen, fallback)
            | some isolations =>
              match hrefine : isolations.mapM DyadicRootIsolation.toRefined? with
              | none => (seen, fallback)
              | some refined =>
                match hcomparable : refined.mapM (fun s =>
                    (s.refineTo? (mahlerPrec r.root.p : Int)).unattach) with
                | none => (seen, fallback)
                | some comparable =>
                  (seen, rootPicker r.root.p r.root.squarefree isolations refined
                    hisolate hrefine factors rfl hirred comparable hcomparable fallback)
          else (seen, fallback)) (#[], realRoot?)

/-- Every cached selector is identical to independent exactification. -/
theorem rootSelectors_eq (roots : Array RootCount) : (rootSelectors roots).2 = realRoot? := by
  unfold rootSelectors
  apply Array.foldl_induction (as := roots)
    (motive := fun _ (state : Array ZPoly × (RootCount → Option RealRootCount)) =>
      state.2 = realRoot?)
  · rfl
  · intro i state hstate
    dsimp only
    split
    · exact hstate
    · split
      · exact hstate
      · split
        · dsimp only
          rw [hstate]
          exact factorPicker_eq _ _ _
        · split
          · split
            · dsimp only
              rw [hstate]
              exact factorPicker_eq _ _ _
            · split
              · dsimp only
                rw [hstate]
                exact factorPicker_eq _ _ _
              · split
                · dsimp only
                  rw [hstate]
                  exact factorPicker_eq _ _ _
                · dsimp only
                  rw [hstate, factorPicker_eq]
                  apply rootPicker_eq
          · dsimp only
            rw [hstate]
            exact factorPicker_eq _ _ _

end Internal

/-- Real-root filtering with parent isolation shared across real entries. -/
@[expose] def realRootsImpl : RootSet → RealRootSet
  | .all => .all
  | .finite roots => .finite
    (((roots.filterMap (Internal.rootSelectors roots).2).toList.mergeSort
      (fun a b => decide (a.root ≤ b.root))).toArray)

/-- Compile through certified reuse without changing the public root result,
its canonical representatives, multiplicities, order or checked failures. -/
@[csimp] theorem realRoots_eq_impl : realRoots = realRootsImpl := by
  funext roots
  cases roots with
  | all => rfl
  | finite roots => simp only [realRoots, realRootsImpl, Internal.rootSelectors_eq]

/-- Real roots in increasing order, with multiplicities and the zero case preserved. -/
@[expose] def roots (f : RealAlgebraicPoly) : RealRootSet :=
  realRoots f.toAlgebraic.roots

end RealAlgebraicPoly

/-- Distinct real roots of an integer polynomial, sorted by exact comparison.
Every constant, including zero, inherits the empty-array convention. -/
@[expose] def ZPoly.realAlgebraicRoots (p : ZPoly) : Array RealAlgebraicNumber :=
  (((p.algebraicRoots.filterMap RealAlgebraicNumber.ofAlgebraic?).toList.mergeSort
    (fun a b => decide (a ≤ b))).toArray)

namespace RealAlgebraicNumber

/-- Select the unique nonnegative root of the square-root polynomial.
This entry point checks the argument sign and rejects negative inputs. -/
@[expose] def sqrtRoot? (a : RealAlgebraicNumber) : Option RealAlgebraicNumber :=
  if a < 0 then none else ofAlgebraic? a.toAlgebraic.sqrt

/-- Return the nonnegative square root, or none for a negative argument. -/
@[expose] def sqrt? (a : RealAlgebraicNumber) : Option RealAlgebraicNumber :=
  sqrtRoot? a

/-- Square root of a nonnegative argument. The companion proves selection succeeds,
so the fallback is unreachable-by-pipeline-invariant under the supplied hypothesis. -/
@[expose] def sqrt (a : RealAlgebraicNumber) (_h : 0 ≤ a) : RealAlgebraicNumber :=
  a.sqrt?.getD (Hex.panicWith zero "RealAlgebraicNumber.sqrt: nonnegative root not found")

end RealAlgebraicNumber
end Hex
