/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField.Convert
public import HexRoots.Ticked
public import HexPolyZGcd.SquareFree

public section

/-!
Ticked twins of `AlgebraicRoot.exactFactorWith?` (with `exactFactor?` and `exactEntry?`) and
`AlgebraicRoot.exact?`. The root-free
rejection runs through `rootFreeM`, the isolation through `ZPoly.isolateComplexRootsM?`, and
each candidate's refinement to the enclosing polynomial's Mahler precision through
`RefinedIsolation.refineToM?`. The normalization
and irreducibility checks (the Boolean checker factors `q`; an entry of the retained
factorization is not factored again), the simple-roots check, each candidate's
conversion to a refined isolation, and the disc comparison with the final packaging each run
whole after a tick. `exactM?` runs the factorization of the enclosing polynomial whole after
a tick, once, and then tries each retained factor through `exactEntryM?`; `exactInM?` does the
same, but handles the enclosing polynomial itself through `exactParentEntryM?`, which reuses its
producer's isolation. Each twin returns the value of its pure function together with the equation
identifying them.
-/

namespace Hex

namespace AlgebraicRoot

variable {m : Type → Type} [Monad m]

/-- `HasOnlySimpleRoots q` for nonzero `q`: true when `q` is its own square-free core
(`ZPoly.squareFreeRat_squareFreeCore`), and otherwise decided by the default instance's
rational gcd. -/
@[expose] def simpleRootsDec (q : ZPoly) (hq : q ≠ 0) : Decidable (HasOnlySimpleRoots q) :=
  if h : ZPoly.squareFreeCore q = q then
    isTrue (by have := ZPoly.squareFreeRat_squareFreeCore q hq; rw [h] at this; exact this)
  else inferInstance

/-- `exactFactorWith?` through the ticked root-free test, isolation and refinement. The check
`check ()` runs whole after a tick. -/
@[expose] def exactFactorWithM? (tick : m Unit) (a : AlgebraicRoot) (q : ZPoly)
    (check : Unit → Bool)
    (cert : check () = true → 0 < q.natDegree → ZPoly.Primitive q →
      ZPoly.CheckedIrreducible q) :
    m {r : Option AlgebraicNumber // r = a.exactFactorWith? q check cert} := do
  let free : {b : Bool // b = (q != a.p && rootFree q a.rep.1.square)} ←
    if hq : (q != a.p) = true then do
      tick
      let r ← rootFreeM tick q a.rep.1.square
      pure ⟨r.1, by rw [hq, r.2, Bool.true_and]⟩
    else pure ⟨false, by simp only [Bool.not_eq_true] at hq; rw [hq, Bool.false_and]⟩
  if hfree : free.1 = true then
    pure ⟨none, by unfold exactFactorWith?; rw [ite_eq_left (free.2 ▸ hfree)]⟩
  else
  tick
  if hprim : ZPoly.content q = 1 then
    if hpos : 0 < q.leadingCoeff then
      if hdegree : 0 < q.natDegree then
        if hirred : check () = true then do
          tick
          -- The default instance decides this by a rational gcd; `simpleRootsDec` first tries
          -- the square-free core.
          have : Decidable (HasOnlySimpleRoots q) :=
            simpleRootsDec q fun h => by subst h; exact Nat.lt_irrefl 0 hdegree
          if hsquarefree : HasOnlySimpleRoots q then do
            let iso ← ZPoly.isolateComplexRootsM? tick q hsquarefree (separationDepth q : Int)
            match hi : iso.1 with
            | none =>
              have h0 : ZPoly.isolateComplexRoots? q hsquarefree (separationDepth q : Int) = none :=
                iso.2 ▸ hi
              pure ⟨none, by
                rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
                simp only [hprim, hpos, hdegree, hirred, hsquarefree, h0, dite_true,
                  Option.bind_eq_bind, Option.bind_none]⟩
            | some isolations =>
              have hisolate : ZPoly.isolateComplexRoots? q hsquarefree
                  (separationDepth q : Int) = some isolations := iso.2 ▸ hi
              let refined ← Ticked.arrayMapOpt (f := DyadicRootIsolation.toRefined?)
                (fun i => do tick; pure ⟨i.toRefined?, rfl⟩) isolations
              match hr : refined.1 with
              | none =>
                have h1 : isolations.mapM DyadicRootIsolation.toRefined? = none := refined.2 ▸ hr
                pure ⟨none, by
                  rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
                  simp only [hprim, hpos, hdegree, hirred, hsquarefree, hisolate, h1, dite_true,
                    Option.bind_eq_bind, Option.bind_some, Option.bind_none]⟩
              | some reps =>
                have hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some reps :=
                  refined.2 ▸ hr
                let comparable ← Ticked.arrayMapOpt
                  (f := fun r => (r.refineTo? (mahlerPrec a.p : Int)).unattach)
                  (fun r => do
                    let x ← r.refineToM? tick (mahlerPrec a.p : Int)
                    pure ⟨x.1.unattach, by rw [x.2]⟩) reps
                tick
                pure ⟨do
                  let comparable ← comparable.1
                  let matching ← comparable.toList.find? fun r =>
                    decide ((mahlerPrec a.p : Int) ≤ r.1.square.prec) &&
                      r.1.square.discsMeet a.rep.1.square
                  AlgebraicNumber.ofNormalizedIn? q hprim hpos hdegree
                    (cert hirred hdegree hprim) hsquarefree matching isolations reps hisolate hrefine,
                  by
                    rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
                    simp only [hprim, hpos, hdegree, hirred, hsquarefree, hisolate, hrefine,
                      ← comparable.2, dite_true, Option.bind_eq_bind, Option.bind_some]
                    congr 1; funext c; congr 1; funext r
                    exact AlgebraicNumber.ofNormalizedIn?_eq _ _ _ _ _ _ _ _ _ _ _⟩
          else pure ⟨none, by
              rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
              simp only [hprim, hpos, hdegree, hirred, hsquarefree, dite_true, dite_false]⟩
        else pure ⟨none, by
            rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
            simp only [hprim, hpos, hdegree, hirred, Bool.false_eq_true, dite_true, dite_false]⟩
      else pure ⟨none, by
          rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
          simp only [hprim, hpos, hdegree, dite_true, dite_false]⟩
    else pure ⟨none, by
        rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
        simp only [hprim, hpos, dite_true, dite_false]⟩
  else pure ⟨none, by
      rw [exactFactorWith?_eq, ite_eq_right (free.2 ▸ hfree)]
      simp only [hprim, dite_false]⟩

/-- `exactFactor?` through `exactFactorWithM?`; the Boolean irreducibility checker, which
factors `q`, runs whole after a tick. -/
@[expose] def exactFactorM? (tick : m Unit) (a : AlgebraicRoot) (q : ZPoly) :
    m {r : Option AlgebraicNumber // r = a.exactFactor? q} :=
  a.exactFactorWithM? tick q (fun _ => ZPoly.isIrreducible q)
    (fun h hdegree _ => .ofIsIrreducible h hdegree)

/-- `exactEntry?` through `exactFactorWithM?`; the entry's membership in the retained
factorization certifies its irreducibility, so it is not factored again. -/
@[expose] def exactEntryM? (tick : m Unit) (a : AlgebraicRoot) (work : ZPoly.FactorWork a.p)
    (entry : ZPoly × Nat) (hmem : entry ∈ work.result.factors) :
    m {r : Option AlgebraicNumber // r = a.exactEntry? work entry hmem} :=
  a.exactFactorWithM? tick entry.1 (fun _ => true)
    (fun _ hdegree hprim => .ofFactor work hmem hdegree hprim)

/-- The selection step of `exact?` and `exactIn?`: keep the first success, otherwise try `f`. -/
@[expose] def firstSome {β : Type} (f : β → Option AlgebraicNumber)
    (found : Option AlgebraicNumber) (e : β) : Option AlgebraicNumber :=
  match found with
  | some b => some b
  | none => f e

theorem foldl_firstSome_some {β : Type} (f : β → Option AlgebraicNumber) (b : AlgebraicNumber) :
    (l : List β) → l.foldl (firstSome f) (some b) = some b
  | [] => rfl
  | _ :: l => foldl_firstSome_some f b l

/-- `l.foldl (firstSome f) none` through the twin `g`, stopping at the first success. -/
@[expose] def firstSomeM {β : Type} {f : β → Option AlgebraicNumber}
    (g : (e : β) → m {r : Option AlgebraicNumber // r = f e}) :
    (l : List β) → m {r : Option AlgebraicNumber // r = l.foldl (firstSome f) none}
  | [] => pure ⟨none, rfl⟩
  | e :: l => do
    let r ← g e
    match h : r.1 with
    | some b => pure ⟨some b, by
        simp only [List.foldl_cons, firstSome, ← r.2, h, foldl_firstSome_some]⟩
    | none => do
      let rest ← firstSomeM g l
      pure ⟨rest.1, by simp only [List.foldl_cons, firstSome, ← r.2, h, rest.2]⟩

/-- `exact?` through `exactEntryM?` per factor. The factorization of the enclosing polynomial
runs whole after a tick, and only once. -/
@[expose] def exactM? (tick : m Unit) (a : AlgebraicRoot) :
    m {r : Option AlgebraicNumber // r = a.exact?} := do
  tick
  let work := ZPoly.factorWork a.p
  let r ← firstSomeM (fun e => a.exactEntryM? tick work e.1 e.2)
    work.result.factors.attach.toList
  pure ⟨r.1, by rw [r.2, exact?, ← Array.foldl_toList]; rfl⟩

/-- `exactParentWith?` through `RefinedIsolation.refineToM?` per candidate. The check
`check ()`, and the disc comparison with the final packaging, each run whole after a tick. -/
@[expose] def exactParentWithM? (tick : m Unit) (a : AlgebraicRoot)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined)
    (check : Unit → Bool)
    (cert : check () = true → 0 < a.p.natDegree → ZPoly.Primitive a.p →
      ZPoly.CheckedIrreducible a.p) :
    m {r : Option AlgebraicNumber //
      r = a.exactParentWith? isolations refined hisolate hrefine check cert} := do
  tick
  if hirred : check () = true then do
    let comparable ← Ticked.arrayMapOpt
      (f := fun r => (r.refineTo? (mahlerPrec a.p : Int)).unattach)
      (fun r => do
        let x ← r.refineToM? tick (mahlerPrec a.p : Int)
        pure ⟨x.1.unattach, by rw [x.2]⟩) refined
    tick
    pure ⟨do
      let comparable ← comparable.1
      let matching ← comparable.toList.find? fun r =>
        decide ((mahlerPrec a.p : Int) ≤ r.1.square.prec) &&
          r.1.square.discsMeet a.rep.1.square
      AlgebraicNumber.ofNormalizedIn? a.p a.prim a.pos_lc a.pos_degree
        (cert hirred a.pos_degree a.prim) a.squarefree matching isolations refined hisolate
        hrefine,
      by rw [exactParentWith?, dite_eq_left hirred, comparable.2]⟩
  else pure ⟨none, by rw [exactParentWith?, dite_eq_right hirred]⟩

/-- `exactParent?` through `exactParentWithM?`; the Boolean irreducibility checker runs whole
after a tick. -/
@[expose] def exactParentM? (tick : m Unit) (a : AlgebraicRoot)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined) :
    m {r : Option AlgebraicNumber // r = a.exactParent? isolations refined hisolate hrefine} :=
  a.exactParentWithM? tick isolations refined hisolate hrefine (fun _ => ZPoly.isIrreducible a.p)
    (fun h hdegree _ => .ofIsIrreducible h hdegree)

/-- `exactParentEntry?` through `exactParentWithM?`. -/
@[expose] def exactParentEntryM? (tick : m Unit) (a : AlgebraicRoot) (work : ZPoly.FactorWork a.p)
    (multiplicity : Nat) (hmem : (a.p, multiplicity) ∈ work.result.factors)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined) :
    m {r : Option AlgebraicNumber //
      r = a.exactParentEntry? work multiplicity hmem isolations refined hisolate hrefine} :=
  a.exactParentWithM? tick isolations refined hisolate hrefine (fun _ => true)
    (fun _ hdegree hprim => .ofFactor work hmem hdegree hprim)

/-- `exactIn?` through `exactParentEntryM?` and `exactEntryM?` per factor. The factorization of
the enclosing polynomial runs whole after a tick, and only once. -/
@[expose] def exactInM? (tick : m Unit) (a : AlgebraicRoot)
    (isolations : Array (DyadicRootIsolation a.p))
    (refined : Array (RefinedIsolation a.p))
    (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree
      (separationDepth a.p : Int) = some isolations)
    (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined) :
    m {r : Option AlgebraicNumber // r = a.exactIn? isolations refined hisolate hrefine} := do
  tick
  let work := ZPoly.factorWork a.p
  let r ← firstSomeM
    (f := fun e : {x // x ∈ work.result.factors} =>
      if h : e.1.1 = a.p then
        exactParentEntry? a work e.1.2 (work.mem_of_fst_eq e.2 h) isolations refined hisolate hrefine
      else exactEntry? a work e.1 e.2)
    (fun e =>
      if h : e.1.1 = a.p then do
        let x ← a.exactParentEntryM? tick work e.1.2 (work.mem_of_fst_eq e.2 h) isolations refined
          hisolate hrefine
        pure ⟨x.1, by rw [dif_pos h, x.2]⟩
      else do
        let x ← a.exactEntryM? tick work e.1 e.2
        pure ⟨x.1, by rw [dif_neg h, x.2]⟩)
    work.result.factors.attach.toList
  pure ⟨r.1, by rw [r.2, exactIn?, ← Array.foldl_toList]; rfl⟩

/-- `exact` through `exactM?`. -/
@[expose] def exactM (tick : m Unit) (a : AlgebraicRoot) :
    m {r : AlgebraicNumber // r = a.exact} := do
  let r ← a.exactM? tick
  pure ⟨r.1.getD (Hex.panicWith 0 "AlgebraicRoot.exact: certification failed"), by
    rw [exact, r.2]⟩

end AlgebraicRoot

end Hex
