/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField.IntegerRoots
public import HexRoots.Ticked
public import HexNumberField.TickedExact

public section

/-!
Ticked twin of `ZPoly.algebraicRoots?`. The isolation runs through
`ZPoly.isolateComplexRootsM?` and each root's exactification through
`AlgebraicRoot.exactM?`; the squarefree reduction, each root's conversion to a refined
isolation and the final sort each run whole after a tick. The twin
returns the value of `ZPoly.algebraicRoots?` together with the equation identifying them.
-/

namespace Hex

namespace ZPoly

variable {m : Type → Type} [Monad m]

/-- The isolation and exactification stage of `algebraicRoots?` on the squarefree core `q`. -/
@[expose] def algebraicRootsCoreM? (tick : m Unit) (q : ZPoly) (hprim : ZPoly.content q = 1)
    (hpos : 0 < q.leadingCoeff) (hdeg : 0 < q.natDegree) (hsimple : HasOnlySimpleRoots q) :
    m {r : Option (Array AlgebraicNumber) // r = do
      let isolations ← ZPoly.isolateComplexRoots? q hsimple (separationDepth q : Int)
      let refined ← isolations.mapM DyadicRootIsolation.toRefined?
      let roots ← refined.mapM fun rep =>
        (AlgebraicRoot.ofRefined q hprim hpos hdeg hsimple rep).exact?
      some (roots.toList.mergeSort AlgebraicNumber.rootLe).toArray} := do
  let iso ← ZPoly.isolateComplexRootsM? tick q hsimple (separationDepth q : Int)
  match hi : iso.1 with
  | none => pure ⟨none, by simp [← iso.2, hi]⟩
  | some isolations =>
    let refined ← Ticked.arrayMapOpt (f := DyadicRootIsolation.toRefined?)
      (fun i => do tick; pure ⟨i.toRefined?, rfl⟩) isolations
    match hr : refined.1 with
    | none => pure ⟨none, by simp [← iso.2, hi, ← refined.2, hr]⟩
    | some reps =>
      let roots ← Ticked.arrayMapOpt
        (f := fun rep => (AlgebraicRoot.ofRefined q hprim hpos hdeg hsimple rep).exact?)
        (fun rep => (AlgebraicRoot.ofRefined q hprim hpos hdeg hsimple rep).exactM? tick) reps
      match hx : roots.1 with
      | none => pure ⟨none, by simp [← iso.2, hi, ← refined.2, hr, ← roots.2, hx]⟩
      | some rs => do
        tick
        pure ⟨some (rs.toList.mergeSort AlgebraicNumber.rootLe).toArray, by
          simp [← iso.2, hi, ← refined.2, hr, ← roots.2, hx]⟩

/-- `algebraicRoots?` through `ZPoly.isolateComplexRootsM?`, with ticks around the
squarefree reduction and before each root's conversion, and each root's exactification through
`AlgebraicRoot.exactM?`. -/
@[expose] def algebraicRootsM? (tick : m Unit) (p : ZPoly) :
    m {r : Option (Array AlgebraicNumber) // r = p.algebraicRoots?} :=
  if h0 : p.natDegree = 0 then pure ⟨some #[], by rw [algebraicRoots?, ite_eq_left h0]⟩
  else do
    tick
    match hq : ZPoly.squareFreeCore p with
    | q =>
      tick
      if hprim : ZPoly.content q = 1 then
        if hpos : 0 < q.leadingCoeff then
          if hdeg : 0 < q.natDegree then do
            tick
            -- The square-free core is square-free (`squareFreeRat_squareFreeCore`), so the
            -- rational gcd behind `HasOnlySimpleRoots q` is not recomputed.
            have hsimple : HasOnlySimpleRoots q := by
              subst hq
              exact ZPoly.squareFreeRat_squareFreeCore p fun hp => h0 (by subst hp; rfl)
            let r ← algebraicRootsCoreM? tick q hprim hpos hdeg hsimple
            pure ⟨r.1, by
              rw [algebraicRoots?, ite_eq_right h0]
              subst hq
              simp only [hprim, hpos, hdeg, hsimple, dite_true]
              exact r.2⟩
          else pure ⟨none, by
            rw [algebraicRoots?, ite_eq_right h0]; subst hq
            simp only [hprim, hpos, hdeg, dite_true, dite_false]⟩
        else pure ⟨none, by
          rw [algebraicRoots?, ite_eq_right h0]; subst hq
          simp only [hprim, hpos, dite_true, dite_false]⟩
      else pure ⟨none, by
        rw [algebraicRoots?, ite_eq_right h0]; subst hq
        simp only [hprim, dite_false]⟩

end ZPoly

end Hex
