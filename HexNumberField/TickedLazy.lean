/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField.Lazy
public import HexNumberField.TickedExact

public section

/-!
Ticked twins of the eliminant pipeline of lazy and canonical arithmetic: the selection of an
eliminant's root (`withEliminant?`, `ofEliminant?`), its exactification (`exactEliminant?`,
`exactEliminant`), and canonical addition and multiplication. Direct certification runs
through `certifyAtomM?`, the global fallback through `ZPoly.isolateComplexRootsM?`, operand
refinement through `RefinedIsolation.refineToM?` and exactification through `exactM?` and
`exactInM?`. The square-free core of the eliminant runs whole after a tick. Each twin returns
the value of its pure counterpart together with the equation identifying them, except the
canonical operations, whose eliminant twins carry an `_id` lemma instead.
-/

namespace Hex

namespace AlgebraicRoot

variable {m : Type → Type} [Monad m]

/-- `isolateAt?` through `certifyAtomM?`. A tick follows `certifyAtomM?` whatever it returns,
and the conversion to a refined isolation runs whole after it. -/
@[expose] def isolateAtM? (tick : m Unit) (p : ZPoly) (ball : DyadicComplexBall) (prec : Int) :
    m {r : Option (RefinedIsolation p) // r = isolateAt? p ball prec} :=
  if h1 : p.natDegree = 1 then pure ⟨none, by rw [isolateAt?, ite_eq_left h1]⟩
  else do
    let re := ball.re.roundDown (prec + 2)
    let im := ball.im.roundDown (prec + 2)
    let s : DyadicSquare := ⟨re, im, prec⟩
    if hc : ball.radius + GaussDyadic.hi (ball.re - re, ball.im - im) ≤ s.halfWidth then do
      let iso ← certifyAtomM? tick p s
      tick
      pure ⟨iso.1.bind DyadicRootIsolation.toRefined?, by
        rw [isolateAt?, ite_eq_right h1, iso.2]
        simp only [re, im, s] at hc ⊢
        simp only [hc, ↓reduceIte, Option.bind_eq_bind]⟩
    else pure ⟨none, by
      rw [isolateAt?, ite_eq_right h1]
      simp only [re, im, s] at hc ⊢
      simp only [hc, ↓reduceIte]⟩

/-- `withEliminant?` through `isolateAtM?`, `ZPoly.isolateComplexRootsM?` and the consumers'
twins. The square-free core and the content check each run whole after a tick, as do the
conversion of each isolation to a refined isolation and the selection of the isolation meeting
the ball. -/
@[expose] def withEliminantM? {α : Type} (tick : m Unit) (raw : ZPoly)
    {ballAt : Int → Option DyadicComplexBall}
    (ballAtM : (prec : Int) → m {b : Option DyadicComplexBall // b = ballAt prec})
    {finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α}
    (finishM : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      (hisolate : ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations) →
      (hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some refined) →
      m {r : Option α // r = finish a isolations refined hisolate hrefine})
    {localFinish : AlgebraicRoot → Option α}
    (localFinishM : (a : AlgebraicRoot) → m {r : Option α // r = localFinish a}) :
    m {r : Option α // r = withEliminant? raw ballAt finish localFinish} := do
  tick
  match hp : ZPoly.squareFreeCore raw with
  | p =>
  tick
  if hprim : ZPoly.content p = 1 then
    if hpos : 0 < p.leadingCoeff then
      if hdegree : 0 < p.natDegree then
        have hsimple : HasOnlySimpleRoots p := hp ▸ ZPoly.squareFreeCore_simple raw (hp ▸ hdegree)
        let b ← ballAtM (separationDepth p : Int)
        match hb : b.1 with
        | none => pure ⟨none, by
            subst hp
            rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
            simp only [← b.2, hb, Option.bind_eq_bind,
              Option.bind_none]⟩
        | some ball =>
          let i ← isolateAtM? tick p ball (separationDepth p : Int)
          match hi : i.1 with
          | some matching => do
            let r ← localFinishM
              { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                squarefree := hsimple, x := SimpleRoot.mk matching,
                rep := matching, rep_mk := rfl }
            pure ⟨r.1, by
              subst hp
              rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
              simp only [← b.2, hb, Option.bind_eq_bind,
                Option.bind_some]
              rw [← i.2, hi]
              exact r.2⟩
          | none => do
            let iso ← ZPoly.isolateComplexRootsM? tick p hsimple (separationDepth p : Int)
            match hiso : iso.1 with
            | none => pure ⟨none, by
                subst hp
                rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
                simp only [← b.2, hb, Option.bind_eq_bind,
                  Option.bind_some]
                rw [← i.2, hi]
                dsimp only
                split
                · rfl
                · rename_i h; rw [← iso.2, hiso] at h; cases h⟩
            | some isolations =>
              have hisolate : ZPoly.isolateComplexRoots? p hsimple (separationDepth p : Int) =
                  some isolations := iso.2 ▸ hiso
              let refined ← Ticked.arrayMapOpt (f := DyadicRootIsolation.toRefined?)
                (fun i => do tick; pure ⟨i.toRefined?, rfl⟩) isolations
              match hr : refined.1 with
              | none => pure ⟨none, by
                  subst hp
                  rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
                  simp only [← b.2, hb, Option.bind_eq_bind,
                    Option.bind_some]
                  rw [← i.2, hi]
                  dsimp only
                  split
                  · rename_i h; simp only [hisolate, reduceCtorEq] at h
                  · rename_i h; rw [hisolate] at h; cases h
                    split
                    · rfl
                    · rename_i h'; simp only [← refined.2, hr, reduceCtorEq] at h'⟩
              | some reps =>
                have hrefine : isolations.mapM DyadicRootIsolation.toRefined? = some reps :=
                  refined.2 ▸ hr
                tick
                match hm : reps.toList.filter fun r => r.1.square.meetsBall ball with
                | [matching] => do
                  let a : AlgebraicRoot :=
                    { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                      squarefree := hsimple, x := SimpleRoot.mk matching,
                      rep := matching, rep_mk := rfl }
                  let r ← finishM a isolations reps hisolate hrefine
                  pure ⟨r.1, by
                    subst hp
                    rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
                    simp only [← b.2, hb, Option.bind_eq_bind, Option.bind_some]
                    rw [← i.2, hi]
                    dsimp only
                    split
                    · rename_i h; simp only [hisolate, reduceCtorEq] at h
                    · rename_i h; rw [hisolate] at h; cases h
                      split
                      · rename_i h'; simp only [hrefine, reduceCtorEq] at h'
                      · rename_i h'; rw [hrefine] at h'; cases h'
                        simp only [hm]
                        exact r.2⟩
                | [] => pure ⟨none, by
                    subst hp
                    rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
                    simp only [← b.2, hb, Option.bind_eq_bind, Option.bind_some]
                    rw [← i.2, hi]
                    dsimp only
                    split
                    · rename_i h; simp only [hisolate, reduceCtorEq] at h
                    · rename_i h; rw [hisolate] at h; cases h
                      split
                      · rename_i h'; simp only [hrefine, reduceCtorEq] at h'
                      · rename_i h'; rw [hrefine] at h'; cases h'
                        simp only [hm]⟩
                | _ :: _ :: _ => pure ⟨none, by
                    subst hp
                    rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_left hdegree]
                    simp only [← b.2, hb, Option.bind_eq_bind, Option.bind_some]
                    rw [← i.2, hi]
                    dsimp only
                    split
                    · rename_i h; simp only [hisolate, reduceCtorEq] at h
                    · rename_i h; rw [hisolate] at h; cases h
                      split
                      · rename_i h'; simp only [hrefine, reduceCtorEq] at h'
                      · rename_i h'; rw [hrefine] at h'; cases h'
                        simp only [hm]⟩
      else pure ⟨none, by
        subst hp
        rw [withEliminant?, dite_eq_left hprim, dite_eq_left hpos, dite_eq_right hdegree]⟩
    else pure ⟨none, by subst hp; rw [withEliminant?, dite_eq_left hprim, dite_eq_right hpos]⟩
  else pure ⟨none, by subst hp; rw [withEliminant?, dite_eq_right hprim]⟩

/-- `ofEliminant?` through `withEliminantM?`. -/
@[expose] def ofEliminantM? (tick : m Unit) (raw : ZPoly)
    {ballAt : Int → Option DyadicComplexBall}
    (ballAtM : (prec : Int) → m {b : Option DyadicComplexBall // b = ballAt prec}) :
    m {r : Option AlgebraicRoot // r = ofEliminant? raw ballAt} := do
  let r ← withEliminantM? tick raw ballAtM (finish := fun a _ _ _ _ => some a)
    (fun a _ _ _ _ => pure ⟨some a, rfl⟩) (localFinish := some) (fun a => pure ⟨some a, rfl⟩)
  pure ⟨r.1, by rw [ofEliminant?, r.2]⟩

/-- `exactEliminant?` through `withEliminantM?`, `exactInM?` and `exactM?`. -/
@[expose] def exactEliminantM? (tick : m Unit) (raw : ZPoly)
    {ballAt : Int → Option DyadicComplexBall}
    (ballAtM : (prec : Int) → m {b : Option DyadicComplexBall // b = ballAt prec}) :
    m {r : Option AlgebraicNumber // r = exactEliminant? raw ballAt} := do
  let r ← withEliminantM? tick raw ballAtM
    (finish := fun a isolations refined hisolate hrefine =>
      a.exactIn? isolations refined hisolate hrefine)
    (fun a isolations refined hisolate hrefine =>
      a.exactInM? tick isolations refined hisolate hrefine)
    (localFinish := AlgebraicRoot.exact?) (fun a => a.exactM? tick)
  pure ⟨r.1, by rw [exactEliminant?, r.2]⟩

/-- `exactEliminant` through `withEliminantM?`, `exactInM?` and `exactM`; the fallback root is
exactified through `exactM`. -/
@[expose] def exactEliminantM (tick : m Unit) (raw : ZPoly)
    {ballAt : Int → Option DyadicComplexBall}
    (ballAtM : (prec : Int) → m {b : Option DyadicComplexBall // b = ballAt prec})
    (fallback : Unit → AlgebraicRoot) :
    m {r : AlgebraicNumber // r = exactEliminant raw ballAt fallback} := do
  let r ← withEliminantM? tick raw ballAtM
    (finish := fun a isolations refined hisolate hrefine =>
      some ((a.exactIn? isolations refined hisolate hrefine).getD
        (Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")))
    (fun a isolations refined hisolate hrefine => do
      let x ← a.exactInM? tick isolations refined hisolate hrefine
      pure ⟨some (x.1.getD (Hex.panicWith 0 "AlgebraicRoot.exact: certification failed")), by
        rw [x.2]⟩)
    (localFinish := fun a => some a.exact)
    (fun a => do
      let x ← a.exactM tick
      pure ⟨some x.1, by rw [x.2]⟩)
  match h : r.1 with
  | some result => pure ⟨result, by rw [exactEliminant, ← r.2, h]⟩
  | none => do
    let x ← (fallback ()).exactM tick
    pure ⟨x.1, by rw [exactEliminant, ← r.2, h]; exact x.2⟩

/-- `addBall?` through `RefinedIsolation.refineToM?` for both operands. -/
@[expose] def addBallM? (tick : m Unit) (a b : AlgebraicRoot) (prec : Int) :
    m {r : Option DyadicComplexBall // r = addBall? a b prec} := do
  let target := prec + 4
  let ar ← a.rep.refineToM? tick target
  match ha : ar.1 with
  | none => pure ⟨none, by simp only [addBall?, target, ← ar.2, ha, Option.bind_eq_bind,
      Option.bind_none]⟩
  | some ar' =>
    let br ← b.rep.refineToM? tick target
    match hb : br.1 with
    | none => pure ⟨none, by simp only [addBall?, target, ← ar.2, ha, ← br.2, hb,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none]⟩
    | some br' => pure ⟨some (ar'.1.1.square.toBall.add br'.1.1.square.toBall), by
        simp only [addBall?, target, ← ar.2, ha, ← br.2, hb, Option.bind_eq_bind,
          Option.bind_some]⟩

/-- `mulBall?` through `RefinedIsolation.refineToM?` for both operands. -/
@[expose] def mulBallM? (tick : m Unit) (a b : AlgebraicRoot) (prec : Int) :
    m {r : Option DyadicComplexBall // r = mulBall? a b prec} := do
  let target := prec + (mulGuardBits a b : Int)
  let ar ← a.rep.refineToM? tick target
  match ha : ar.1 with
  | none => pure ⟨none, by simp only [mulBall?, target, ← ar.2, ha, Option.bind_eq_bind,
      Option.bind_none]⟩
  | some ar' =>
    let br ← b.rep.refineToM? tick target
    match hb : br.1 with
    | none => pure ⟨none, by simp only [mulBall?, target, ← ar.2, ha, ← br.2, hb,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none]⟩
    | some br' => pure ⟨some (ar'.1.1.square.toBall.mul br'.1.1.square.toBall), by
        simp only [mulBall?, target, ← ar.2, ha, ← br.2, hb, Option.bind_eq_bind,
          Option.bind_some]⟩

end AlgebraicRoot

namespace AlgebraicNumber

variable {m : Type → Type} [Monad m]

/-- `add` through `ZPoly.addEliminantM`, `AlgebraicRoot.addBallM?` and
`AlgebraicRoot.exactEliminantM`. -/
@[expose] def addM (tick : m Unit) (a b : AlgebraicNumber) : m AlgebraicNumber := do
  let raw ← ZPoly.addEliminantM tick a.p b.p
  let r ← AlgebraicRoot.exactEliminantM tick raw (AlgebraicRoot.addBallM? tick a.toRoot b.toRoot)
    (fun _ => Hex.panicWith AlgebraicNumber.zero.toRoot "AlgebraicRoot.add: certification failed")
  pure r.1

theorem addM_id (a b : AlgebraicNumber) : Id.run (addM (pure ()) a b) = add a b := by
  have h := ZPoly.addEliminantM_id a.p b.p
  simp only [addM, add, Id.run, bind, pure] at h ⊢
  rw [← h]
  exact (AlgebraicRoot.exactEliminantM (m := Id) (pure ()) _ _ _).2

/-- `mul` through `ZPoly.mulEliminantM`, `AlgebraicRoot.mulBallM?` and
`AlgebraicRoot.exactEliminantM`, removing all powers of `X` from the eliminant whole after a
tick; the zero case exactifies through `AlgebraicRoot.exactM`. -/
@[expose] def mulM (tick : m Unit) (a b : AlgebraicNumber) : m AlgebraicNumber :=
  if a.toRoot.isZero || b.toRoot.isZero then do
    let r ← AlgebraicNumber.zero.toRoot.exactM tick
    pure r.1
  else do
    let raw ← ZPoly.mulEliminantM tick a.p b.p
    tick
    let r ← AlgebraicRoot.exactEliminantM tick raw.removeX
      (AlgebraicRoot.mulBallM? tick a.toRoot b.toRoot)
      (fun _ => Hex.panicWith AlgebraicNumber.zero.toRoot "AlgebraicRoot.mul: certification failed")
    pure r.1

theorem mulM_id (a b : AlgebraicNumber) : Id.run (mulM (pure ()) a b) = mul a b := by
  unfold mulM mul
  split
  · exact (AlgebraicRoot.exactM (m := Id) (pure ()) _).2
  · have h := ZPoly.mulEliminantM_id a.p b.p
    simp only [Id.run, bind, pure] at h ⊢
    rw [← h]
    exact (AlgebraicRoot.exactEliminantM (m := Id) (pure ()) _ _ _).2

end AlgebraicNumber

end Hex
