/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRoots.IsolateAll
public import HexRoots.TickedBase

public section

/-!
Ticked twins of the complex root isolation driver. Each twin runs a caller-supplied `tick`
between the steps of its pure counterpart and returns that counterpart's value together with
the equation identifying them, so a caller in any monad keeps the facts stated about the pure
result. The steps are the components of a certification round, the children of a subdivision,
the rounds of the refinement loops, the rows of a Taylor shift's synthetic-division passes and
the terms of the witness checks' sums. `HexRoots/SPEC/hex-roots.md` lists what runs without a
tick inside.
-/

namespace Hex


open Ticked

variable {m : Type → Type} [Monad m]

/-- `graeffe` with `tick` before each output coefficient's convolution. -/
@[expose] def graeffeM (tick : m Unit) (bits : Nat) (cs : Array CoeffBall) :
    m {r : Array CoeffBall // r = graeffe bits cs} := do
  let r ← Ticked.arrayMap tick (fun k =>
    if k = 0 then graeffeEven bits cs 0
    else CoeffBall.sub bits (graeffeEven bits cs k) (graeffeOdd bits cs (k - 1)))
    (Array.range cs.size)
  pure ⟨r.1, by rw [r.2, graeffe]⟩

/-- `coarseGraeffeLoop` with `tick` before each Graeffe level and through `graeffeM`. -/
@[expose] def coarseGraeffeLoopM (tick : m Unit) (bits : Nat) :
    (rounds : Nat) → (cs : Array CoeffBall) → (rlo rhi : Dyadic) →
      m {b : Bool // b = coarseGraeffeLoop bits rounds cs rlo rhi}
  | 0, cs, rlo, rhi => pure ⟨softPelletAt cs 0 rlo rhi, rfl⟩
  | rounds + 1, cs, rlo, rhi =>
    if h : softPelletAt cs 0 rlo rhi = true then pure ⟨true, by simp [coarseGraeffeLoop, h]⟩
    else if hc : softPositiveCount cs rlo rhi = true then
      pure ⟨false, by simp [coarseGraeffeLoop, h, hc]⟩
    else do
      tick
      let g ← graeffeM tick bits cs
      let r ← coarseGraeffeLoopM tick bits rounds g.1 (rlo * rlo) (rhi * rhi)
      pure ⟨r.1, by simp [coarseGraeffeLoop, h, hc, r.2, g.2]⟩

/-- `coarseRootFree` on the Taylor shift `cs` of `p` to the centre of `s`. -/
@[expose] def coarseRootFreeAtM (tick : m Unit) (p : ZPoly) (s : DyadicSquare)
    (cs : Array GaussDyadic) :
    m {b : Bool // b = (pelletAt cs 0 s.radiusLo s.radiusHi ||
      coarseGraeffeLoop 64 (graeffeRounds p.natDegree) (seededTaylorBalls cs s 64)
        softSqrt2Lo softSqrt2Hi)} := do
  tick
  if h : pelletAt cs 0 s.radiusLo s.radiusHi = true then pure ⟨true, by simp [h]⟩
  else do
    let balls := seededTaylorBalls cs s 64
    tick
    let r ← coarseGraeffeLoopM tick 64 (graeffeRounds p.natDegree) balls softSqrt2Lo softSqrt2Hi
    pure ⟨r.1, by simp [h, r.2, balls]⟩


/-- Rows of a synthetic-division pass between two ticks of `Taylor.intPassM`. -/
@[expose] def Taylor.passRows : Nat := 8

/-- `Taylor.intPass`, with `tick` before the first row and after every `Taylor.passRows`
rows. -/
@[expose] def Taylor.intPassM (tick : m Unit) (n : Nat) (z : Int × Int)
    (a : Array (Int × Int)) (k : Nat) : m {r : Array (Int × Int) // r = Taylor.intPass n z a k} := do
  let r ← Ticked.listFoldlEvery tick Taylor.passRows (fun a jr =>
      let j := n - 2 - jr
      let x := a.getD j (0, 0)
      let y := a.getD (j + 1) (0, 0)
      a.setIfInBounds j (x.1 + (z.1 * y.1 - z.2 * y.2), x.2 + (z.1 * y.2 + z.2 * y.1)))
    (List.range ((n - 1) - k)) a 0
  pure ⟨r.1, by rw [Taylor.intPass]; exact r.2⟩

/-- `taylor`, as its compiled implementation `taylorInt`, with each synthetic-division
pass through `Taylor.intPassM`. -/
@[expose] def taylorM (tick : m Unit) (p : ZPoly) (z : GaussDyadic) :
    m {r : Array GaussDyadic // r = taylor p z} := do
  let e := Nat.max (Taylor.dyadicExp z.1) (Taylor.dyadicExp z.2)
  let r ← Ticked.listFoldlTwin
    (f := Taylor.intPass p.size (Taylor.scaleInt z.1 e, Taylor.scaleInt z.2 e))
    (Taylor.intPassM tick p.size (Taylor.scaleInt z.1 e, Taylor.scaleInt z.2 e))
    (List.range p.size) (Taylor.intInit p e)
  tick
  pure ⟨Taylor.unscaleAll p.size e r.1, by rw [← taylorInt_eq, taylorInt, r.2]⟩

/-- `TaylorShift.compute` through `taylorM`. -/
@[expose] def TaylorShift.computeM (tick : m Unit) (p : ZPoly) (center : GaussDyadic) :
    m {s : TaylorShift p center // s = TaylorShift.compute p center} := do
  let r ← taylorM tick p center
  pure ⟨⟨r.1, r.2⟩, Subsingleton.elim _ _⟩

/-- `coarseRootFree` through `taylorM`, with a tick before each Graeffe level. -/
@[expose] def coarseRootFreeM (tick : m Unit) (p : ZPoly) (s : DyadicSquare) :
    m {b : Bool // b = coarseRootFree p s} := do
  let ⟨cs, hcs⟩ ← taylorM tick p s.center
  tick
  let r ← coarseRootFreeAtM tick p s cs
  pure ⟨r.1, by subst hcs; rw [coarseRootFree]; exact r.2⟩

/-- `rootFree`, with the coarse discard through `coarseRootFreeM`. The soft and exact tests
of deep squares run between two ticks. -/
@[expose] def rootFreeM (tick : m Unit) (p : ZPoly) (s : DyadicSquare) :
    m {b : Bool // b = rootFree p s} :=
  if h : s.prec < 32 then
    if hc : coarseSoftSize ≤ p.size then do
      let r ← coarseRootFreeM tick p s
      pure ⟨r.1, by rw [rootFree, ite_eq_left h, ite_eq_left hc]; exact r.2⟩
    else pure ⟨rootFree p s, rfl⟩
  else pure ⟨rootFree p s, rfl⟩

/-- `softPelletAt` with `tick` before each coefficient's term of the comparison sum. -/
@[expose] def softPelletAtM (tick : m Unit) (cs : Array CoeffBall) (k : Nat) (rlo rhi : Dyadic) :
    m {b : Bool // b = softPelletAt cs k rlo rhi} :=
  if hk : k < cs.size then do
    let rhs ← Ticked.listFoldl tick
      (fun (acc : Dyadic × Dyadic) i =>
        ((if i = k then acc.1 else acc.1 + (cs.getD i CoeffBall.zero).hi * acc.2), acc.2 * rhi))
      (List.range cs.size) ((0 : Dyadic), (1 : Dyadic))
    tick
    pure ⟨decide (rhs.1.1 < (cs.getD k CoeffBall.zero).lo * rlo ^ k), by
      rw [softPelletAt, ite_eq_left hk, rhs.2]⟩
  else pure ⟨false, by rw [softPelletAt, ite_eq_right hk]⟩

/-- `softPelletThree` through `softPelletAtM`. -/
@[expose] def softPelletThreeM (tick : m Unit) (cs : Array CoeffBall) (k : Nat) (rs : SoftRadii) :
    m {b : Bool // b = softPelletThree cs k rs} := do
  let a ← softPelletAtM tick cs k rs.baseLo rs.baseHi
  if ha : a.1 = true then do
    let b ← softPelletAtM tick cs k rs.twoLo rs.twoHi
    if hb : b.1 = true then do
      let c ← softPelletAtM tick cs k rs.fourLo rs.fourHi
      pure ⟨c.1, by rw [a.2] at ha; rw [b.2] at hb; simp [softPelletThree, ha, hb, c.2]⟩
    else pure ⟨false, by rw [a.2] at ha; rw [b.2] at hb; simp [softPelletThree, ha, hb]⟩
  else pure ⟨false, by rw [a.2] at ha; simp [softPelletThree, ha]⟩

/-- `pelletAt` with `tick` before each coefficient's term of the comparison sum. -/
@[expose] def pelletAtM (tick : m Unit) (cs : Array GaussDyadic) (k : Nat) (rlo rhi : Dyadic) :
    m {b : Bool // b = pelletAt cs k rlo rhi} :=
  if hk : k < cs.size then do
    let rhs ← Ticked.listFoldl tick
      (fun (acc : Dyadic × Dyadic) i =>
        ((if i = k then acc.1 else acc.1 + GaussDyadic.hi (cs.getD i (0, 0)) * acc.2),
          acc.2 * rhi))
      (List.range cs.size) ((0 : Dyadic), (1 : Dyadic))
    tick
    pure ⟨decide (rhs.1.1 < GaussDyadic.lo (cs.getD k (0, 0)) * rlo ^ k), by
      rw [pelletAt, ite_eq_left hk, rhs.2]⟩
  else pure ⟨false, by rw [pelletAt, ite_eq_right hk]⟩

/-- The exact three-radius `TaylorShift.witnessCheck` through `pelletAtM`. -/
@[expose] def TaylorShift.witnessCheckM {p : ZPoly} (tick : m Unit) (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k : Nat) :
    m {b : Bool // b = TaylorShift.witnessCheck s shift k} := do
  let a ← pelletAtM tick shift.coeffs k s.radiusLo s.radiusHi
  if ha : a.1 = true then do
    let b ← pelletAtM tick shift.coeffs k (s.radiusLo <<< (1 : Int)) (s.radiusHi <<< (1 : Int))
    if hb : b.1 = true then do
      let c ← pelletAtM tick shift.coeffs k (s.radiusLo <<< (2 : Int)) (s.radiusHi <<< (2 : Int))
      pure ⟨c.1, by
        rw [a.2] at ha; rw [b.2] at hb; simp [TaylorShift.witnessCheck, ha, hb, c.2]⟩
    else pure ⟨false, by
      rw [a.2] at ha; rw [b.2] at hb; simp [TaylorShift.witnessCheck, ha, hb]⟩
  else pure ⟨false, by rw [a.2] at ha; simp [TaylorShift.witnessCheck, ha]⟩

/-- `softGraeffeLoop` with `tick` before each Graeffe level and through `graeffeM`. -/
@[expose] def softGraeffeLoopM (tick : m Unit) (bits k : Nat) :
    (rounds : Nat) → (cs : Array CoeffBall) → (rs : SoftRadii) →
      m {b : Bool // b = softGraeffeLoop bits k rounds cs rs}
  | 0, cs, rs => do
    let r ← softPelletThreeM tick cs k rs
    pure ⟨r.1, by rw [r.2, softGraeffeLoop]⟩
  | rounds + 1, cs, rs => do
    let t ← softPelletThreeM tick cs k rs
    if h : t.1 = true then pure ⟨true, by rw [t.2] at h; simp [softGraeffeLoop, h]⟩
    else do
      tick
      let g ← graeffeM tick bits cs
      let r ← softGraeffeLoopM tick bits k rounds g.1 rs.square
      pure ⟨r.1, by rw [t.2] at h; simp [softGraeffeLoop, h, r.2, g.2]⟩

/-- `taylorBalls` with `tick` before each coefficient. -/
@[expose] def taylorBallsM (tick : m Unit) (p : ZPoly) (s : DyadicSquare) (bits : Nat) :
    m {r : Array CoeffBall // r = taylorBalls p s bits} := do
  let r ← Ticked.arrayMap tick
    (fun k => softTaylorCoeff p s.center (.ofIntWithPrec 1 s.prec) bits k) (Array.range p.size)
  pure ⟨r.1, by rw [r.2, taylorBalls]⟩

/-- `softWitnessAt` through `taylorBallsM` and `softGraeffeLoopM`. -/
@[expose] def softWitnessAtM (tick : m Unit) (p : ZPoly) (s : DyadicSquare) (k bits : Nat) :
    m {b : Bool // b = softWitnessAt p s k bits} := do
  let cs ← taylorBallsM tick p s bits
  let r ← softGraeffeLoopM tick bits k (graeffeRounds p.natDegree) cs.1 SoftRadii.initial
  pure ⟨r.1, by rw [softWitnessAt, r.2, cs.2]⟩

/-- `TaylorShift.softSeededWitness` through `softGraeffeLoopM`. -/
@[expose] def TaylorShift.softSeededWitnessM {p : ZPoly} (tick : m Unit) (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k bits : Nat) :
    m {b : Bool // b = shift.softSeededWitness s k bits} := do
  tick
  let r ← softGraeffeLoopM tick bits k (graeffeRounds p.natDegree)
    (seededTaylorBalls shift.coeffs s bits) SoftRadii.initial
  pure ⟨r.1, r.2⟩

/-- `TaylorShift.softWitnessCheck` through `softWitnessAtM` and `softSeededWitnessM`. -/
@[expose] def TaylorShift.softWitnessCheckM {p : ZPoly} (tick : m Unit) (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k : Nat) :
    m {b : Bool // b = shift.softWitnessCheck s k} :=
  if hp : s.prec < 32 then do
    let a ← shift.softSeededWitnessM tick s k 64
    if ha : a.1 = true then
      pure ⟨true, by rw [a.2] at ha; simp [TaylorShift.softWitnessCheck, hp, ha]⟩
    else do
      let b ← Ticked.listAny (fun bits => softWitnessAtM tick p s k bits) softPrecisions
      pure ⟨b.1, by rw [a.2] at ha; simp [TaylorShift.softWitnessCheck, hp, ha, b.2]⟩
  else do
    let b ← Ticked.listAny (fun bits => softWitnessAtM tick p s k bits) softPrecisions
    if hb : b.1 = true then
      pure ⟨true, by rw [b.2] at hb; simp [TaylorShift.softWitnessCheck, hp, hb]⟩
    else do
      let a ← shift.softSeededWitnessM tick s k 64
      pure ⟨a.1, by rw [b.2] at hb; simp [TaylorShift.softWitnessCheck, hp, hb, a.2]⟩

/-- `TaylorShift.combinedWitnessCheck` with `tick` between its soft and exact tests. -/
@[expose] def TaylorShift.combinedWitnessCheckM {p : ZPoly} (tick : m Unit) (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k : Nat) :
    m {b : Bool // b = shift.combinedWitnessCheck s k} :=
  if h : s.prec < 32 then do
    let e ← TaylorShift.witnessCheckM tick s shift k
    if hw : e.1 = true then
      pure ⟨true, by rw [e.2] at hw; simp [TaylorShift.combinedWitnessCheck, h, hw]⟩
    else do
      tick
      let r ← shift.softWitnessCheckM tick s k
      pure ⟨r.1, by rw [e.2] at hw; simp [TaylorShift.combinedWitnessCheck, h, hw, r.2]⟩
  else do
    let sw ← shift.softWitnessCheckM tick s k
    if hw : sw.1 = true then
      pure ⟨true, by rw [sw.2] at hw; simp [TaylorShift.combinedWitnessCheck, h, hw]⟩
    else do
      tick
      let e ← TaylorShift.witnessCheckM tick s shift k
      pure ⟨e.1, by rw [sw.2] at hw; simp [TaylorShift.combinedWitnessCheck, h, hw, e.2]⟩

/-- Coefficient indices of the Lipschitz sum between two ticks of
`TaylorShift.nkWitnessCheckM`. -/
@[expose] def TaylorShift.nkTerms : Nat := 8

/-- `TaylorShift.nkWitnessCheck`, with `tick` at coefficient indices `0, nkTerms, 2·nkTerms, …`
of the fold for the Lipschitz sum (whose terms start at index `2`). -/
@[expose] def TaylorShift.nkWitnessCheckM (tick : m Unit) {p : ZPoly} (s : DyadicSquare)
    (shift : TaylorShift p s.center) : m {b : Bool // b = shift.nkWitnessCheck s} := do
  let cs := shift.coeffs
  if h : 2 ≤ cs.size then
    let c₁ := cs.getD 1 (0, 0)
    let nsq := GaussDyadic.normSq c₁
    let q := 8 + max 0 (Hex.Dyadic.ceilLog2 nsq)
    let u := Hex.Dyadic.invFloor nsq q
    let w : GaussDyadic := (c₁.1 * u, -(c₁.2) * u)
    let ρ := s.radiusHi
    let ⟨acc, hacc⟩ ← Ticked.listFoldlEvery tick TaylorShift.nkTerms (fun acc i =>
        if 2 ≤ i then
          let di := GaussDyadic.mul w (cs.getD i (0, 0))
          (acc.1 + Dyadic.ofInt i * GaussDyadic.hi di * acc.2, acc.2 * ρ)
        else acc)
      (List.range cs.size) ((0 : Dyadic), (1 : Dyadic)) 0
    let d0 := GaussDyadic.mul w (cs.getD 0 (0, 0))
    let d1 := GaussDyadic.mul w (cs.getD 1 (0, 0))
    let y := GaussDyadic.lo d0
    let z₁ := Hex.Dyadic.abs (1 - d1.1) + Hex.Dyadic.abs d1.2
    let z₂ := (2 : Dyadic) * acc.1
    let r := Dyadic.ofIntWithPrec 1 s.prec
    let halfRSq := Dyadic.ofIntWithPrec 1 (2 * s.prec + 1)
    pure ⟨decide (0 < nsq) && decide (y + z₁ * r + z₂ * halfRSq < r) && decide (z₁ + z₂ * r < 1),
      by subst hacc; simp only [cs] at h; simp only [TaylorShift.nkWitnessCheck, h, ↓reduceIte]; rfl⟩
  else
    pure ⟨false, by simp only [cs] at h; simp only [TaylorShift.nkWitnessCheck, h, ↓reduceIte]⟩

/-- `certifyAtom?` through `TaylorShift.computeM`, with a tick before each witness test. -/
@[expose] def certifyAtomM? (tick : m Unit) (p : ZPoly) (s : DyadicSquare) :
    m {r : Option (DyadicRootIsolation p) // r = certifyAtom? p s} := do
  let sh ← TaylorShift.computeM tick p s.center
  tick
  let nb ← TaylorShift.nkWitnessCheckM tick s sh.1
  if hnb : nb.1 = true then
    have hnk : sh.1.nkWitnessCheck s = true := by rw [← nb.2]; exact hnb
    pure ⟨some ⟨s, .nk (by simpa only [nkWitness, TaylorShift.nkWitnessCheck_eq] using hnk)⟩, by
      have h := hnk; rw [sh.2] at h
      unfold certifyAtom?; simp only [h, dite_true]⟩
  else do
    have hnk : ¬ sh.1.nkWitnessCheck s = true := by rw [← nb.2]; exact hnb
    tick
    let c ← TaylorShift.combinedWitnessCheckM tick s sh.1 1
    if hp : c.1 = true then
      pure ⟨some ⟨s, .pellet (by
        have h := hp; rw [c.2] at h
        simpa only [witness, TaylorShift.combinedWitnessCheck_eq] using h)⟩, by
        have h := hnk; rw [sh.2] at h
        have h' := hp; rw [c.2, sh.2] at h'
        unfold certifyAtom?; simp only [h, h', dite_true, dite_false, Bool.false_eq_true]⟩
    else
      pure ⟨none, by
        have h := hnk; rw [sh.2] at h
        have h' := hp; rw [c.2, sh.2] at h'
        unfold certifyAtom?; simp only [h, h', dite_false, Bool.false_eq_true]⟩

/-- `certifyPelletAtom?` through `TaylorShift.computeM`, with a tick before the witness test. -/
@[expose] def certifyPelletAtomM? (tick : m Unit) (p : ZPoly) (s : DyadicSquare) :
    m {r : Option (DyadicRootIsolation p) // r = certifyPelletAtom? p s} := do
  let sh ← TaylorShift.computeM tick p s.center
  tick
  let c ← TaylorShift.combinedWitnessCheckM tick s sh.1 1
  if hp : c.1 = true then
    pure ⟨some ⟨s, .pellet (by
      have h := hp; rw [c.2] at h
      simpa only [witness, TaylorShift.combinedWitnessCheck_eq] using h)⟩, by
      have h' := hp; rw [c.2, sh.2] at h'
      unfold certifyPelletAtom?; simp only [h', dite_true]⟩
  else
    pure ⟨none, by
      have h' := hp; rw [c.2, sh.2] at h'
      unfold certifyPelletAtom?; simp only [h', dite_false, Bool.false_eq_true]⟩

/-- `firstSoftCandidate?` through `softPelletThreeM`. -/
@[expose] def firstSoftCandidateM? (tick : m Unit) (cs : Array CoeffBall) (rs : SoftRadii) :
    (ks : List Nat) → m {r : Option Nat // r = firstSoftCandidate? cs rs ks}
  | [] => pure ⟨none, rfl⟩
  | k :: ks =>
    if hk : 0 < k then do
      let t ← softPelletThreeM tick cs k rs
      if ht : t.1 = true then
        pure ⟨some k, by rw [t.2] at ht; simp [firstSoftCandidate?, hk, ht]⟩
      else do
        let r ← firstSoftCandidateM? tick cs rs ks
        pure ⟨r.1, by rw [t.2] at ht; simp [firstSoftCandidate?, hk, ht, r.2]⟩
    else do
      let r ← firstSoftCandidateM? tick cs rs ks
      pure ⟨r.1, by simp [firstSoftCandidate?, hk, r.2]⟩

/-- `softCandidateLoop` with `tick` before each Graeffe level and through `graeffeM`. -/
@[expose] def softCandidateLoopM (tick : m Unit) (bits : Nat) (ks : List Nat) :
    (rounds : Nat) → (cs : Array CoeffBall) → (rs : SoftRadii) →
      m {r : Option Nat // r = softCandidateLoop bits ks rounds cs rs}
  | 0, cs, rs => do
    let r ← firstSoftCandidateM? tick cs rs ks
    pure ⟨r.1, by rw [r.2, softCandidateLoop]⟩
  | rounds + 1, cs, rs => do
    let f ← firstSoftCandidateM? tick cs rs ks
    match hf : f.1 with
    | some k => pure ⟨some k, by rw [softCandidateLoop, ← f.2, hf]⟩
    | none => do
      tick
      let g ← graeffeM tick bits cs
      let r ← softCandidateLoopM tick bits ks rounds g.1 rs.square
      pure ⟨r.1, by rw [softCandidateLoop, ← f.2, hf, r.2, g.2]⟩

/-- `softCandidateAdaptive?` through `taylorBallsM` and `softCandidateLoopM`. -/
@[expose] def softCandidateAdaptiveM? (tick : m Unit) (p : ZPoly) (s : DyadicSquare)
    (ks : List Nat) : (bitss : List Nat) → m {r : Option Nat // r = softCandidateAdaptive? p s ks bitss}
  | [] => pure ⟨none, rfl⟩
  | bits :: rest => do
    let cs ← taylorBallsM tick p s bits
    let a ← softCandidateLoopM tick bits ks (graeffeRounds p.natDegree) cs.1 SoftRadii.initial
    match ha : a.1 with
    | some k => pure ⟨some k, by
        rw [softCandidateAdaptive?, softCandidateAt?, ← cs.2, ← a.2, ha]; rfl⟩
    | none => do
      let r ← softCandidateAdaptiveM? tick p s ks rest
      pure ⟨r.1, by rw [softCandidateAdaptive?, softCandidateAt?, ← cs.2, ← a.2, ha, r.2]; rfl⟩

/-- `TaylorShift.softRefinementCandidate?` through the ticked candidate searches. -/
@[expose] def TaylorShift.softRefinementCandidateM? {p : ZPoly} (tick : m Unit)
    (s : DyadicSquare) (shift : TaylorShift p s.center) (ks : List Nat) :
    m {r : Option Nat // r = shift.softRefinementCandidate? s ks} :=
  if hp : s.prec < 32 then do
    tick
    let r ← softCandidateLoopM tick 64 ks (graeffeRounds p.natDegree)
      (seededTaylorBalls shift.coeffs s 64) SoftRadii.initial
    pure ⟨r.1, by rw [TaylorShift.softRefinementCandidate?, ite_eq_left hp, r.2]; rfl⟩
  else do
    let r ← softCandidateAdaptiveM? tick p s ks softPrecisions
    pure ⟨r.1, by rw [TaylorShift.softRefinementCandidate?, ite_eq_right hp, r.2]; rfl⟩

namespace Component

/-- `certifyPelletAtShift?` through `combinedWitnessCheckM` and `computeM`. -/
@[expose] def certifyPelletAtShiftM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) (k : Nat) :
    m {r : Option (Certified p) // r = certifyPelletAtShift? p c shift k} :=
  if hk : 0 < k then do
    let w ← shift.combinedWitnessCheckM tick (encSquare c.squares) k
    if hw : w.1 = true then
      have hw₀ : witnessCheck p (encSquare c.squares) k = true := by
        rw [w.2] at hw; simpa using hw
      let cluster : DyadicRootCluster p := ⟨c.squares, k, hk, hw₀⟩
      let base : Certified p :=
        if hk1 : k = 1 then .atom (cluster.atomize hk1) else .cluster cluster
      let s' := TaylorShift.newtonSquare (encSquare c.squares) shift k
      if hins : (encSquare #[s']).discInside (encSquare c.squares) = true then do
        let sh' ← TaylorShift.computeM tick p (encSquare #[s']).center
        tick
        let w' ← sh'.1.combinedWitnessCheckM tick (encSquare #[s']) k
        if hw' : w'.1 = true then
          have hw₀' : witnessCheck p (encSquare #[s']) k = true := by
            rw [w'.2, sh'.2] at hw'; simpa using hw'
          let cluster' : DyadicRootCluster p := ⟨#[s'], k, hk, hw₀'⟩
          pure ⟨if hk1 : k = 1 then some (.atom (cluster'.atomize hk1))
            else some (.cluster cluster'), by
            have h1 := hw; rw [w.2] at h1
            have h2 := hw'; rw [w'.2, sh'.2] at h2
            simp only [s'] at hins h2
            simp only [certifyPelletAtShift?, hk, h1, h2, hins, dite_true] <;> rfl⟩
        else
          pure ⟨some base, by
            have h1 := hw; rw [w.2] at h1
            have h2 := hw'; rw [w'.2, sh'.2] at h2
            simp only [s'] at hins h2
            simp only [certifyPelletAtShift?, hk, h1, h2, hins, dite_true, dite_false,
              Bool.false_eq_true, base, cluster] <;> rfl⟩
      else
        pure ⟨some base, by
          have h1 := hw; rw [w.2] at h1
          simp only [s'] at hins
          simp only [certifyPelletAtShift?, hk, h1, hins, dite_true, dite_false,
            Bool.false_eq_true, base, cluster] <;> rfl⟩
    else pure ⟨none, by
      have h1 := hw; rw [w.2] at h1
      simp only [certifyPelletAtShift?, hk, h1, dite_true, dite_false, Bool.false_eq_true]⟩
  else pure ⟨none, by simp only [certifyPelletAtShift?, hk, dite_false]⟩

/-- `certifyPelletExactAt?` through `TaylorShift.witnessCheckM` and `computeM`. -/
@[expose] def certifyPelletExactAtM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) (k : Nat) :
    m {r : Option (Certified p) // r = certifyPelletExactAt? p c shift k} :=
  if hk : 0 < k then do
    let w ← TaylorShift.witnessCheckM tick (encSquare c.squares) shift k
    if hw : w.1 = true then
      have hw₀ : witnessCheck p (encSquare c.squares) k = true := by
        rw [w.2] at hw; exact TaylorShift.witnessCheck_implies _ shift k hw
      let cluster : DyadicRootCluster p := ⟨c.squares, k, hk, hw₀⟩
      let base : Certified p :=
        if hk1 : k = 1 then .atom (cluster.atomize hk1) else .cluster cluster
      let s' := TaylorShift.newtonSquare (encSquare c.squares) shift k
      if hins : (encSquare #[s']).discInside (encSquare c.squares) = true then do
        let sh' ← TaylorShift.computeM tick p (encSquare #[s']).center
        tick
        let w' ← TaylorShift.witnessCheckM tick (encSquare #[s']) sh'.1 k
        if hw' : w'.1 = true then
          have hw₀' : witnessCheck p (encSquare #[s']) k = true := by
            rw [w'.2] at hw'; exact TaylorShift.witnessCheck_implies _ sh'.1 k hw'
          let cluster' : DyadicRootCluster p := ⟨#[s'], k, hk, hw₀'⟩
          pure ⟨if hk1 : k = 1 then some (.atom (cluster'.atomize hk1))
            else some (.cluster cluster'), by
            have h1 := hw; rw [w.2] at h1
            have h2 := hw'; rw [w'.2, sh'.2] at h2
            simp only [s'] at hins h2
            simp only [certifyPelletExactAt?, hk, h1, h2, hins, dite_true] <;> rfl⟩
        else
          pure ⟨some base, by
            have h1 := hw; rw [w.2] at h1
            have h2 := hw'; rw [w'.2, sh'.2] at h2
            simp only [s'] at hins h2
            simp only [certifyPelletExactAt?, hk, h1, h2, hins, dite_true, dite_false,
              Bool.false_eq_true, base, cluster] <;> rfl⟩
      else
        pure ⟨some base, by
          have h1 := hw; rw [w.2] at h1
          simp only [s'] at hins
          simp only [certifyPelletExactAt?, hk, h1, hins, dite_true, dite_false,
            Bool.false_eq_true, base, cluster] <;> rfl⟩
    else pure ⟨none, by
      have h1 := hw; rw [w.2] at h1
      simp only [certifyPelletExactAt?, hk, h1, dite_true, dite_false, Bool.false_eq_true]⟩
  else pure ⟨none, by simp only [certifyPelletExactAt?, hk, dite_false]⟩

/-- `certifyPelletExactList?` with `tick` before each count. -/
@[expose] def certifyPelletExactListM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) :
    (ks : List Nat) → m {r : Option (Certified p) // r = certifyPelletExactList? p c shift ks}
  | [] => pure ⟨none, rfl⟩
  | k :: ks => do
    tick
    let r ← certifyPelletExactAtM? tick p c shift k
    match h : r.1 with
    | some x => pure ⟨some x, by rw [certifyPelletExactList?, ← r.2, h]; rfl⟩
    | none => do
      let r' ← certifyPelletExactListM? tick p c shift ks
      pure ⟨r'.1, by rw [certifyPelletExactList?, ← r.2, h, r'.2]; rfl⟩

/-- The soft stage of `certifyPelletListShift?`: its selected count, if any. -/
theorem certifyPelletListShift?_soft {p : ZPoly} {c : Component}
    {shift : TaylorShift p (encSquare c.squares).center} {ks : List Nat} {k : Nat}
    (hg : (32 ≤ p.size && 8 ≤ (encSquare c.squares).prec) = true)
    (h : shift.softRefinementCandidate? (encSquare c.squares) ks = some k) :
    certifyPelletListShift? p c shift ks = certifyPelletAtShift? p c shift k := by
  unfold certifyPelletListShift? certifyPelletSoft?
  simp only [hg, ite_true]
  split <;> rename_i heq <;> split at heq <;> (try split at heq) <;> simp_all <;>
    (subst_vars; rfl)

/-- `certifyPelletListShift?` through the ticked soft search and Pellet attempts. -/
@[expose] def certifyPelletListShiftM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) (ks : List Nat) :
    m {r : Option (Certified p) // r = certifyPelletListShift? p c shift ks} :=
  if hg : (32 ≤ p.size && 8 ≤ (encSquare c.squares).prec) = true then do
    let cand ← shift.softRefinementCandidateM? tick (encSquare c.squares) ks
    match hc : cand.1 with
    | some k => do
      tick
      let r ← certifyPelletAtShiftM? tick p c shift k
      pure ⟨r.1, by rw [r.2, certifyPelletListShift?_soft hg (by rw [← cand.2, hc])]⟩
    | none => do
      let r ← certifyPelletExactListM? tick p c shift ks
      pure ⟨r.1, by
        rw [r.2]; unfold certifyPelletListShift? certifyPelletSoft?
        have h := hc; rw [cand.2] at h
        simp only [hg, ite_true]
        split <;> rename_i heq <;> split at heq <;> (try split at heq) <;> simp_all⟩
  else do
    let r ← certifyPelletExactListM? tick p c shift ks
    pure ⟨r.1, by
      rw [r.2]; unfold certifyPelletListShift? certifyPelletSoft?
      simp only [Bool.not_eq_true] at hg; simp [hg]⟩

/-- The Newton--Kantorovich half of `certify?` on a supplied shift. -/
@[expose] def certifyNk? (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) : Option (Certified p) :=
  let base := (encSquare c.squares).doubled
  let baseShift : TaylorShift p base.center := shift.cast (by rfl)
  if h : TaylorShift.nkWitnessCheck base baseShift = true then
    have h₀ : nkWitnessCheck p base = true := by
      rw [TaylorShift.nkWitnessCheck_eq] at h
      exact h
    let cand := (TaylorShift.newtonSquare base baseShift 1).doubled
    if cand.squareInside base = true then
      let shift' := TaylorShift.compute p cand.center
      if h' : TaylorShift.nkWitnessCheck cand shift' = true then
        have h₀' : nkWitnessCheck p cand = true := by
          rw [TaylorShift.nkWitnessCheck_eq] at h'
          exact h'
        some (.atom ⟨cand, .nk h₀'⟩)
      else some (.atom ⟨base, .nk h₀⟩)
    else some (.atom ⟨base, .nk h₀⟩)
  else none

/-- The quadrupled enclosing square on which `certify?` runs Pellet. -/
@[expose] def wideOf (c : Component) : Component :=
  { squares := #[(encSquare c.squares).doubled.doubled], candidateK := c.candidateK }

/-- The Pellet counts `certify?` tries: `candidateK` first, then every other `k ≤ deg p`. -/
@[expose] def wideKs (p : ZPoly) (c : Component) : List Nat :=
  (#[c.candidateK] ++ ((Array.range (p.natDegree + 1)).filter (· != c.candidateK))).toList

/-- The Pellet half of `certify?` on a supplied shift at the component's enclosing centre. -/
@[expose] def certifyWide? (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) : Option (Certified p) :=
  certifyPelletListShift? p (wideOf c)
    (if hcenter : (encSquare c.squares).center = (encSquare (wideOf c).squares).center then
      shift.cast hcenter
    else TaylorShift.compute p (encSquare (wideOf c).squares).center)
    (wideKs p c)

/-- `certify?` as its two halves. -/
theorem certify?_halves (p : ZPoly) (strategy : AtomStrategy) (c : Component) :
    c.certify? p strategy =
      match strategy with
      | .nk => certifyNk? p c (TaylorShift.compute p (encSquare c.squares).center)
      | .pellet => certifyWide? p c (TaylorShift.compute p (encSquare c.squares).center)
      | .nkThenPellet =>
        (certifyNk? p c (TaylorShift.compute p (encSquare c.squares).center)).orElse fun _ =>
          certifyWide? p c (TaylorShift.compute p (encSquare c.squares).center) := by
  cases strategy <;> simp only [Component.certify?, certifyNk?, certifyWide?, wideOf, wideKs] <;>
    (repeat' split) <;> simp_all

/-- `certifyNk?` with the speculative candidate's shift through `computeM`. -/
@[expose] def certifyNkM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) :
    m {r : Option (Certified p) // r = certifyNk? p c shift} := do
  let base := (encSquare c.squares).doubled
  let baseShift : TaylorShift p base.center := shift.cast (by rfl)
  let nb ← TaylorShift.nkWitnessCheckM tick base baseShift
  if hnb : nb.1 = true then
    have h : TaylorShift.nkWitnessCheck base baseShift = true := by rw [← nb.2]; exact hnb
    have h₀ : nkWitnessCheck p base = true := by
      rw [TaylorShift.nkWitnessCheck_eq] at h
      exact h
    let cand := (TaylorShift.newtonSquare base baseShift 1).doubled
    if hc : cand.squareInside base = true then do
      tick
      let sh' ← TaylorShift.computeM tick p cand.center
      tick
      let nb' ← TaylorShift.nkWitnessCheckM tick cand sh'.1
      if hnb' : nb'.1 = true then
        have h' : TaylorShift.nkWitnessCheck cand sh'.1 = true := by rw [← nb'.2]; exact hnb'
        have h₀' : nkWitnessCheck p cand = true := by
          rw [TaylorShift.nkWitnessCheck_eq] at h'
          exact h'
        pure ⟨some (.atom ⟨cand, .nk h₀'⟩), by
          have h2 := h'; rw [sh'.2] at h2
          simp only [cand, base, baseShift] at h hc h2
          simp only [certifyNk?, h, hc, h2, dite_true, ite_true] <;> rfl⟩
      else
        have h' : ¬ TaylorShift.nkWitnessCheck cand sh'.1 = true := by rw [← nb'.2]; exact hnb'
        pure ⟨some (.atom ⟨base, .nk h₀⟩), by
          have h2 := h'; rw [sh'.2] at h2
          simp only [cand, base, baseShift] at h hc h2
          simp only [certifyNk?, h, hc, h2, dite_true, ite_true] <;> rfl⟩
    else pure ⟨some (.atom ⟨base, .nk h₀⟩), by
      simp only [cand, base, baseShift] at h hc
      simp only [certifyNk?, h, hc, dite_true, ite_false, Bool.false_eq_true] <;> rfl⟩
  else
    have h : ¬ TaylorShift.nkWitnessCheck base baseShift = true := by rw [← nb.2]; exact hnb
    pure ⟨none, by
    simp only [base, baseShift] at h
    simp only [certifyNk?, h, dite_false, Bool.false_eq_true]⟩

/-- `certifyWide?` through `computeM` and `certifyPelletListShiftM?`. -/
@[expose] def certifyWideM? (tick : m Unit) (p : ZPoly) (c : Component)
    (shift : TaylorShift p (encSquare c.squares).center) :
    m {r : Option (Certified p) // r = certifyWide? p c shift} := do
  let sh : TaylorShift p (encSquare (wideOf c).squares).center ←
    if hcenter : (encSquare c.squares).center = (encSquare (wideOf c).squares).center then
      pure (shift.cast hcenter)
    else do
      let s ← TaylorShift.computeM tick p (encSquare (wideOf c).squares).center
      pure s.1
  tick
  let r ← certifyPelletListShiftM? tick p (wideOf c) sh (wideKs p c)
  pure ⟨r.1, by rw [r.2, certifyWide?]; congr 1; exact Subsingleton.elim _ _⟩

/-- `certify?` through `computeM`, `certifyNkM?` and `certifyWideM?`. -/
@[expose] def certifyM? (tick : m Unit) (p : ZPoly) :
    (strategy : AtomStrategy) → (c : Component) →
      m {r : Option (Certified p) // r = c.certify? p strategy}
  | .nk, c => do
    let ⟨sh, hs⟩ ← TaylorShift.computeM tick p (encSquare c.squares).center
    tick
    let r ← certifyNkM? tick p c sh
    pure ⟨r.1, by subst hs; rw [certify?_halves, r.2]⟩
  | .pellet, c => do
    let ⟨sh, hs⟩ ← TaylorShift.computeM tick p (encSquare c.squares).center
    tick
    let r ← certifyWideM? tick p c sh
    pure ⟨r.1, by subst hs; rw [certify?_halves, r.2]⟩
  | .nkThenPellet, c => do
    let ⟨sh, hs⟩ ← TaylorShift.computeM tick p (encSquare c.squares).center
    tick
    let a ← certifyNkM? tick p c sh
    match ha : a.1 with
    | some x => pure ⟨some x, by subst hs; rw [certify?_halves, ← a.2, ha]; rfl⟩
    | none => do
      tick
      let r ← certifyWideM? tick p c sh
      pure ⟨r.1, by subst hs; rw [certify?_halves, ← a.2, ha, r.2]; rfl⟩

end Component

namespace Component

/-- The `T₀` filter of the refinement steps, through `rootFreeM`. -/
@[expose] def keepM (tick : m Unit) (p : ZPoly) (s : DyadicSquare) :
    m {b : Bool // b = !rootFree p s} := do
  let r ← rootFreeM tick p s
  pure ⟨!r.1, by rw [r.2]⟩

/-- `refine1` with `tick` before each child's `T₀` test. -/
@[expose] def refine1M (tick : m Unit) (p : ZPoly) (c : Component) :
    m {r : Array Component // r = c.refine1 p} := do
  let survivors ← arrayFilter tick (keepM tick p) (c.squares.flatMap DyadicSquare.subdivide)
  pure ⟨(glueCovered survivors.1).map fun ss => { squares := ss, candidateK := c.candidateK },
    by rw [survivors.2]; rfl⟩

/-- `refineAll` with `tick` before each child's `T₀` test. -/
@[expose] def refineAllM (tick : m Unit) (p : ZPoly) (work : Array Component) :
    m {r : Array Component // r = refineAll p work} := do
  let survivors ← arrayFilter tick (keepM tick p)
    ((work.flatMap (·.squares)).flatMap DyadicSquare.subdivide)
  pure ⟨(glueCovered survivors.1).map fun ss => { squares := ss, candidateK := 1 },
    by rw [survivors.2]; rfl⟩

end Component

namespace IsolationLoop

/-- `attempts` with `tick` before each component's certification. -/
@[expose] def attemptsM (tick : m Unit) (p : ZPoly) (strategy : AtomStrategy)
    (work : Array Component) : m {r // r = attempts p strategy work} := do
  let r ← Ticked.arrayMapTwin (f := fun c => (c, Component.certify? p strategy c))
    (fun c => do
      tick
      let x ← Component.certifyM? tick p strategy c
      pure ⟨(c, x.1), by rw [x.2]⟩) work
  pure ⟨r.1, r.2⟩

/-- `step`, refining through `refine1M`. -/
@[expose] def stepM (tick : m Unit) (p : ZPoly) (target : Int)
    (tried : Array (Component × Option (Certified p))) (i : Nat) :
    m {r : Array Component // r = step p target tried i} :=
  match h : tried.getD i (⟨#[], 0⟩, none) with
  | (c, some res) =>
    if hh : (decide (target ≤ res.square.prec) && !overlaps tried i res) = true then
      pure ⟨#[c], by simp only [step, h]; rw [ite_eq_left hh]⟩
    else if hc : c.prec < res.toComponent.prec then
      pure ⟨#[res.toComponent], by simp only [step, h]; rw [ite_eq_right hh, ite_eq_left hc]⟩
    else do
      let r ← c.refine1M tick p
      pure ⟨r.1, by simp only [step, h]; rw [ite_eq_right hh, ite_eq_right hc, r.2]⟩
  | (c, none) => do
    let r ← c.refine1M tick p
    pure ⟨r.1, by simp only [step, h]; exact r.2⟩

/-- `nextLocal` through `stepM`. -/
@[expose] def nextLocalM (tick : m Unit) (p : ZPoly) (target : Int)
    (tried : Array (Component × Option (Certified p))) :
    m {r : Array Component // r = nextLocal p target tried} := do
  let r ← arrayFlatMap (stepM tick p target tried) (Array.range tried.size)
  pure ⟨r.1, r.2⟩

/-- `next` through `nextLocalM` and `refineAllM`. -/
@[expose] def nextM (tick : m Unit) (p : ZPoly) (target : Int)
    (tried : Array (Component × Option (Certified p))) :
    m {r : Array Component // r = next p target tried} :=
  if h : normalized p target tried = true then do
    let r ← nextLocalM tick p target tried
    pure ⟨r.1, by rw [next, ite_eq_left h, r.2]⟩
  else do
    let r ← Component.refineAllM tick p (tried.map (·.1))
    pure ⟨r.1, by rw [next, ite_eq_right h, r.2]⟩

end IsolationLoop

/-- `refineLoop` with `tick` before each round and through the ticked round steps. -/
@[expose] def refineLoopM (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy) :
    (fuel : Nat) → (work : Array Component) →
      m {r : Option (Array (Certified p)) // r = refineLoop p target strategy fuel work}
  | 0, _ => pure ⟨none, by simp [refineLoop]⟩
  | fuel + 1, work => do
    tick
    if hw : work.isEmpty = true then pure ⟨some #[], by rw [refineLoop, ite_eq_left hw]⟩
    else do
      let tried ← IsolationLoop.attemptsM tick p strategy work
      if hd : (IsolationLoop.allReady target tried.1 && IsolationLoop.disjoint tried.1 &&
          IsolationLoop.allAtoms tried.1 && (IsolationLoop.outputs tried.1).size == 1) = true then
        pure ⟨some (IsolationLoop.outputs tried.1), by
          rw [refineLoop, ite_eq_right hw]; simp only [← tried.2]; rw [ite_eq_left hd]⟩
      else do
        let w ← IsolationLoop.nextM tick p target tried.1
        let r ← refineLoopM tick p target strategy fuel w.1
        pure ⟨r.1, by
          rw [refineLoop, ite_eq_right hw]; simp only [← tried.2]; rw [ite_eq_right hd, r.2, w.2]⟩

/-- `refineAtom?` through `refineLoopM`. -/
@[expose] def refineAtomM? {p : ZPoly} (tick : m Unit) (iso : DyadicRootIsolation p)
    (target : Int) (strategy : AtomStrategy) :
    m {r : Option (DyadicRootIsolation p) // r = refineAtom? iso target strategy} :=
  if h : target ≤ iso.square.prec then pure ⟨some iso, by rw [refineAtom?, ite_eq_left h]⟩
  else do
    let r ← refineLoopM tick p target strategy (fuelFor p target iso.square.prec)
      #[⟨#[iso.square.doubled], 1⟩]
    pure ⟨match r.1 with
      | some rs =>
        if rs.size = 1 then
          match rs[0]? with
          | some (Certified.atom iso') => some iso'
          | _ => none
        else none
      | none => none, by rw [refineAtom?, ite_eq_right h, r.2]; rfl⟩

/-- `refineFastLoop` with `tick` before each round and through the ticked round steps. -/
@[expose] def refineFastLoopM (tick : m Unit) (p : ZPoly) (target : Int)
    (strategy : AtomStrategy) :
    (fuel : Nat) → (work : Array Component) →
      m {r : Option (Array (Certified p)) // r = refineFastLoop p target strategy fuel work}
  | 0, _ => pure ⟨none, by simp [refineFastLoop]⟩
  | fuel + 1, work => do
    tick
    if hw : work.isEmpty = true then pure ⟨some #[], by rw [refineFastLoop, ite_eq_left hw]⟩
    else do
      let tried ← IsolationLoop.attemptsM tick p strategy work
      if hd : (IsolationLoop.allReady target tried.1 && IsolationLoop.disjoint tried.1 &&
          IsolationLoop.allAtoms tried.1 && (IsolationLoop.outputs tried.1).size == 1) = true then
        pure ⟨some (IsolationLoop.outputs tried.1), by
          rw [refineFastLoop, ite_eq_right hw]; simp only [← tried.2]; rw [ite_eq_left hd]⟩
      else do
        let w ← IsolationLoop.nextLocalM tick p target tried.1
        let r ← refineFastLoopM tick p target strategy fuel w.1
        pure ⟨r.1, by
          rw [refineFastLoop, ite_eq_right hw]; simp only [← tried.2]
          rw [ite_eq_right hd, r.2, w.2]⟩

/-- `refineFastAtom?` through `refineFastLoopM`. -/
@[expose] def refineFastAtomM? {p : ZPoly} (tick : m Unit) (iso : DyadicRootIsolation p)
    (target : Int) (strategy : AtomStrategy) :
    m {r : Option (DyadicRootIsolation p) // r = refineFastAtom? iso target strategy} := do
  let r ← refineFastLoopM tick p target strategy fastRefineFuel
    #[⟨#[{ iso.square with prec := fastStart p strategy iso.square.prec target }], 1⟩]
  pure ⟨match r.1 with
    | some rs =>
      if rs.size = 1 then
        match rs[0]? with
        | some (Certified.atom iso') => some iso'
        | _ => none
      else none
    | none => none, by rw [refineFastAtom?, r.2]; rfl⟩

/-- `DyadicRootIsolation.refineTo?`: the lineage-local pass through `refineFastAtomM?`, and on
its failure the full driver through `refineAtomM?`. -/
@[expose] def DyadicRootIsolation.refineToM? {p : ZPoly} (tick : m Unit)
    (iso : DyadicRootIsolation p) (target : Int) (strategy : AtomStrategy := .nkThenPellet) :
    m {r : Option (DyadicRootIsolation p) // r = iso.refineTo? target strategy} :=
  if ht : target ≤ iso.square.prec then
    pure ⟨some iso, by rw [DyadicRootIsolation.refineTo?, ite_eq_left ht]⟩
  else do
    let f ← refineFastAtomM? tick iso target strategy
    match hf : f.1 with
    | some iso' => pure ⟨some iso', by
        rw [DyadicRootIsolation.refineTo?, ite_eq_right ht, ← f.2, hf]⟩
    | none => do
      let r ← refineAtomM? tick iso target strategy
      pure ⟨r.1, by rw [DyadicRootIsolation.refineTo?, ite_eq_right ht, ← f.2, hf, r.2]⟩

/-- `RefinedIsolation.refineTo?` through `DyadicRootIsolation.refineToM?`; the result's
precision check and the `Intersects` re-check run whole after a final tick. -/
@[expose] def RefinedIsolation.refineToM? {p : ZPoly} (tick : m Unit) (r : RefinedIsolation p)
    (target : Int) (strategy : AtomStrategy := .nkThenPellet) :
    m {x : Option {r' : RefinedIsolation p // SimpleRoot.mk r' = SimpleRoot.mk r} //
      x = r.refineTo? target strategy} := do
  let i ← r.1.refineToM? tick (max target (mahlerPrec p : Int)) strategy
  tick
  pure ⟨do
    let iso' ← i.1
    if h : (mahlerPrec p : Int) ≤ iso'.square.prec then
      let r' : RefinedIsolation p := ⟨iso', h⟩
      if hI : Intersects r' r then
        some ⟨r', Quot.sound hI⟩
      else none
    else none, by rw [RefinedIsolation.refineTo?, i.2]⟩

namespace IsolationLoop

/-- `refineAttempt?`, with the lineage-local pass through `refineFastAtomM?` and the full
refinement through `refineAtomM?`. -/
@[expose] def refineAttemptM? {p : ZPoly} (tick : m Unit) (target : Int)
    (strategy : AtomStrategy) (t : Component × Option (Certified p)) :
    m {r : Option (DyadicRootIsolation p) // r = refineAttempt? target strategy t} :=
  match t with
  | (_, some (.atom iso)) =>
    if ht : target ≤ iso.square.prec then pure ⟨some iso, by simp [refineAttempt?, ht]⟩
    else do
      let f ← refineFastAtomM? tick iso target strategy
      match hf : f.1 with
      | some iso' => pure ⟨some iso', by simp [refineAttempt?, ht, ← f.2, hf]⟩
      | none => do
        let r ← refineAtomM? tick iso target strategy
        pure ⟨r.1, by simp [refineAttempt?, ht, ← f.2, hf, r.2]⟩
  | (_, some (.cluster _)) => pure ⟨none, rfl⟩
  | (_, none) => pure ⟨none, rfl⟩

/-- `finishAllAtoms?` through `refineAttemptM?`. -/
@[expose] def finishAllAtomsM? (tick : m Unit) (p : ZPoly) (target : Int)
    (strategy : AtomStrategy) (tried : Array (Component × Option (Certified p))) :
    m {r : Option (Array (Certified p)) // r = finishAllAtoms? p target strategy tried} :=
  if hg : (allAtoms tried && disjoint tried) = true then do
    let r ← arrayMapOpt (refineAttemptM? tick target strategy) tried
    match hr : r.1 with
    | none => pure ⟨none, by rw [finishAllAtoms?, ite_eq_left hg, ← r.2, hr]⟩
    | some atoms =>
      pure ⟨if pairwiseDisjoint (atoms.map (·.square)) then some (atoms.map Certified.atom)
        else none, by rw [finishAllAtoms?, ite_eq_left hg, ← r.2, hr]⟩
  else pure ⟨none, by rw [finishAllAtoms?, ite_eq_right hg]⟩

/-- `finishAtoms?` through `finishAllAtomsM?`. -/
@[expose] def finishAtomsM? (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy)
    (tried : Array (Component × Option (Certified p))) :
    m {r : Option (Array (Certified p)) // r = finishAtoms? p target strategy tried} :=
  match strategy with
  | .nk => pure ⟨none, rfl⟩
  | .pellet => finishAllAtomsM? tick p target .pellet tried
  | .nkThenPellet => finishAllAtomsM? tick p target .nkThenPellet tried

end IsolationLoop

/-- `isolateLoop` with `tick` before each round and through the ticked round steps. -/
@[expose] def isolateLoopM (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy) :
    (fuel : Nat) → (work : Array Component) →
      m {r : Option (Array (Certified p)) // r = isolateLoop p target strategy fuel work}
  | 0, _ => pure ⟨none, by simp [isolateLoop]⟩
  | fuel + 1, work => do
    tick
    if hw : work.isEmpty = true then pure ⟨some #[], by rw [isolateLoop, ite_eq_left hw]⟩
    else do
      let tried ← IsolationLoop.attemptsM tick p strategy work
      let fin ← IsolationLoop.finishAtomsM? tick p target strategy tried.1
      match hf : fin.1 with
      | some rs => pure ⟨some rs, by
          rw [isolateLoop, ite_eq_right hw]; simp only [← tried.2]; rw [← fin.2, hf]⟩
      | none =>
        if he : IsolationLoop.emitReady target strategy tried.1 = true then
          pure ⟨some (IsolationLoop.outputs tried.1), by
            rw [isolateLoop, ite_eq_right hw]; simp only [← tried.2]; rw [← fin.2, hf]
            simp only [ite_eq_left he]⟩
        else do
          let w ← IsolationLoop.nextM tick p target tried.1
          let r ← isolateLoopM tick p target strategy fuel w.1
          pure ⟨r.1, by
            rw [isolateLoop, ite_eq_right hw]; simp only [← tried.2]; rw [← fin.2, hf]
            simp only [ite_eq_right he, r.2, w.2]⟩

/-- `isolateAll?` through `isolateLoopM`. -/
@[expose] def isolateAllM? (tick : m Unit) (p : ZPoly) (target : Int)
    (worklist : Array Component) (strategy : AtomStrategy := .nkThenPellet) :
    m {r : Option (Array (Certified p)) // r = isolateAll? p target worklist strategy} := do
  let r ← isolateLoopM tick p target strategy
    (fuelFor p target (worklist.foldl (fun m c => min m c.prec)
      ((worklist[0]?.map (·.prec)).getD 0))) worklist
  pure ⟨r.1, by rw [r.2, isolateAll?]⟩

/-- The seeded fold of `Seed.atoms?` over the components `l`, through `isolateAllM?`. -/
@[expose] def Seed.foldM (tick : m Unit) (p : ZPoly) (target : Int) (s : AtomStrategy) :
    (l : List Component) → (acc : Array (DyadicRootIsolation p)) →
      m {r : Option (Array (DyadicRootIsolation p)) //
        r = l.foldlM (init := acc) fun acc c => do
          let rs ← isolateAll? p target #[c] s
          let atoms := acc ++ (← rs.mapM Certified.asAtom?)
          if atoms.size ≤ p.natDegree then some atoms else none}
  | [], acc => pure ⟨some acc, rfl⟩
  | c :: l, acc => do
    let rs ← isolateAllM? tick p target #[c] s
    match h1 : rs.1 with
    | none => pure ⟨none, by simp [List.foldlM, ← rs.2, h1]⟩
    | some rs' =>
      match h2 : rs'.mapM Certified.asAtom? with
      | none => pure ⟨none, by simp [List.foldlM, ← rs.2, h1, h2]⟩
      | some as =>
        if h3 : (acc ++ as).size ≤ p.natDegree then do
          let r ← Seed.foldM tick p target s l (acc ++ as)
          pure ⟨r.1, by rw [Array.size_append] at h3; simp [List.foldlM, ← rs.2, h1, h2, h3, r.2]⟩
        else pure ⟨none, by rw [Array.size_append] at h3; simp [List.foldlM, ← rs.2, h1, h2, h3]⟩

/-- The seeded run of `Seed.atoms?` for a Pellet-bearing strategy `s`. -/
@[expose] def Seed.seededM (tick : m Unit) (p : ZPoly) (target : Int) (s : AtomStrategy)
    (hd : 0 < p.natDegree) (estimate : ZPoly → Array Seed.Approx)
    (estimateM : (q : ZPoly) → m {r : Array Seed.Approx // r = estimate q}) :
    m {r : Option (Array (DyadicRootIsolation p)) //
      r = do
        let work ← Seed.work? p hd (estimate p) (Seed.depth target)
        work.foldlM (init := #[]) fun acc c => do
          let rs ← isolateAll? p target #[c] s
          let atoms := acc ++ (← rs.mapM Certified.asAtom?)
          if atoms.size ≤ p.natDegree then some atoms else none} :=
  do
  let ⟨e, he⟩ ← estimateM p
  tick
  let w ← Seed.workM? tick p hd e (Seed.depth target)
  match w with
  | ⟨none, hw⟩ => pure ⟨none, by subst he; simp [← hw]⟩
  | ⟨some work, hw⟩ => do
    tick
    let r ← Seed.foldM tick p target s work.toList #[]
    pure ⟨r.1, by subst he; simp [← hw, r.2, Array.foldlM_toList]⟩

/-- `Seed.linear?` through `certifyPelletAtomM?` and `certifyAtomM?`. The rational centre is
computed before the first tick. -/
@[expose] def Seed.linearM? (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy) :
    m {r : Option (Array (DyadicRootIsolation p)) // r = Seed.linear? p target strategy} :=
  let s : DyadicSquare :=
    ⟨(-(p.coeff 0 : Rat) / (p.coeff 1 : Rat)).toDyadic (target + 2), 0, target⟩
  match strategy with
  | .pellet => do
    let r ← certifyPelletAtomM? tick p s
    pure ⟨r.1.map (#[·]), by rw [r.2]; rfl⟩
  | .nk => do
    let r ← certifyAtomM? tick p s
    pure ⟨r.1.map (#[·]), by rw [r.2]; rfl⟩
  | .nkThenPellet => do
    let r ← certifyAtomM? tick p s
    pure ⟨r.1.map (#[·]), by rw [r.2]; rfl⟩

/-- `Seed.atoms?` through `Seed.linearM?` and `isolateAllM?`. -/
@[expose] def Seed.atomsM? (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy)
    (hd : 0 < p.natDegree) (estimate : ZPoly → Array Seed.Approx)
    (estimateM : (q : ZPoly) → m {r : Array Seed.Approx // r = estimate q}) :
    m {r : Option (Array (DyadicRootIsolation p)) //
      r = Seed.atoms? p target strategy hd estimate} :=
  match strategy with
  | .nk => pure ⟨none, rfl⟩
  | .pellet =>
    if h1 : p.natDegree = 1 then do
      let r ← Seed.linearM? tick p target .pellet
      pure ⟨r.1, by rw [r.2, Seed.atoms?, ite_eq_left h1]⟩
    else do
      let r ← Seed.seededM tick p target .pellet hd estimate estimateM
      pure ⟨r.1, by rw [r.2, Seed.atoms?, ite_eq_right h1]⟩
  | .nkThenPellet =>
    if h1 : p.natDegree = 1 then do
      let r ← Seed.linearM? tick p target .nkThenPellet
      pure ⟨r.1, by rw [r.2, Seed.atoms?, ite_eq_left h1]⟩
    else do
      let r ← Seed.seededM tick p target .nkThenPellet hd estimate estimateM
      pure ⟨r.1, by rw [r.2, Seed.atoms?, ite_eq_right h1]⟩

/-- `exactAtoms?` through `isolateAllM?`. -/
@[expose] def exactAtomsM? (tick : m Unit) (p : ZPoly) (target : Int) (strategy : AtomStrategy)
    (hd : 0 < p.natDegree) :
    m {r : Option (Array (DyadicRootIsolation p)) // r = exactAtoms? p target strategy hd} := do
  let r ← isolateAllM? tick p target #[Component.cauchy p hd] strategy
  pure ⟨r.1.bind fun rs => rs.mapM Certified.asAtom?, by rw [exactAtoms?, r.2]⟩

/-- `ZPoly.isolateWith?` through `Seed.atomsM?` and `exactAtomsM?`. -/
@[expose] def ZPoly.isolateWithM? (tick : m Unit) (p : ZPoly) (h : HasOnlySimpleRoots p)
    (atom_prec : Int) (estimate : ZPoly → Array Seed.Approx)
    (estimateM : (q : ZPoly) → m {r : Array Seed.Approx // r = estimate q})
    (strategy : AtomStrategy := .nkThenPellet) :
    m {r : Option (Array (DyadicRootIsolation p)) //
      r = p.isolateWith? h atom_prec estimate strategy} :=
  if hd : 0 < p.natDegree then do
    let s ← Seed.atomsM? tick p (max atom_prec (separationDepth p : Int)) strategy hd estimate
      estimateM
    match hs : s.1 with
    | some atoms =>
      if ha : Seed.accepts (max atom_prec (separationDepth p : Int)) atoms = true then
        pure ⟨some atoms, by rw [ZPoly.isolateWith?, dite_eq_left hd]; simp only [← s.2, hs, ha]; rfl⟩
      else do
        let r ← exactAtomsM? tick p (max atom_prec (separationDepth p : Int)) strategy hd
        pure ⟨r.1, by
          rw [ZPoly.isolateWith?, dite_eq_left hd]; simp only [← s.2, hs, ha, r.2]; rfl⟩
    | none => do
      let r ← exactAtomsM? tick p (max atom_prec (separationDepth p : Int)) strategy hd
      pure ⟨r.1, by rw [ZPoly.isolateWith?, dite_eq_left hd]; simp only [← s.2, hs, r.2]⟩
  else if hz : p.size = 0 then
    pure ⟨none, by rw [ZPoly.isolateWith?, dite_eq_right hd, ite_eq_left hz]⟩
  else pure ⟨some #[], by rw [ZPoly.isolateWith?, dite_eq_right hd, ite_eq_right hz]⟩

/-- `ZPoly.isolateComplexRoots?` through `ZPoly.isolateWithM?`. -/
@[expose] def ZPoly.isolateComplexRootsM? (tick : m Unit) (p : ZPoly) (h : HasOnlySimpleRoots p)
    (atom_prec : Int) (strategy : AtomStrategy := .nkThenPellet) :
    m {r : Option (Array (DyadicRootIsolation p)) //
      r = p.isolateComplexRoots? h atom_prec strategy} :=
  ZPoly.isolateWithM? tick p h atom_prec Seed.approx (Seed.approxM tick) strategy

end Hex
