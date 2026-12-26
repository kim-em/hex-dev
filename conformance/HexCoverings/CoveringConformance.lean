/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexCoverings
import HexCoverings.Corpus

/-!
Oracle: none (core).
Mode: always (core).

Covered operations:
- `Covering.checkRefutation`, `Covering.checkRefutationWith .mcCallum`, the native pre-check
  `Covering.checkRefutationWithM`, `Covering.refutationAuto`,
  `Covering.refutation`, `Covering.required`,
  `Covering.cross`, `Covering.Cell.resolve`, `Covering.Cell.contains`,
  `Hex.CAD.Cert.mcProjection`, `Hex.CAD.Cert.lzProjection`.

Covered properties:
- a recomputed projection member past `Budget.projectionSize` fails the export with the
  projection-coefficients decline, and one at the limit exports, under Collins' and
  McCallum's projections and through `refutationAuto`'s Collins rerun, and `Cert.refutation`
  fails on one;
- refutations exported from searches under both `Budget.characterization`s
  check, over one, two and three variables; `refutationAuto` exports them with
  McCallum's projection, with product identities below `x₀`, and falls back to
  Collins' when a member is nullified over a child's point;
- the native pre-check agrees with the checker on exported and mutated certificates, and
  runs its tick on entering each covering, at each chain point and at each child, exactly
  `1 + |chain| + |children|` times over one variable, and inside nested coverings above it;
- McCallum's and Lazard's projections of a basis and of a pair are, by hand, the nonzero
  (respectively trailing and leading) coefficients and the resultants, the empty family
  projects to nothing, and a basis with a common factor in its coefficients is refused;
- mutated certificates reject: a dropped requirement, child or chain point, a
  shifted root index or chain index, a wrong defining polynomial, a wrong
  assignment, and a member with a root inside its sector;
- the required families of a shared endpoint and the cross terms of a pair
  whose degrees drop;
- the cross terms of a pair are, by hand, its resultant, the products of a
  linear reductum with a constant one, the powers of a constant member and,
  for an equal pair, only those of its constant reductum;
- the SPEC's named negative mutations reject: an omitted principal subresultant
  coefficient, a wrong normalization sign, an omitted reductum's cross term, a
  wrong multiplicity (in a factorization, and in the root-count evidence of a
  double root), a stale atom ID, cyclic sharing (a factor reference to the
  same or a later level), a specialized degree in place of the fixed bound, a
  finite root index for a zero polynomial, a zero sign from an enclosure, and a
  base change without inclusion evidence (missing facts, or a nested covering
  moved under another cell).

Covered edge cases:
- a shared endpoint `0` of the rays of `x(x - 1) < 0` and `x(x + 1) < 0`,
  defined by `x`, with the required pairs `{x, x - 1}` and `{x, x + 1}` only:
  adding `x + 1` to the left ray or `x - 1` to the right one rejects;
- a sector spanning several chain cells, without the defining polynomial of
  an interior chain point among its members;
- the degree-drop crossing `u x² + x - 2`, `u x² + x - v` over `u = 0`,
  `1 < v < 3`, whose roots `2` and `v` cross: the singleton projections miss
  it and the cross term `v - 2` of the linear reducta detects it;
- an equal pair and a member constant in the main variable under `cross`;
- a member nullified over the base, `x z + y` over `x = y = 0`, with chain
  points of another member.

Root counts over `ℤ` (`Fact.checkQ`, `Fact.checkAt`):
- a rational-only certificate, the covering characterization of
  `x² + y² + z² < 1 ∧ x + y + z > 2` with every sample at `m = t`: every fact is checked over
  `ℤ`, with the counts of `Fact.check`;
- a mixed certificate, the covering characterization of `x² + y² < 2 ∧ x y > 1`, with rational
  and algebraic samples: the facts with rational coordinates are checked over `ℤ`, including
  some at an algebraic sample, and the others by `Fact.check`, all with the counts of
  `Fact.check`;
- an algebraic-only fact, of `x² - 2` at `x = √2`: `Fact.checkQ` declines and `Fact.checkAt`
  falls back to `Fact.check`;
- the `ℤ` check reads no sign witness: at `x = 1`, the fact of `(x - 1)²(x - 3)` with its
  witnesses' signs negated fails `Fact.check` and passes `Fact.checkQ` with the true counts,
  while a negated first remainder fails both; with the last step's `nextScale` zero, which
  `Fact.check` allows for a zero remainder, `Fact.checkQ` declines and `Fact.checkAt` falls back.
-/

open Hex Hex.RealFormula Hex.Coverings

private def x1 : RealFormula.Poly 1 := MvPoly.X 0
private def c1 (k : Int) : RealFormula.Poly 1 := MvPoly.C k
private def x : RealFormula.Poly 2 := MvPoly.X 0
private def y : RealFormula.Poly 2 := MvPoly.X 1
private def c (k : Int) : RealFormula.Poly 2 := MvPoly.C k
private def x3 : RealFormula.Poly 3 := MvPoly.X 0
private def y3 : RealFormula.Poly 3 := MvPoly.X 1
private def z3 : RealFormula.Poly 3 := MvPoly.X 2
private def c3 (k : Int) : RealFormula.Poly 3 := MvPoly.C k

/-- The exported covering-characterization refutation of a search. -/
private def certOf (φ : QF n) (ch : Characterization := .full) : Option Covering.Cover :=
  match search φ { characterization := ch } with
  | .unsat t => (Covering.refutation φ t).toOption
  | _ => none

/-- The checker's verdict on `cert` (`Covering.checkRefutation` for Collins' operator), or
`none` when the native pre-check `Covering.checkRefutationWithM` disagrees with it. -/
private def verdict (φ : QF n) (cert : Covering.Cover) (op : Covering.Operator := .collins) :
    Option Bool :=
  let v := match op with
    | .collins => Covering.checkRefutation n φ.kernelBody cert
    | .mcCallum => Covering.checkRefutationWith .mcCallum n φ.kernelBody cert
  if v == Id.run (Covering.checkRefutationWithM (pure ()) op n φ.kernelBody cert) then some v
  else none

/-- The checker accepts `cert`, and so does the native pre-check. -/
private def ok (φ : QF n) (cert : Covering.Cover) : Bool := verdict φ cert == some true

/-- The checker rejects `cert`, and so does the native pre-check. -/
private def rejects (φ : QF n) (cert : Covering.Cover) : Bool := verdict φ cert == some false

private def certifies (φ : QF n) (ch : Characterization) : Bool :=
  (certOf φ ch).any (ok φ)

/-! # End to end -/

-- `x(x - 1) < 0 ∧ x(x + 1) < 0`: the rays at the shared endpoint 0.
private def shared : QF 1 := .and (.atom ⟨x1 * x1 - x1, .lt⟩) (.atom ⟨x1 * x1 + x1, .lt⟩)
-- `x ≥ 1 ∧ x ≤ 0`: one sector `(-∞, 1)` spans the chain cells `(-∞, 0)`, `0`, `(0, 1)`.
private def multi : QF 1 := .and (.atom ⟨x1 - c1 1, .ge⟩) (.atom ⟨-x1, .ge⟩)
private def sumSquares : QF 2 := Corpus.sumSquares
private def circleParabola : QF 2 := Corpus.circleParabola
private def derivative : QF 2 := Corpus.derivativeScale
-- `y + x + x²` and `y² - x` share the root `y = 0` over `x = 0`.
private def sharedRoot : QF 2 := .and (.atom ⟨y + x + x * x, .le⟩)
  (.and (.atom ⟨y * y - x, .ge⟩) (.and (.atom ⟨x, .eq⟩) (.atom ⟨y - c 1, .gt⟩)))
/-- `x z + y`, vanishing identically in `z` over `x = y = 0`. -/
private def plane : RealFormula.Poly 3 := x3 * z3 + y3
-- `x z + y` vanishes identically over `x = y = 0`.
private def nullified : QF 3 := .and (.atom ⟨plane, .gt⟩)
  (.and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩) (.atom ⟨z3 - c3 1, .lt⟩)))
private def sphere : QF 3 := .and (.atom ⟨Corpus.sphere, .lt⟩)
    (.atom ⟨x3 + y3 + z3 - c3 2, .gt⟩)

#guard [Characterization.full, .covering].all fun ch =>
  certifies shared ch && certifies multi ch && certifies sumSquares ch &&
    certifies circleParabola ch && certifies derivative ch && certifies sharedRoot ch &&
    certifies nullified ch && certifies sphere ch

/-! # Mutations -/

/-- Apply `f` to the first nested covering. -/
private def nested (f : Covering.Cover → Covering.Cover) : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    let rec go : List Covering.Node → List Covering.Node
      | [] => []
      | .split cl m p sub :: rest => .split cl m p (f sub) :: rest
      | n :: rest => n :: go rest
    .mk fam req chain (go children) assign certs

private def dropReq : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs => .mk fam req.dropLast chain children assign certs

private def shiftIndex : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam req (chain.map fun b => { b with index := b.index + 1 }) children assign certs

private def nextMember : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam req (chain.map fun b => { b with member := (b.member + 1) % fam.length })
      children assign certs

/-- Shift every child's chain indices by one. -/
private def shiftCells : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    let sh : Covering.Cell → Covering.Cell
      | .section i => .section (i + 1)
      | .sector lo hi => .sector (lo.map (· + 1)) (hi.map (· + 1))
    .mk fam req chain (children.map fun
      | .conflict cl m p a => .conflict (sh cl) m p a
      | .split cl m p s => .split (sh cl) m p s) assign certs

/-- Add member `g` to every child. -/
private def addMember (g : Nat) : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam req chain (children.map fun
      | .conflict cl m p a => .conflict cl (m ++ [g]) p a
      | .split cl m p s => .split cl (m ++ [g]) p s) assign certs

#guard match certOf circleParabola .covering with
  | none => false
  | some cert@(.mk fam req chain children assign certs) =>
    ok circleParabola cert &&
      rejects circleParabola (nested dropReq cert) &&
      rejects circleParabola (nested shiftIndex cert) &&
      rejects circleParabola (nested nextMember cert) &&
      rejects circleParabola (nested shiftCells cert) &&
      rejects circleParabola (.mk fam req chain children.dropLast assign certs) &&
      rejects circleParabola (.mk fam req chain.dropLast children assign certs) &&
      rejects circleParabola (.mk fam req chain children (assign.map fun _ => 0) certs) &&
      rejects circleParabola (shiftIndex cert)

/-! # Replay tick -/

/-- The verdict of the Collins replay with a counting tick, and the number of calls. -/
private def replayTicks (φ : QF n) (cert : Covering.Cover) : Bool × Nat :=
  (Covering.checkRefutationWithM (m := StateM Nat) (modify (· + 1)) .collins n φ.kernelBody
    cert).run 0

/-- The error `tickUntil` raises. -/
private def stopError : String := "stop"

/-- A tick that counts its calls and throws `stopError` at call `stop`. -/
private def tickUntil (stop : Nat) : StateT Nat (Except String) Unit := do
  let k ← get
  set (k + 1)
  if k + 1 == stop then throw stopError

-- The replay ticks on entering each covering, at each chain point and at each child; the
-- covering of `x₀` stores no projection, so a Collins replay over one variable ticks exactly
-- `1 + |chain| + |children|` times (`multi`). Over two variables the top level ticks as
-- often, and the circle–parabola replay ticks more, inside its nested coverings; a tick
-- that throws at the last call stops the replay, and one a call later does not.
#guard match certOf multi with
  | some cert@(.mk _ _ chain children _ _) =>
    replayTicks multi cert == (true, 1 + chain.length + children.length)
  | none => false
#guard match certOf circleParabola with
  | some cert@(.mk _ _ chain children _ _) =>
    let (v, k) := replayTicks circleParabola cert
    let run (s : Nat) := (Covering.checkRefutationWithM (tickUntil s) .collins 2
      circleParabola.kernelBody cert).run 0
    v && k > 1 + chain.length + children.length &&
      (match run k with | .error e => e == stopError | _ => false) &&
      (match run (k + 1) with | .ok (true, _) => true | _ => false)
  | none => false

/-! # Shared endpoint -/

-- The family is `[x, x - 1, x + 1]`; the chain point 0 is defined by `x`.
-- The left ray has members `x, x - 1` and the right ray `x, x + 1`. The
-- required families are the singletons and the pairs `{x, x - 1}` (`x - 1`
-- has a root above the left ray's bound) and `{x, x + 1}`.
#guard match certOf shared with
  | some cert@(.mk fam _ chain children _ _) =>
    let pts := (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).getD []
    ok shared cert &&
      fam == [MvPoly.Kernel.toList x1, MvPoly.Kernel.toList (x1 - c1 1),
        MvPoly.Kernel.toList (x1 + c1 1)] &&
      chain.map (fun b => (b.member, b.index)) == [(0, 0)] &&
      Covering.required 0 fam pts children == [[0], [1], [2], [0, 1], [0, 2]] &&
      -- `x + 1` has the root `-1` in the left ray, `x - 1` the root `1` in the right ray.
      rejects shared (addMember 1 cert) && rejects shared (addMember 2 cert)
  | none => false

/-! # An empty chain -/

-- `x² + 1` has no real root, so the covering of `x² + 1 < 0` is the one sector `(-∞, ∞)`
-- over an empty chain, and its only required family is the singleton of its member.
private def noRootPoly : RealFormula.Poly 1 := x1 * x1 + c1 1
private def noRoot : QF 1 := .atom ⟨noRootPoly, .lt⟩
#guard match certOf noRoot with
  | some cert@(.mk fam _ chain children _ _) =>
    ok noRoot cert && chain.isEmpty && fam == [MvPoly.Kernel.toList noRootPoly] &&
      children.map (·.head.1) == [.sector none none] &&
      Covering.required 0 fam [] children == [[0]]
  | none => false

/-! # A sector spanning several chain cells -/

-- The chain is `0` (defined by `x`) and `1` (defined by `x - 1`). The sector
-- `(-∞, 1)` with members `[x - 1]` is assigned the chain cells `(-∞, 0)`, `0`
-- and `(0, 1)`; it does not contain `x`, which has a root inside it.
#guard match certOf multi with
  | some cert@(.mk fam req chain children assign certs) =>
    ok multi cert &&
      chain.map (fun b => (b.member, b.index)) == [(1, 0), (0, 0)] &&
      children.map (·.head.1) == [.sector none (some 1), .sector (some 0) none] &&
      children.map (·.head.2.1) == [[0], [1]] &&
      -- The singletons, and the pair of the consecutive distinct defining members `x - 1`
      -- (index 0) and `x` (index 1); each sector's member defines its own bound, so neither
      -- adds a pair.
      (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).any
        (fun pts => Covering.required 0 fam pts children == [[0], [1], [0, 1]]) &&
      assign == [0, 0, 0, 1, 1] &&
      rejects multi (addMember 1 cert) &&
      -- The chain point `0` is not in the second sector `(0, ∞)`.
      rejects multi (.mk fam req chain children [0, 1, 0, 1, 1] certs)
  | none => false

#guard (Covering.Cell.sector none (some 1)).contains 2 &&
  !(Covering.Cell.sector (some 0) none).contains 1 && (Covering.Cell.section 0).contains 1
#guard match certOf multi with
  | some (.mk _ _ chain _ _ _) =>
    (Covering.Cell.sector (some 1) (some 1)).resolve chain == none &&
      (Covering.Cell.sector (some 1) (some 0)).resolve chain == none &&
      (Covering.Cell.sector (some 0) (some 1)).resolve chain == some (.sector (some (1, 0)) (some (0, 0))) &&
      (Covering.Cell.section 2).resolve chain == none
  | none => false

/-! # Defining polynomials and sided omission -/

-- Over `x = 0`, `y² - x` (fewer terms) and `y + x + x²` (lower degree in `y`)
-- both vanish at `y = 0`; degree in the main variable decides.
#guard Coverings.definingPolys 1 [y * y - x, y + x + x * x] #[#[0], #[0]] #[0] == #[some 1]

-- A zero specialization has no root on either side, so its pairs are omitted;
-- an unknown count keeps them.
#guard
  let zero : Option Count := some { zero := true, total := 0, below := 0, isRoot := false }
  !Covering.rootAtOrBelow zero && !Covering.rootAtOrAbove zero &&
  Covering.rootAtOrBelow none && Covering.rootAtOrAbove none &&
  Covering.rootAtOrBelow (some { zero := false, total := 1, below := 0, isRoot := true }) &&
  !Covering.rootAtOrBelow (some { zero := false, total := 1, below := 0, isRoot := false })

/-! # Degree drop -/

-- Over `(u, v)`, `q = u x² + x - 2` and `d = u x² + x - v`: their singleton
-- projections miss `v - 2`, which the cross term of the linear reducta
-- `x - 2` and `x - v` carries.
private def u3 : RealFormula.Poly 3 := MvPoly.X 0
private def v3 : RealFormula.Poly 3 := MvPoly.X 1
private def w3 : RealFormula.Poly 3 := MvPoly.X 2
/-- `q = u x² + x - 2`. -/
private def dropQPoly : RealFormula.Poly 3 := u3 * w3 * w3 + w3 - c3 2
/-- `d = u x² + x - v`. -/
private def dropDPoly : RealFormula.Poly 3 := u3 * w3 * w3 + w3 - v3
private def dropQ : KPoly := MvPoly.Kernel.toList dropQPoly
private def dropD : KPoly := MvPoly.Kernel.toList dropDPoly
private def vMinus2 : KPoly := [([0, 1], 1), ([0, 0], -2)]
private def twoMinusV : KPoly := [([0, 1], -1), ([0, 0], 2)]

-- `Res(x - 2, x - v)` is the determinant of `[[1, -2], [1, -v]]`, that is `2 - v`.
#guard (Covering.cross 2 dropQ dropD).contains twoMinusV
#guard !((Cert.projection 2 [dropQ] ++ Cert.projection 2 [dropD]).any fun p =>
  p == vMinus2 || p == twoMinusV)
#guard Covering.requiredProjection 2 [dropQ, dropD] [[0], [1], [0, 1]] |>.any fun p =>
  p == vMinus2 || p == twoMinusV

-- Three more pairs in `y` over `x`, by hand. The reducta of a member are its truncations,
-- the zero polynomial first, and a pair with a zero reductum of positive formal degree on
-- the other side vanishes. `y - x` and `y + x` (reducta `0, ∓x, y ∓ x`): the empty
-- determinant `1`, `x` and `-x` from a linear reductum with a constant one, and the
-- resultant `2x`, the determinant of `[[1, -x], [1, x]]`. A member constant in `y`, `x` with `y² - x`: `1`, then `x²` from `x` with
-- `y² - x`. The equal pair `y² - x` with itself: `1`, and `x²` from its constant reductum
-- `-x` with `y² - x`; its pairs of equal reducta vanish below the degree.
private def k2 (p : RealFormula.Poly 2) : KPoly := MvPoly.Kernel.toList p
private def k1 (p : RealFormula.Poly 1) : KPoly := MvPoly.Kernel.toList p

#guard
  let r := Covering.cross 1 (k2 (y - x)) (k2 (y + x))
  r.contains (k1 (c1 2 * x1)) &&
    r.contains (k1 x1) && r.contains (k1 (-x1)) && r.contains (k1 (c1 1)) && r.length == 4
#guard let p := k2 (y * y - x)
  let expected := [k1 (c1 1), k1 (x1 * x1)]
  Covering.cross 1 (k2 x) p == expected && Covering.cross 1 p p == expected

/-! # McCallum's projection -/

-- McCallum's and Lazard's projections of `y² + x y + x - 1` over `x`, by hand: its
-- coefficients are `x - 1, x, 1`, constant first, and `Res(f, ∂f)` is the determinant of
-- `[[1, x, x - 1], [2, x, 0], [0, 2, x]]`, `-x² + 4x - 4`. McCallum keeps every nonzero
-- coefficient, Lazard only the trailing and leading ones, so the interior `x` is McCallum's
-- alone. The coefficients `x, x` of `x y + x` share the factor `x`, so its basis is refused.
private def lzBasis : KPoly := k2 (y * y + x * y + x - c 1)
private def lzRes : KPoly := k1 (-(x1 * x1) + c1 4 * x1 - c1 4)
/-- The trailing coefficient `x - 1` of `lzBasis`, which both projections keep. -/
private def lzTrail : KPoly := k1 (x1 - c1 1)
/-- The leading coefficient `1` of `lzBasis`, which both projections keep. -/
private def lzLead : KPoly := k1 (c1 1)
/-- The middle coefficient `x` of `lzBasis`, which McCallum's projection alone keeps. -/
private def lzMid : KPoly := k1 x1
#guard let single := [lzBasis]
  Hex.CAD.Cert.mcProjection 1 single == some [lzTrail, lzMid, lzLead, lzRes] &&
    Hex.CAD.Cert.lzProjection 1 single == some [lzTrail, lzLead, lzRes]
#guard let common := [k2 (x * y + x)]
  Hex.CAD.Cert.mcProjection 1 common == none && Hex.CAD.Cert.lzProjection 1 common == none
-- The empty family projects to nothing. With `y - x`, coefficients `-x, 1`, the pair's
-- resultant is the determinant of `[[1, x, x - 1], [1, -x, 0], [0, 1, -x]]`, `2x² + x - 1`
-- (`f` at the root `y = x`), after `Res(f, ∂f)`; `-x` is trailing in `y - x`, so both
-- projections keep it.
#guard Hex.CAD.Cert.mcProjection 1 [] == some [] && Hex.CAD.Cert.lzProjection 1 [] == some []
#guard
  let pair := [lzBasis, k2 (y - x)]
  let pairTrail := k1 (-x1)
  let pairRes := k1 (c1 2 * x1 * x1 + x1 - c1 1)
  Hex.CAD.Cert.mcProjection 1 pair ==
      some [lzTrail, lzMid, lzLead, pairTrail, lzRes, pairRes] &&
    Hex.CAD.Cert.lzProjection 1 pair == some [lzTrail, lzLead, pairTrail, lzRes, pairRes]

-- Over one variable an exported certificate carries no products, so it checks with McCallum's
-- projection when every required family is a McCallum basis, as the exported families of
-- distinct irreducible factors are.
#guard [Characterization.full, .covering].all fun ch =>
  (certOf multi ch).any (Covering.checkRefutationWith .mcCallum 1 multi.kernelBody) &&
    (certOf shared ch).any (Covering.checkRefutationWith .mcCallum 1 shared.kernelBody)

/-- The operator `refutationAuto` exports a search's refutation with, if it checks. -/
private def autoOp (φ : QF n) (ch : Characterization := .full) : Option Covering.Operator :=
  match search φ { characterization := ch } with
  | .unsat t => match Covering.refutationAuto φ t with
    | .ok (op, cert) => if Covering.checkRefutationWith op n φ.kernelBody cert then some op else none
    | .error _ => none
  | _ => none

/-- Some covering below `x₀` carries product identities. -/
private partial def hasReq : Covering.Cover → Bool
  | .mk _ _ _ children _ _ => children.any fun
    | .split _ _ _ sub@(.mk _ req _ _ _ _) => !req.isEmpty || hasReq sub
    | _ => false

-- Over two and three variables the exported refutations are McCallum certificates whose
-- coverings of `x₁` and `x₂` carry McCallum product identities. Over `x = y = 0`, `x z + y`
-- vanishes identically, so the McCallum certificate is rejected and the export falls back to
-- Collins' projection.
#guard [Characterization.full, .covering].all fun ch =>
  [autoOp sumSquares ch, autoOp circleParabola ch, autoOp derivative ch, autoOp sharedRoot ch,
    autoOp sphere ch].all (· == some .mcCallum) && autoOp nullified ch == some .collins
#guard match search sphere with
  | .unsat t => (Covering.refutation sphere t {} .mcCallum).toOption.any fun cert =>
    verdict sphere cert .mcCallum == some true && hasReq cert
  | _ => false
#guard match search nullified with
  | .unsat t => (Covering.refutation nullified t {} .mcCallum).toOption.any fun cert =>
    verdict nullified cert .mcCallum == some false
  | _ => false

-- A covering of `nullified` does not refute `x z + y ≤ 0 ∧ x = 0 ∧ y = 0 ∧ z < 1`, which holds
-- at the origin: both exported certificates are rejected, an internal error that also says why
-- McCallum's projection was not used.
/--
info: internal error: exported refutation rejected
McCallum's projection was not used: its certificate was rejected
-/
#guard_msgs in
#eval match search nullified with
  | .unsat t =>
    let φ : QF 3 := .and (.atom ⟨plane, .le⟩)
      (.and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩) (.atom ⟨z3 - c3 1, .lt⟩)))
    match Covering.refutationAuto φ t with
    | .ok _ => IO.println "accepted"
    | .error e => IO.println e
  | _ => IO.println "not refuted"

-- McCallum's reason follows Collins' on a second line, unless the two are the same.
#guard Covering.fallbackReason "refutation export failed: a" "its certificate was rejected" ==
    "refutation export failed: a\nMcCallum's projection was not used: its certificate was rejected"
#guard Covering.fallbackReason "refutation export failed: a" "refutation export failed: a" ==
    "refutation export failed: a"

/-- Drop the chain certificates of every covering. -/
private partial def dropCerts : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign _ =>
    .mk fam req chain (children.map fun
      | .split cl m p s => .split cl m p (dropCerts s)
      | n => n) assign []

/-- Every covering carries chain certificates for its required families (`certified true`; a
presence check, since a linear resultant needs no witness and `checkRefutationWith` checks the
rest), or none does (`certified false`). -/
private partial def certified (carried : Bool) : Covering.Cover → Bool
  | .mk _ _ _ children _ certs =>
    (if carried then !certs.isEmpty else certs.isEmpty) && children.all fun
      | .split _ _ _ s => certified carried s
      | _ => true

-- McCallum's coverings carry the chain certificates of their required families, which do not
-- change what is checked; Collins' carry none.
#guard match search sphere with
  | .unsat t => (Covering.refutation sphere t {} .mcCallum).toOption.any (fun cert =>
      certified true cert &&
        Covering.checkRefutationWith .mcCallum 3 sphere.kernelBody (dropCerts cert)) &&
    (Covering.refutation sphere t).toOption.any (certified false)
  | _ => false

/-! # Named negative mutations

The mutations that the SPEC's conformance section requires to reject. The
checker recomputes every projection, so a certificate omits a principal
subresultant coefficient or a reductum's contribution by omitting the product
identity of that member. A certificate is an inductive tree, so a cycle among
its nodes cannot be written down; it shares data only through the
`(level, index)` references of its product identities into the families of
ancestor levels. A projection identity that refers to its own level's family,
which that projection constrains, or to a later level, violates that rule and
rejects. -/

/-- The first nested covering, the one `nested` rewrites. -/
private def firstNested : Covering.Cover → Option Covering.Cover
  | .mk _ _ _ children _ _ => children.findSome? fun
    | .split _ _ _ s => some s
    | _ => none

/-- Apply `f` to the product identities of the first nested covering. -/
private def nestedReq (f : List Cert.Prod → List Cert.Prod) : Covering.Cover → Covering.Cover :=
  nested fun | .mk fam req chain children assign certs => .mk fam (f req) chain children assign certs

/-- Apply `f` to the atom evidence of every conflict, at every level. -/
private partial def mapAtoms (f : List (Option Cert.Known) → List (Option Cert.Known)) :
    Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam req chain (children.map fun
      | .conflict cl m p a => .conflict cl m p (f a)
      | .split cl m p s => .split cl m p (mapAtoms f s)) assign certs

/-- Apply `f` to the factorization of every known atom. -/
private def mapFactors (f : Cert.Prod → Cert.Prod) : Covering.Cover → Covering.Cover :=
  mapAtoms (·.map (·.map fun w => { w with factors := f w.factors }))

/-- The factor exponents of every known atom, at every level. -/
private partial def atomExponents : Covering.Cover → List Nat
  | .mk _ _ _ children _ _ => children.flatMap fun
    | .conflict _ _ _ a => a.flatMap fun
      | some w => w.factors.factors.map (·.2.2)
      | none => []
    | .split _ _ _ s => atomExponents s

/-- The required projection of a covering of level `k + 1`, aligned as the
checker aligns it with the product identities. -/
private def reqMembers (k : Nat) : Covering.Cover → List KPoly
  | .mk fam _ chain children _ _ =>
    match chain.mapM (fun b => b.point.counts.map (b, ·)) with
    | some pts => Covering.requiredProjection k fam (Covering.required k fam pts children)
    | none => []

/-- The coefficients of the family members in their main variable. -/
private def coeffMembers (k : Nat) (fam : List KPoly) : List KPoly :=
  fam.flatMap fun f => (Covering.view k f).toArray.toList.map MvPoly.Kernel.toList

/-- The principal subresultant coefficients of each reductum of a family member
with its derivative, from one Brown run each (`pscsM_id`). -/
private def pscMembers (k : Nat) (fam : List KPoly) : List KPoly :=
  fam.flatMap fun f => (DensePoly.reducta (Covering.view k f)).flatMap fun r =>
    (Id.run (pscsM (pure ()) r r.derivative)).map MvPoly.Kernel.toList

/-- Replace the `i`-th product identity by the `j`-th. -/
private def swapReq (i j : Nat) (req : List Cert.Prod) : List Cert.Prod :=
  match req[j]? with
  | some p => req.set i p
  | none => req

-- Omitted PSC: the level-1 family of the circle–parabola refutation contains
-- `y² + x² - 1`, whose principal subresultant coefficient with its derivative
-- `4x² - 4` is not a coefficient of any member. Omitting its identity, or
-- replacing it by another member's, rejects.
#guard match certOf circleParabola with
  | none => false
  | some cert => (firstNested cert).any fun sub => match sub with
    | .mk sfam sreq _ _ _ _ =>
      let qs := reqMembers 1 sub
      match qs.findIdx? (fun q => (pscMembers 1 sfam).contains q && !(coeffMembers 1 sfam).contains q) with
      | none => false
      | some i =>
        ok circleParabola cert && qs.length == sreq.length &&
          rejects circleParabola (nestedReq (·.eraseIdx i) cert) &&
          rejects circleParabola (nestedReq (swapReq i (if i == 0 then 1 else 0)) cert)

-- Wrong normalization sign: `c · q = d · ∏ fᵢ^{eᵢ}` with `d` or `c` negated, in a
-- projection identity and in every atom's factorization.
#guard match certOf circleParabola with
  | none => false
  | some cert =>
    let neg (f : Cert.Prod → Cert.Prod) : List Cert.Prod → List Cert.Prod
      | p :: rest => f p :: rest
      | [] => []
    ok circleParabola cert &&
      rejects circleParabola (nestedReq (neg fun p => { p with d := -p.d }) cert) &&
      rejects circleParabola (nestedReq (neg fun p => { p with c := -p.c }) cert) &&
      rejects circleParabola (mapFactors (fun p => { p with d := -p.d }) cert)

-- Wrong multiplicity in a factorization: the atom `(x - y)²` is factored as
-- `(x - y)^2`; exponent `1` or `3` rejects.
private def square : QF 2 := Corpus.squareNegative

#guard match certOf square with
  | none => false
  | some cert =>
    let bump (f : Nat → Nat) := mapFactors fun p =>
      { p with factors := p.factors.map fun (j, i, e) => (j, i, f e) }
    ok square cert && (atomExponents cert).contains 2 &&
      rejects square (bump (· - 1) cert) && rejects square (bump (· + 1) cert)

-- Wrong multiplicity in root counting: at the sample `x₁ = 1`, the root-count
-- evidence of `(x₁ - 1)²(x₁ - 3)` counts its double root once (two distinct
-- roots, none below, the sample a root), as does that of `(x₁ - 1)(x₁ - 3)`.
-- The remainder sequence of the double-root member ends in `gcd(F, F') ∼ x₁ - 1`
-- after two steps. Keeping the member and the chain head, each corruption of
-- that remainder evidence rejects: stopping before the gcd, continuing past it
-- with a nonzero constant remainder (as for a squarefree member), and negating
-- the first remainder. The evidence of either member also rejects for the other.
private def oneSample : Option LiteralSample :=
  let m : ZPoly := DensePoly.ofList [0, 1]
  let lo := Dyadic.ofIntWithPrec (-1) 0
  let hi := Dyadic.ofIntWithPrec 1 0
  if h : lo < hi then
    (IntTarskiCertificate.certify m (LiteralSample.constZ 1) ⟨lo, hi, h⟩).map fun count =>
      { m, lo, hi, coords := [(LiteralSample.constZ 1, 1)], count }
  else none

#guard match oneSample with
  | none => false
  | some s =>
    let k (n : Int) : RealFormula.Poly 1 := MvPoly.C n
    let double := (x1 - k 1) * (x1 - k 1) * (x1 - k 3)
    let simple := (x1 - k 1) * (x1 - k 3)
    let vals := #[RealAlgebraicNumber.ofRat 1]
    let count : Count := { zero := false, total := 2, below := 0, isRoot := true }
    match Cert.factOf s vals 1 double (rootsOver #[] double) 64,
      Cert.factOf s vals 1 simple (rootsOver #[] simple) 64 with
    | .ok fd, .ok fs =>
      let f := Cert.toK 1 double
      let withSteps (g : List Step → List Step) : Fact :=
        { fd with chain := { fd.chain with steps := g fd.chain.steps } }
      let one : BPoly := DensePoly.C (LiteralSample.constZ 1)
      let pastGcd (st : List Step) : List Step := match st.reverse with
        | last :: rest => (rest.reverse ++
            [{ last with next := one, nextScale := 1 }, { last with next := 0 }])
        | [] => []
      let negFirst : List Step → List Step
        | st :: rest => { st with next := -st.next } :: rest
        | [] => []
      s.check && fd.chain.steps.length == 2 &&
        Fact.check s 1 f (withSteps List.dropLast) == none &&
        Fact.check s 1 f (withSteps pastGcd) == none &&
        Fact.check s 1 f (withSteps negFirst) == none &&
        Fact.check s 1 (Cert.toK 1 double) fd == some count &&
        Fact.check s 1 (Cert.toK 1 simple) fs == some count &&
        Fact.check s 1 (Cert.toK 1 double) fs == none &&
        Fact.check s 1 (Cert.toK 1 simple) fd == none
    | _, _ => false

-- Stale atom ID: atom evidence is positional in the formula's atom order.
-- Rotating it rejects, and so does checking the certificate against the same
-- conjunction with its first two atoms exchanged, which has its own refutation.
private def circleParabolaSwapped : QF 2 := Corpus.circleParabolaSwapped

#guard match certOf circleParabola with
  | none => false
  | some cert =>
    ok circleParabola cert && certifies circleParabolaSwapped .full &&
      rejects circleParabola (mapAtoms (·.rotateLeft 1) cert) &&
      rejects circleParabolaSwapped cert

-- Cyclic sharing: the covering tree has no cycles in its node structure, and a
-- product identity may refer only to ancestor families. The identities of the
-- covering of `x₁` (level 2) may refer only to level 1; a same-level reference
-- to level 2 or a forward reference to level 3 violates that rule and rejects
-- in the ancestor-path lookup.
#guard match certOf circleParabola with
  | none => false
  | some cert =>
    let relevel (j : Nat) := nestedReq (·.map fun p =>
      { p with factors := p.factors.map fun (_, i, e) => (j, i, e) })
    ok circleParabola cert &&
      (firstNested cert).any (fun | .mk _ req _ _ _ _ => req.any (!·.factors.isEmpty)) &&
      rejects circleParabola (relevel 2 cert) && rejects circleParabola (relevel 3 cert)

-- Omitted reductum: `u x² + x - 2 = 0 ∧ u x² + x - v = 0 ∧ v > 3` is refuted,
-- and its covering of `x` needs `v - 2`, the cross term of the linear reducta
-- (see § Degree drop). Omitting that identity rejects.
private def dropDegree : QF 3 := .and (.atom ⟨dropQPoly, .eq⟩)
  (.and (.atom ⟨dropDPoly, .eq⟩) (.atom ⟨v3 - c3 3, .gt⟩))

/-- Apply `f` to every covering of level `k + 1` at depth `k`, with its required
projection. -/
private partial def atLevel (k : Nat) (f : List KPoly → List Cert.Prod → List Cert.Prod) :
    Nat → Covering.Cover → Covering.Cover
  | d, cover@(.mk fam req chain children assign certs) =>
    let req := if d == k then f (reqMembers k cover) req else req
    .mk fam req chain (children.map fun
      | .split cl m p s => .split cl m p (atLevel k f (d + 1) s)
      | n => n) assign certs

/-- The required projections of the coverings at depth `k`. -/
private partial def membersAt (k : Nat) : Nat → Covering.Cover → List KPoly
  | d, cover@(.mk _ _ _ children _ _) =>
    (if d == k then reqMembers k cover else []) ++ children.flatMap fun
      | .split _ _ _ s => membersAt k (d + 1) s
      | _ => []

#guard match certOf dropDegree with
  | none => false
  | some cert =>
    let cross (q : KPoly) := q == vMinus2 || q == twoMinusV
    let dropCross (qs : List KPoly) (req : List Cert.Prod) : List Cert.Prod :=
      match qs.findIdx? cross with
      | some i => req.eraseIdx i
      | none => req
    ok dropDegree cert && (membersAt 2 0 cert).any cross &&
      rejects dropDegree (atLevel 2 dropCross 0 cert)

-- Specialized degree in place of the fixed bound: the coverings of `x` check the projection
-- at the formal degrees of `u x² + x - 2` and `u x² + x - v`, which has members vanishing
-- where `u = 0` (the leading coefficient `u`, and the resultant of `u x² + x - 2` with its
-- derivative), where the degrees drop. A projection at the specialized degrees there is that
-- of the linear `x - 2` and `x - v`, whose cross term is `v - 2`; justifying each vanishing
-- member by the identity of `v - 2` rejects.
#guard match certOf dropDegree with
  | none => false
  | some cert =>
    let cross (q : KPoly) := q == vMinus2 || q == twoMinusV
    let vanish (q : KPoly) := !q.isEmpty && q.all fun t => t.1.headD 0 > 0
    let specialized (qs : List KPoly) (req : List Cert.Prod) : List Cert.Prod :=
      match qs.findIdx? cross with
      | none => req
      | some j => match req[j]? with
        | none => req
        | some pc => (qs.zip req).map fun (q, p) => if vanish q then pc else p
    ok dropDegree cert && (membersAt 2 0 cert).any vanish &&
      rejects dropDegree (atLevel 2 specialized 0 cert)

/-- The known atoms of every conflict, at every level. -/
private partial def knownAtoms : Covering.Cover → List Cert.Known
  | .mk _ _ _ children _ _ => children.flatMap fun
    | .conflict _ _ _ a => a.filterMap id
    | .split _ _ _ s => knownAtoms s

-- Zero sign from an enclosure: a zero sign claimed for an atom whose remainder at its
-- conflict point is nonconstant rejects, since the enclosure never certifies zero. The
-- sphere's conflicts have algebraic points with such remainders.
#guard match certOf sphere with
  | none => false
  | some cert =>
    let nonconst (w : Cert.Known) := w.sign.remainder.size > 1
    let zero := mapAtoms (·.map (·.map fun w =>
      if nonconst w then { w with sign := { w.sign with sign := 0 } } else w)) cert
    ok sphere cert && (knownAtoms cert).any nonconst && rejects sphere zero

-- Finite root index for a zero polynomial: over `x = y = 0`, the irreducible `x z + y`
-- vanishes identically while `z² - 1` gives the chain points `±1`, and
-- `x = 0 ∧ y = 0 ∧ (x z + y > 0 ∨ z² < 1) ∧ z² ≥ 1` is refuted. Adding the fact of `x z + y`
-- (a zero count) to a chain point of such a covering of `z` keeps it accepted; stating that
-- point as the root of index 0 of `x z + y` rejects.
private def nullPlane : QF 3 :=
  let unit := z3 * z3 - c3 1
  .and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩)
    (.and (.or (.atom ⟨plane, .gt⟩) (.atom ⟨unit, .lt⟩)) (.atom ⟨unit, .ge⟩)))
private def xzy : KPoly := MvPoly.Kernel.toList plane

/-- The fact of `x z + y` at a chain point where it vanishes identically. -/
private def zeroFact (b : Covering.Bound) : Option Fact :=
  match Cert.factOf b.point.sample #[] 3 plane #[] 64 with
  | .ok fact => if (Fact.check b.point.sample 3 xzy fact).any (·.zero) then some fact else none
  | .error _ => none

/-- In each covering of `z` with `x z + y` in its family, give the first chain point over
which `x z + y` vanishes its fact, and with `index := some a` make it the root of index `a`
of `x z + y`. -/
private partial def zeroIndexed (index : Option Nat) (d : Nat) : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    let chain := if d != 2 then chain else match fam.findIdx? (· == xzy), chain with
      | some i, b :: rest => match zeroFact b with
        | some fact =>
          let b' := { b with point := { b.point with facts := b.point.facts ++ [(3, xzy, fact)] } }
          (match index with | some a => { b' with member := i, index := a } | none => b') :: rest
        | none => chain
      | _, _ => chain
    .mk fam req chain (children.map fun
      | .split cl m p s => .split cl m p (zeroIndexed index (d + 1) s)
      | n => n) assign certs

/-- The coverings of `z` whose family has `x z + y`, vanishing at their first chain point. -/
private partial def zeroHits (d : Nat) : Covering.Cover → Nat
  | .mk fam _ chain children _ _ =>
    (if d == 2 && fam.contains xzy && (chain.head?.bind zeroFact).isSome then 1 else 0) +
      (children.map fun
        | .split _ _ _ s => zeroHits (d + 1) s
        | _ => 0).sum

#guard match certOf nullPlane with
  | none => false
  | some cert =>
    ok nullPlane cert && zeroHits 0 cert > 0 && ok nullPlane (zeroIndexed none 0 cert) &&
      rejects nullPlane (zeroIndexed (some 0) 0 cert)

-- Base change without inclusion evidence: the points of a nested covering carry the facts
-- that place them in its base cell. Dropping their level-1 facts rejects, and so does
-- exchanging the nested coverings of two children, each then certified over the other's cell.
private def strip (p : Cert.Point) : Cert.Point := { p with facts := p.facts.filter (·.1 != 1) }

private def stripCover : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam req (chain.map fun b => { b with point := strip b.point }) (children.map fun
      | .conflict cl m p a => .conflict cl m (strip p) a
      | .split cl m p s => .split cl m (strip p) s) assign certs

private def splits (children : List Covering.Node) : List Nat :=
  children.zipIdx.filterMap fun
    | (.split .., i) => some i
    | _ => none

private def exchange : Covering.Cover → Covering.Cover
  | cover@(.mk fam req chain children assign certs) =>
    match splits children with
    | i :: j :: _ => match children[i]?, children[j]? with
      | some (.split ci mi pi si), some (.split cj mj pj sj) =>
        .mk fam req chain ((children.set i (.split ci mi pi sj)).set j (.split cj mj pj si))
          assign certs
      | _, _ => cover
    | _ => cover

#guard match certOf circleParabola with
  | none => false
  | some cert@(.mk _ _ chain children _ _) =>
    ok circleParabola cert && !chain.isEmpty && (splits children).length ≥ 2 &&
      rejects circleParabola (nested stripCover cert) && rejects circleParabola (exchange cert)


/-! # The projection-coefficients guard in export -/

-- Covering export recomputes the projections of the required families and checks each member
-- against the budget's `projectionSize` before it factors it. The search here uses the default
-- limit; only the export's limit is small, so the decline is the export's. Each pair is the
-- largest export member's size `M` minus one, which declines, and `M`, which exports.

private def termsPoly {N : Nat} (ts : List (List Nat × Int)) : RealFormula.Poly N :=
  MvPoly.ofTerms (ts.filterMap fun (e, c) =>
    if h : e.toArray.size = N then some (⟨e.toArray, h⟩, c) else none)

/-- `x - z^4 = 0 ∧ y - x^5 = 0 ∧ y + 1 ≤ 0` over `(z, y, x)`, which has no real solution. -/
private def chain45 : QF 3 :=
  .and (.atom ⟨termsPoly [([0, 0, 1], 1), ([4, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨termsPoly [([0, 1, 0], 1), ([0, 0, 5], -1)], .eq⟩)
      (.atom ⟨termsPoly [([0, 1, 0], 1), ([0, 0, 0], 1)], .le⟩))

/-- `y^3 = 2 ∧ y = x^3 ∧ x < 0` over `(x, y)`, which has no real solution; McCallum's
projection accepts its required families. -/
private def eis3 : QF 2 :=
  .and (.atom ⟨termsPoly [([0, 3], 1), ([0, 0], -2)], .eq⟩)
    (.and (.atom ⟨termsPoly [([0, 1], 1), ([3, 0], -1)], .eq⟩) (.atom ⟨termsPoly [([1, 0], 1)], .lt⟩))

/-- The export of the search's covering of `φ` under `op`, or with `refutationAuto` when `op` is
`none`, with the projection limit `limit`: the exported operator, or the export's error. -/
private def exportAt {N : Nat} (φ : QF N) (op : Option Covering.Operator) (limit : Nat) : String :=
  match search φ with
  | .unsat t =>
    let budget : Budget := { projectionSize := limit }
    match op with
    | some op => match Covering.refutation φ t budget op with
      | .ok _ => "exported"
      | .error e => e
    | none => match Covering.refutationAuto φ t budget with
      | .ok (op, _) => s!"exported under {repr op}"
      | .error e => e
  | _ => "not refuted"

/--
info: "projection coefficients (uninterruptible-evaluation guard) exceeded: limit 20, requested 21; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt chain45 (some .collins) 20

/-- info: "exported" -/
#guard_msgs in
#eval exportAt chain45 (some .collins) 21

/--
info: "projection coefficients (uninterruptible-evaluation guard) exceeded: limit 9, requested 10; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt eis3 (some .mcCallum) 9

/-- info: "exported" -/
#guard_msgs in
#eval exportAt eis3 (some .mcCallum) 10

-- `refutationAuto` reruns a declined McCallum export under Collins' operator, whose export
-- declines too.
/--
info: "refutation export failed: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 9, requested 10; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt eis3 none 9

/-- info: "exported under Hex.Coverings.Covering.Operator.mcCallum" -/
#guard_msgs in
#eval exportAt eis3 none 10

-- `Cert.refutation`, which exports the Collins projection of each whole family of a `.full`
-- search, fails the export on a projection member past the limit and exports at the default
-- limit.
#guard match search chain45 { characterization := .full } with
  | .unsat t => (Cert.refutation chain45 t { projectionSize := 1 }).isNone &&
      (Cert.refutation chain45 t).isSome
  | _ => false

/-! # Root counts over `ℤ` -/

/-- Every fact of every point of a covering certificate, with the point's sample. -/
private partial def allFacts : Covering.Cover → List (LiteralSample × Nat × KPoly × Fact)
  | .mk _ _ chain children _ _ =>
    let pts := chain.map (·.point) ++ children.map fun
      | .conflict _ _ p _ => p
      | .split _ _ p _ => p
    pts.flatMap (fun p => p.facts.map fun (j, f, fa) => (p.sample, j, f, fa)) ++
      children.flatMap fun
        | .split _ _ _ c => allFacts c
        | _ => []

/-- `Fact.checkAt` gives the counts of `Fact.check`. -/
private def agrees (e : LiteralSample × Nat × KPoly × Fact) : Bool :=
  let (s, j, f, fa) := e
  fa.checkAt s j f == fa.check s j f && (fa.check s j f).isSome

/-- The fact is checked over `ℤ`. -/
private def overZ (e : LiteralSample × Nat × KPoly × Fact) : Bool :=
  let (s, j, f, fa) := e
  (fa.checkQ s.coords j f).isSome

private def ball : QF 3 := .and (.atom ⟨x3 * x3 + y3 * y3 + z3 * z3 - c3 1, .lt⟩)
  (.atom ⟨x3 + y3 + z3 - c3 2, .gt⟩)

private def hyperbola : QF 2 :=
  .and (.atom ⟨x * x + y * y - c 2, .lt⟩) (.atom ⟨x * y - c 1, .gt⟩)

#guard match certOf ball .covering with
  | some cert =>
    ok ball cert && (allFacts cert).all fun e => agrees e && overZ e && e.1.m.size == 2
  | none => false

#guard match certOf hyperbola .covering with
  | some cert =>
    let fs := allFacts cert
    ok hyperbola cert && fs.all agrees && fs.any (!overZ ·) &&
      fs.any fun e => e.1.m.size > 2 && overZ e
  | none => false

-- The kernel evaluates the `ℤ` operations as `Point.counts` runs them in `nra`'s check (the
-- `#guard`s above and below run compiled code): homogenized Horner, trimming and
-- specialization, here of `(3x - 1) y³ + (x + 1) y² + 1` at `x = 1/3`, which sums terms of
-- one degree, cancels the leading coefficient and leaves a gap.
example : ZList.evalAt [-1, 0, 1] 3 2 = 5 := by decide
example : ZList.trim [1, 0, 2, 0, 0] = [1, 0, 2] := by decide
example : ZList.specialize [(1, 3)] 2
    [([1, 3], 3), ([0, 3], -1), ([1, 2], 1), ([0, 2], 1), ([0, 0], 1)] = [3, 0, 4] := by decide

private def sqrt2 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1]))[1]!

#guard
  let p := x1 * x1 - c1 2
  let f := Cert.toK 1 p
  let count : Count := { zero := false, total := 2, below := 1, isRoot := true }
  match exportSample #[sqrt2] with
  | .ok s => match Cert.factOf s #[sqrt2] 1 p (rootsOver #[] p) 64 with
    | .ok fact => s.m.size == 3 && s.check && fact.checkQ s.coords 1 f == none &&
        fact.check s 1 f == some count && fact.checkAt s 1 f == some count
    | .error _ => false
  | .error _ => false

#guard match oneSample with
  | none => false
  | some s =>
    let k (n : Int) : RealFormula.Poly 1 := MvPoly.C n
    let double := (x1 - k 1) * (x1 - k 1) * (x1 - k 3)
    let f := Cert.toK 1 double
    let count : Count := { zero := false, total := 2, below := 0, isRoot := true }
    match Cert.factOf s #[RealAlgebraicNumber.ofRat 1] 1 double (rootsOver #[] double) 64 with
    | .ok fd =>
      let neg (w : SignWitness) : SignWitness := { w with sign := -w.sign }
      let flipped : Fact :=
        { fd with loSigns := fd.loSigns.map neg, hiSigns := fd.hiSigns.map neg }
      let negFirst : Fact := { fd with chain := { fd.chain with steps := match fd.chain.steps with
        | st :: rest => { st with next := -st.next } :: rest
        | [] => [] } }
      let last := fd.chain.steps.getLast?.toList.map ({ · with nextScale := 0 })
      let zeroLast : Fact :=
        { fd with chain := { fd.chain with steps := fd.chain.steps.dropLast ++ last } }
      fd.checkQ s.coords 1 f == some count && fd.checkAt s 1 f == some count &&
        flipped.check s 1 f == none && flipped.checkQ s.coords 1 f == some count &&
        flipped.checkAt s 1 f == some count &&
        negFirst.checkQ s.coords 1 f == none && negFirst.checkAt s 1 f == none &&
        zeroLast.checkQ s.coords 1 f == none && zeroLast.checkAt s 1 f == some count
    | .error _ => false
