/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexCoverings

/-!
Oracle: none (core).
Mode: always (core).

Covered operations:
- `Covering.checkRefutation`, `Covering.checkRefutationWith .mcCallum`, the native pre-check
  `Covering.checkRefutationWithM`, `Covering.refutationAuto`,
  `Covering.refutation`, `Covering.required`,
  `Covering.cross`, `Covering.Cell.resolve`, `Covering.Cell.contains`.

Covered properties:
- refutations exported from searches under both `Budget.characterization`s
  check, over one, two and three variables; `refutationAuto` exports them with
  McCallum's projection, with product identities below `x₀`, and falls back to
  Collins' when a member is nullified over a child's point;
- the native pre-check agrees with the checker on exported and mutated certificates;
- mutated certificates reject: a dropped requirement, child or chain point, a
  shifted root index or chain index, a wrong defining polynomial, a wrong
  assignment, and a member with a root inside its sector;
- the required families of a shared endpoint and the cross terms of a pair
  whose degrees drop.

Covered edge cases:
- a shared endpoint of `x(x - 1)` and `x(x + 1)` whose defining polynomial
  `x` is not added to the other members;
- a sector spanning several chain cells, without the defining polynomial of
  an interior chain point among its members;
- the degree-drop crossing `u x² + x - 2`, `u x² + x - v` over `u = 0`,
  `1 < v < 3`, whose roots `2` and `v` cross: the singleton projections miss
  it and the cross term `v - 2` of the linear reducta detects it.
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

/-- The checker's verdict on `cert`, or `none` when the native pre-check
`Covering.checkRefutationWithM` disagrees with it. -/
private def verdict (φ : QF n) (cert : Covering.Cover) (op : Covering.Operator := .collins) :
    Option Bool :=
  let v := Covering.checkRefutationWith op n φ.kernelBody cert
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
private def sumSquares : QF 2 := .atom ⟨x * x + y * y, .lt⟩
private def circleParabola : QF 2 := .and (.atom ⟨x * x + y * y - c 1, .eq⟩)
    (.and (.atom ⟨y - x * x, .eq⟩) (.and (.atom ⟨x, .gt⟩) (.atom ⟨y - x, .ge⟩)))
private def derivative : QF 2 :=
  .and (.atom ⟨c 2 * x * x - c 1, .eq⟩) (.atom ⟨(y + x * x) * (y + x * x), .lt⟩)
-- `y + x + x²` and `y² - x` share the root `y = 0` over `x = 0`.
private def sharedRoot : QF 2 := .and (.atom ⟨y + x + x * x, .le⟩)
  (.and (.atom ⟨y * y - x, .ge⟩) (.and (.atom ⟨x, .eq⟩) (.atom ⟨y - c 1, .gt⟩)))
-- `x z + y` vanishes identically over `x = y = 0`.
private def nullified : QF 3 := .and (.atom ⟨x3 * z3 + y3, .gt⟩)
  (.and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩) (.atom ⟨z3 - c3 1, .lt⟩)))
private def sphere : QF 3 := .and (.atom ⟨x3 * x3 + y3 * y3 + z3 * z3 - c3 1, .lt⟩)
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
#guard !Covering.rootAtOrBelow (some { zero := true, total := 0, below := 0, isRoot := false }) &&
  !Covering.rootAtOrAbove (some { zero := true, total := 0, below := 0, isRoot := false }) &&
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
private def dropQ : KPoly := MvPoly.Kernel.toList (u3 * w3 * w3 + w3 - c3 2)
private def dropD : KPoly := MvPoly.Kernel.toList (u3 * w3 * w3 + w3 - v3)
private def vMinus2 : KPoly := [([0, 1], 1), ([0, 0], -2)]
private def twoMinusV : KPoly := [([0, 1], -1), ([0, 0], 2)]

#guard (Covering.cross 2 dropQ dropD).contains vMinus2 ||
  (Covering.cross 2 dropQ dropD).contains twoMinusV
#guard !((Cert.projection 2 [dropQ] ++ Cert.projection 2 [dropD]).any fun p =>
  p == vMinus2 || p == twoMinusV)
#guard Covering.requiredProjection 2 [dropQ, dropD] [[0], [1], [0, 1]] |>.any fun p =>
  p == vMinus2 || p == twoMinusV

/-! # McCallum's projection -/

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
