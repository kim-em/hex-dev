/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexReflectTheory.Display
public import HexReflectTheory.Display
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs

/-!
# Side-condition display conformance

**Oracle:** none.

**Mode:** `always`.

**Covered operations:**

* `HexReflectTheory.displayPolynomial`, with and without caller-supplied
  definitions to unfold;
* `HexReflectTheory.closedNormNum`.

**Covered properties:**

* the displayed polynomial is source syntax over the original atoms: no
  evaluation map, quoted term list, valuation or residue coefficient remains;
* the returned equation between the quoted evaluation and its display is
  accepted by the kernel;
* coefficient one and exponent one are not shown, and a negative coefficient
  is shown as a subtraction;
* a residue coefficient `c` modulo `p` is shown as `c - p` when `p < 2c` and as
  `c` otherwise;
* a local hypothesis about an atom does not change the display;
* without the caller's definition to unfold, the display leaves the caller's
  denotation in place;
* `closedNormNum` proves `1 ≠ 0` in any nontrivial carrier by `one_ne_zero`,
  and other closed numeral conditions, equalities included, by `norm_num`; every
  returned proof is accepted by the kernel;
* `closedNormNum` returns no proof for a condition containing a metavariable or
  a source value variable, or one that `norm_num` does not prove.

**Covered edge cases:**

* the empty term list, displayed as `0`;
* a one-atom and a three-atom environment, including a large exponent;
* residue coefficients on both sides of the signed-representative boundary;
* type and instance parameters in a closed condition, with and without
  `CharZero`;
* a value variable in scope that the condition does not mention;
* a false closed condition.
-/

namespace Hex.ReflectDisplayConformance

open Lean Meta Elab Term Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

instance : ZMod64.Bounds 5 := ⟨by decide, by decide⟩
instance : ZMod64.Bounds 7 := ⟨by decide, by decide⟩

section
variable {C : Type} [CommRing C] [DecidableEq C] [BEq C] [LawfulBEq C] {k : Nat}

/-- A caller's denotation, with the coefficient instances fixed as in the rank
and determinantal-ideal frontends. -/
def denote (g : MvPoly.Kernel.PolyList C) : MvPoly k C Mono.grevlex := MvPoly.Kernel.denote g
end

/-- Constants that must not survive in a displayed polynomial. -/
meta def quoted : Array Name :=
  #[``HexMvPolyTheory.eval₂MathlibHom, ``denote, ``MvPoly.Kernel.denote,
    ``Hex.Reflect.ctxValuation, ``Lean.RArray.get, ``HexReflectTheory.residueHom,
    ``HexReflectTheory.signedResidue, ``ZMod64.ofNat]

meta def elabClosed (stx : Term) : TermElabM Expr := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Add `∀ xs, type` to the environment with the given proof, so that the
kernel checks it. -/
meta def kernelCheck (xs : Array Expr) (proof : Expr) : MetaM Unit := do
  let name ← mkFreshUserName `Hex.ReflectDisplayConformance.proof
  let type ← mkForallFVars xs (← inferType proof)
  let value ← mkLambdaFVars xs proof
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Display the body of `source` (a function of the atoms) and compare it with
the body of `expected`, a function of the same atoms. -/
meta def checkDisplay (source expected : Term) (extra : Array Name := #[``denote])
    (clean := true) : TermElabM Unit := do
  let d ← elabClosed source
  let e ← elabClosed expected
  lambdaTelescope d fun xs body => do
    let r ← HexReflectTheory.displayPolynomial body extra
    let shown ← instantiateMVars r.expr
    let want := e.beta xs
    unless ← withReducible (isDefEq shown want) do
      throwError "display mismatch: {shown}, expected {want}"
    if clean then
      for c in quoted do
        if shown.containsConst (· == c) then throwError "{c} remains in {shown}"
    let proof ← r.getProof
    unless ← isDefEq (← inferType proof) (← mkEq body shown) do
      throwError "proof has the wrong type"
    kernelCheck xs proof

/-- Run `closedNormNum` on the body of `condition` and check whether it proves
it; `viaOne` requires the `one_ne_zero` shortcut. -/
meta def checkClosed (condition : Term) (proves : Bool) (viaOne := false) :
    TermElabM Unit := do
  let c ← elabClosed condition
  lambdaTelescope c fun xs body => do
    match ← HexReflectTheory.closedNormNum body with
    | none => if proves then throwError "no proof of {body}"
    | some proof =>
      unless proves do throwError "unexpected proof of {body}"
      unless ← isDefEq (← inferType proof) body do throwError "proof has the wrong type"
      if viaOne && !proof.isAppOf ``one_ne_zero then
        throwError "expected the one_ne_zero shortcut"
      kernelCheck xs proof

/-! # `displayPolynomial` -/

/-- info: integer display: two atoms, subtraction, unit coefficient and exponent -/
#guard_msgs in
run_elab do
  checkDisplay
    (← `(fun (x y : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.leaf y)) 2)
      (denote [([2, 1], (3 : Int)), ([0, 1], -1), ([0, 0], 1)])))
    (← `(fun (x y : ℚ) => 3 * (x ^ 2 * y) + (1 - y)))
  logInfo "integer display: two atoms, subtraction, unit coefficient and exponent"

/-- info: empty term list displays as zero -/
#guard_msgs in
run_elab do
  checkDisplay
    (← `(fun (x : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.leaf x) 1) (denote ([] : MvPoly.Kernel.PolyList Int))))
    (← `(fun (_ : ℚ) => (0 : ℚ)))
  logInfo "empty term list displays as zero"

/-- info: three atoms with a large exponent -/
#guard_msgs in
run_elab do
  checkDisplay
    (← `(fun (x y z : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.branch 2 (.leaf y) (.leaf z))) 3)
      (denote [([0, 0, 40], (-2 : Int)), ([1, 1, 1], 1)])))
    (← `(fun (x y z : ℚ) => x * (y * z) - 2 * z ^ 40))
  logInfo "three atoms with a large exponent"

/-- info: a hypothesis about an atom leaves the display unchanged -/
#guard_msgs in
run_elab do
  checkDisplay
    (← `(fun (x y : ℚ) (_ : x = 0) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.leaf y)) 2)
      (denote [([2, 1], (3 : Int)), ([0, 1], -1), ([0, 0], 1)])))
    (← `(fun (x y : ℚ) (_ : x = 0) => 3 * (x ^ 2 * y) + (1 - y)))
  logInfo "a hypothesis about an atom leaves the display unchanged"

/-- info: the caller's denotation stays folded unless it is supplied -/
#guard_msgs in
run_elab do
  checkDisplay (extra := #[]) (clean := false)
    (← `(fun (x : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.leaf x) 1) (denote [([1], (2 : Int))])))
    (← `(fun (x : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.leaf x) 1) (denote [([1], (2 : Int))])))
  logInfo "the caller's denotation stays folded unless it is supplied"

/-- info: residue coefficients modulo 5 and 7 display as signed representatives -/
#guard_msgs in
run_elab do
  -- Modulo 5: 4 ↦ -1 and 3 ↦ -2 (since 5 < 2c), while 2 ↦ 2.
  checkDisplay
    (← `(fun (x y : ZMod 5) => HexMvPolyTheory.eval₂MathlibHom
      (HexReflectTheory.residueHom 5 (ZMod 5))
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.leaf y)) 2)
      (denote [([1, 1], ZMod64.ofNat 5 4), ([1, 0], ZMod64.ofNat 5 3),
        ([0, 0], ZMod64.ofNat 5 2)])))
    (← `(fun (x y : ZMod 5) => 2 - 2 * x - x * y))
  -- Modulo 7: 3 ↦ 3 and 4 ↦ -3, on either side of 7 < 2c.
  checkDisplay
    (← `(fun (x : ZMod 7) => HexMvPolyTheory.eval₂MathlibHom
      (HexReflectTheory.residueHom 7 (ZMod 7))
      (Hex.Reflect.ctxValuation (.leaf x) 1)
      (denote [([2], ZMod64.ofNat 7 3), ([0], ZMod64.ofNat 7 4)])))
    (← `(fun (x : ZMod 7) => 3 * x ^ 2 - 3))
  logInfo "residue coefficients modulo 5 and 7 display as signed representatives"

/-! # `closedNormNum` -/

/-- info: closed numeral conditions are proved -/
#guard_msgs in
run_elab do
  checkClosed (← `((1 : ℚ) ≠ 0)) true (viaOne := true)
  checkClosed (← `((2 : ℚ) + 3 = 5)) true
  checkClosed (← `((2 : ℚ) * 3 ≠ 7)) true
  checkClosed (← `((12 : ℤ) - 20 = -8)) true
  logInfo "closed numeral conditions are proved"

/-- info: type and instance parameters keep a condition closed -/
#guard_msgs in
run_elab do
  -- `1 ≠ 0` needs only nontriviality, through the shortcut.
  checkClosed (← `(fun (F : Type) [Field F] => (1 : F) ≠ 0)) true (viaOne := true)
  -- `2 ≠ 0` fails in characteristic two, so it needs `CharZero`.
  checkClosed (← `(fun (F : Type) [Field F] => (2 : F) ≠ 0)) false
  checkClosed (← `(fun (F : Type) [Field F] [CharZero F] => (2 : F) ≠ 0)) true
  logInfo "type and instance parameters keep a condition closed"

/-- info: value variables, metavariables and false conditions give no proof -/
#guard_msgs in
run_elab do
  checkClosed (← `(fun (x : ℚ) => x + 0 = x)) false
  -- A value variable in scope but absent from the condition does not matter.
  checkClosed (← `(fun (_ : ℚ) => (3 : ℚ) ≠ 0)) true
  checkClosed (← `((2 : ℚ) = 3)) false
  let m ← mkFreshExprMVar (mkConst ``Rat)
  let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Rat, mkRawNatLit 1, none]
  if (← HexReflectTheory.closedNormNum (← mkEq m one)).isSome then
    throwError "unexpected proof with a metavariable"
  logInfo "value variables, metavariables and false conditions give no proof"

end Hex.ReflectDisplayConformance
