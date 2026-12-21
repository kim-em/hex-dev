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
# HexReflectTheory conformance

HexReflectTheory's runtime surface is its residue coefficient provider and the
side-condition display. The provider is exercised through reflection in
`conformance/HexReflect/ResidueConformance.lean`; this module covers the
display operations.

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
* `closedNormNum` proves `1 ≠ 0` by `one_ne_zero` when `NeZero (1 : F)` is
  available, and other closed numeral conditions, equalities included, by
  `norm_num`; every returned proof is accepted by the kernel;
* `closedNormNum` returns no proof for a condition containing a metavariable,
  which it leaves unassigned, or a source value variable, even when the
  condition is definitionally `1 ≠ 0` or the variable's type is a class but it
  is not a local instance, or for one that `norm_num` does not prove.

**Covered edge cases:**

* the empty term list, displayed as `0`;
* a one-atom and a three-atom environment, including a large exponent;
* residue coefficients on both sides of the signed-representative boundary,
  and at the boundary `p = 2c`;
* natural residues read through `toResidues`, as the rank and
  determinantal-ideal frontends quote them;
* type and instance parameters in a closed condition, including `2 ≠ 0` in
  an abstract field with and without `CharZero`;
* a value variable in scope that the condition does not mention;
* a false closed condition.
-/

namespace Hex.ReflectDisplayConformance

open Lean Meta Elab Term Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

instance : ZMod64.Bounds 2 := ⟨by decide, by decide⟩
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
    ``HexReflectTheory.signedResidue, ``ZMod64.ofNat, ``MvPoly.Kernel.toResidues,
    ``MvPoly.Kernel.CoeffMap.map]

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

/-- Check the kernel-accepted equation of a display of `body`, abstracted over
the atoms `xs`. -/
meta def checkEquation (xs : Array Expr) (body : Expr) (r : Simp.Result) : MetaM Unit := do
    let proof ← r.getProof
    unless ← isDefEq (← inferType proof) (← mkEq body (← instantiateMVars r.expr)) do
      throwError "proof has the wrong type"
    kernelCheck xs proof

/-- Display the body of `source` (a function of the atoms) and require it to be
the body of `expected`, a function of the same atoms: reducibly defeq to it
and printed identically, so that the displayed syntax is the expected one. -/
meta def checkDisplay (source expected : Term) (extra : Array Name := #[``denote]) :
    TermElabM Unit := do
  let d ← elabClosed source
  let e ← elabClosed expected
  lambdaTelescope d fun xs body => do
    let r ← HexReflectTheory.displayPolynomial body extra
    let shown ← instantiateMVars r.expr
    let want := e.beta xs
    unless ← withReducible (isDefEq shown want) do
      throwError "display mismatch: {shown}, expected {want}"
    unless toString (← ppExpr shown) == toString (← ppExpr want) do
      throwError "display mismatch: {shown}, expected {want}"
    for c in quoted do
      if shown.containsConst (· == c) then throwError "{c} remains in {shown}"
    checkEquation xs body r

/-- Run `closedNormNum` on the body of `condition` and check whether it proves
it; `viaOne` says whether the proof is the `one_ne_zero` shortcut. -/
meta def checkClosed (condition : Term) (proves : Bool) (viaOne := false) :
    TermElabM Unit := do
  let c ← elabClosed condition
  lambdaTelescope c fun xs body => do
    match ← HexReflectTheory.closedNormNum body with
    | none => if proves then throwError "no proof of {body}"
    | some proof =>
      unless proves do throwError "unexpected proof of {body}"
      unless ← isDefEq (← inferType proof) body do throwError "proof has the wrong type"
      unless proof.isAppOf ``one_ne_zero == viaOne do
        throwError "wrong normalizer for {body}"
      kernelCheck xs proof

/-! # `displayPolynomial` -/

/-- info: integer display: two atoms, subtraction, unit coefficient and exponent;
a hypothesis about an atom leaves it unchanged -/
#guard_msgs in
run_elab do
  let source ← `(fun (x y : ℚ) => HexMvPolyTheory.eval₂MathlibHom (Int.castRingHom ℚ)
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.leaf y)) 2)
      (denote [([2, 1], (3 : Int)), ([0, 1], -1), ([0, 0], 1)]))
  checkDisplay source (← `(fun (x y : ℚ) => 3 * (x ^ 2 * y) + (1 - y)))
  -- The same display with `x = 0` in the local context.
  lambdaTelescope (← elabClosed source) fun xs body => do
    let plain ← HexReflectTheory.displayPolynomial body #[``denote]
    let zero ← mkAppOptM ``OfNat.ofNat #[Lean.mkConst ``Rat, mkRawNatLit 0, none]
    withLocalDeclD `h (← mkEq xs[0]! zero) fun h => do
      let r ← HexReflectTheory.displayPolynomial body #[``denote]
      unless (← instantiateMVars r.expr) == (← instantiateMVars plain.expr) do
        throwError "the hypothesis changed the display: {r.expr}"
      checkEquation (xs.push h) body r
  logInfo "integer display: two atoms, subtraction, unit coefficient and exponent;
a hypothesis about an atom leaves it unchanged"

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

/-- info: the caller's denotation stays folded unless it is supplied -/
#guard_msgs in
run_elab do
  let d ← elabClosed (← `(fun (x : ℚ) => HexMvPolyTheory.eval₂MathlibHom
    (Int.castRingHom ℚ) (Hex.Reflect.ctxValuation (.leaf x) 1) (denote [([1], (2 : Int))])))
  lambdaTelescope d fun xs body => do
    let r ← HexReflectTheory.displayPolynomial body
    let shown ← instantiateMVars r.expr
    unless shown.containsConst (· == ``denote) do
      throwError "the caller's denotation was unfolded: {shown}"
    checkEquation xs body r
  logInfo "the caller's denotation stays folded unless it is supplied"

/-- info: residue coefficients modulo 5, 7 and 2 display as signed representatives -/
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
  -- Modulo 2, at the boundary p = 2c: 1 ↦ 1.
  checkDisplay
    (← `(fun (x : ZMod 2) => HexMvPolyTheory.eval₂MathlibHom
      (HexReflectTheory.residueHom 2 (ZMod 2))
      (Hex.Reflect.ctxValuation (.leaf x) 1)
      (denote [([1], ZMod64.ofNat 2 1), ([0], ZMod64.ofNat 2 1)])))
    (← `(fun (x : ZMod 2) => x + 1))
  -- The frontends' path: natural residues read through `toResidues`, with
  -- every definition of that path supplied to unfold.
  checkDisplay (extra := #[``denote, ``MvPoly.Kernel.toResidues, ``MvPoly.Kernel.CoeffMap.map])
    (← `(fun (x y : ZMod 5) => HexMvPolyTheory.eval₂MathlibHom
      (HexReflectTheory.residueHom 5 (ZMod 5))
      (Hex.Reflect.ctxValuation (.branch 1 (.leaf x) (.leaf y)) 2)
      (denote (MvPoly.Kernel.toResidues 5 [([0, 2], 4), ([0, 0], 1)]))))
    (← `(fun (_ y : ZMod 5) => 1 - y ^ 2))
  logInfo "residue coefficients modulo 5, 7 and 2 display as signed representatives"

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
  let rat := Lean.mkConst ``Rat
  let zero ← mkAppOptM ``OfNat.ofNat #[rat, mkRawNatLit 0, none]
  let one ← mkAppOptM ``OfNat.ofNat #[rat, mkRawNatLit 1, none]
  -- `(fun _ => 1) x ≠ 0` mentions `x` but is definitionally `1 ≠ 0`.
  withLocalDeclD `x rat fun x => do
    let p ← mkAppM ``Ne #[mkApp (.lam `y rat one .default) x, zero]
    if (← HexReflectTheory.closedNormNum p).isSome then
      throwError "unexpected proof with a value variable"
  -- A value of class type that is not a local instance is a source value, and
  -- the same variable registered as a local instance is an instance parameter.
  let inh := mkApp (Lean.mkConst ``Inhabited [1]) (Lean.mkConst ``Nat)
  withLocalDeclD `x inh fun x => do
    let p ← mkAppM ``Ne #[mkApp (.lam `y inh one .default) x, zero]
    withTheReader Meta.Context
        (fun ctx => { ctx with localInstances := ctx.localInstances.filter (·.fvar != x) })
      do
        if (← HexReflectTheory.closedNormNum p).isSome then
          throwError "unexpected proof with an unregistered class-typed value"
    unless (← getLocalInstances).any (·.fvar == x) do
      throwError "the test value is not a local instance"
    let some proof ← HexReflectTheory.closedNormNum p
      | throwError "no proof with a registered instance parameter"
    unless ← isDefEq (← inferType proof) p do throwError "proof has the wrong type"
    kernelCheck #[x] proof
  checkClosed (← `(fun (x : ℚ) => x + 0 = x)) false
  -- A value variable in scope but absent from the condition does not matter.
  checkClosed (← `(fun (_ : ℚ) => (3 : ℚ) ≠ 0)) true
  checkClosed (← `((2 : ℚ) = 3)) false
  -- `?m ≠ 0` would unify with `1 ≠ 0`; the metavariable must stay unassigned.
  let m ← mkFreshExprMVar rat
  if (← HexReflectTheory.closedNormNum (← mkAppM ``Ne #[m, zero])).isSome then
    throwError "unexpected proof with a metavariable"
  if ← m.mvarId!.isAssigned then throwError "the metavariable was assigned"
  logInfo "value variables, metavariables and false conditions give no proof"

end Hex.ReflectDisplayConformance
