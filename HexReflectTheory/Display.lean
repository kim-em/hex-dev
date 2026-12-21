/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPolyTheory
public import HexReflect
public import HexReflectTheory.Residue
public meta import Lean
public meta import Mathlib.Tactic.NormNum

public section

/-!
Display and normalization of reflected side conditions, shared by the rank and
determinantal-ideal frontends. `displayPolynomial` rewrites a quoted polynomial's
evaluation into source-level syntax over the original atoms, with residue coefficients
shown as signed representatives. `closedNormNum` attempts closed numeral conditions,
equalities included, with a `one_ne_zero` shortcut and otherwise `norm_num`; it returns
`none` on metavariables, on source value variables, or when `norm_num` fails.
-/

namespace HexReflectTheory

open Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

universe u

variable {C : Type} [CommRing C] [DecidableEq C] [BEq C] [LawfulBEq C]
  {k : Nat} {F : Type u} [CommRing F]

/-- A monomial over `Fin k` read off its exponent list in order: missing
exponents contribute one and extra exponents are ignored. -/
theorem prod_pow_getD {M : Type*} [CommMonoid M] :
    ∀ {k : Nat} (v : Fin k → M) (es : List Nat),
      ∏ i : Fin k, v i ^ es.getD i.val 0 =
        (List.zipWith (fun x e => x ^ e) (List.ofFn v) es).prod
  | 0, _, es => by simp
  | k + 1, v, [] => by simp
  | k + 1, v, e :: es => by
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.zipWith_cons_cons, List.prod_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [prod_pow_getD (fun i => v i.succ) es]

/-- Evaluate one displayed term directly in the source atoms, consuming its
exponent list cell by cell. -/
theorem eval_cons (ι : C →+* F) (v : Fin k → F)
    (t : List Nat × C) (ts : MvPoly.Kernel.PolyList C) :
    HexMvPolyTheory.eval₂MathlibHom ι v (MvPoly.Kernel.denote (cmp := Mono.grevlex) (t :: ts)) =
      ι t.2 * (List.zipWith (fun x e => x ^ e) (List.ofFn v) t.1).prod +
        HexMvPolyTheory.eval₂MathlibHom ι v (MvPoly.Kernel.denote (cmp := Mono.grevlex) ts) := by
  rw [MvPoly.Kernel.denote, map_add, ← prod_pow_getD]
  congr 1
  change MvPolynomial.eval₂ ι v
    (HexMvPolyTheory.equiv (cmp := Mono.grevlex)
      (MvPoly.monomial (MvPoly.Kernel.mono k t.1) t.2)) = _
  rw [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_monomial,
    MvPolynomial.eval₂_monomial, Finsupp.prod_pow]
  simp only [HexMvPolyTheory.monoEquiv_apply, MvPoly.Kernel.get_mono]

/-- Evaluation of the empty term list. -/
theorem eval_nil (ι : C →+* F) (v : Fin k → F) :
    HexMvPolyTheory.eval₂MathlibHom ι v (MvPoly.Kernel.denote (cmp := Mono.grevlex) []) = 0 := map_zero _

/-- A signed representative used only for displaying a residue coefficient. -/
@[expose] def signedResidue (p c : Nat) : Int :=
  if p < c + c then (c : Int) - p else c

/-- Signed display preserves the interpretation in characteristic `p`. -/
theorem residue_signed (p : Nat) [Hex.ZMod64.Bounds p] {F : Type*}
    [CommRing F] [CharP F p] (c : Nat) :
    residueHom p F (Hex.ZMod64.ofNat p c) = (signedResidue p c : F) := by
  change residueHom p F (c : Hex.ZMod64 p) = _
  rw [map_natCast]
  unfold signedResidue
  split <;> simp

public meta section

open Lean Meta

/-- Simplify only the evaluation syntax when displaying a condition. No local
hypothesis or field-specific identity changes the polynomial denominator. -/
def displayPolynomial (d : Expr) (extraUnfold : Array Name := #[]) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for name in #[``residue_signed, ``eval_cons, ``eval_nil, ``List.ofFn_succ,
      ``List.ofFn_zero, ``List.zipWith_cons_cons, ``List.zipWith_nil_left,
      ``List.zipWith_nil_right, ``List.prod_cons, ``List.prod_nil, ``Int.cast_zero, ``Int.cast_one, ``Int.cast_neg,
      ``Int.cast_ofNat, ``one_mul, ``mul_one, ``zero_mul, ``mul_zero,
      ``zero_add, ``add_zero, ``pow_zero, ``pow_one,
      ``neg_add_eq_sub, ``map_intCast, ``map_natCast, ``map_zero, ``map_one, ``map_neg, ``neg_mul, ``neg_one_mul, ``Fin.val_zero, ``Fin.val_succ,
      ``Int.coe_castRingHom] do
    thms ← thms.addConst name
  for decl in extraUnfold do thms ← thms.addDeclToUnfold decl
  thms ← thms.addConst ``List.map_cons
  thms ← thms.addConst ``List.map_nil
  thms ← thms.addDeclToUnfold ``Hex.Reflect.ctxValuation
  thms ← thms.addDeclToUnfold ``Lean.RArray.get
  thms ← thms.addConst ``sub_eq_add_neg (inv := true)
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let methods := Simp.mkDefaultMethodsCore #[]
  let pre : Simp.Simproc := fun e => do
    if e.isAppOfArity ``signedResidue 2 then
      let args := e.getAppArgs
      if !e.hasFVar && !e.hasMVar then
        let some p ← (Meta.evalNat args[0]!).run | return .continue
        let some c ← (Meta.evalNat args[1]!).run | return .continue
        let value : Int := if p < c + c then (c : Int) - p else c
        return .visit { expr := toExpr value, proof? := some (← mkEqRefl e) }
    if !e.hasFVar && !e.hasMVar && e.getAppNumArgs == 2 &&
        (e.isAppOf ``Nat.ble || e.isAppOf ``Nat.blt || e.isAppOf ``Nat.beq) then
      let args := e.getAppArgs
      let some a ← (Meta.evalNat args[0]!).run | return .continue
      let some b ← (Meta.evalNat args[1]!).run | return .continue
      let value : Bool := if e.isAppOf ``Nat.ble then a ≤ b else if e.isAppOf ``Nat.blt then a < b else a == b
      return .visit { expr := toExpr value, proof? := some (← mkEqRefl e) }
    methods.pre e
  return (← Simp.mainCore d ctx {} { methods with pre }).1

/-- Normalize closed numeral conditions, allowing carrier and instance parameters. -/
def closedNormNum (p : Expr) : MetaM (Option Expr) := do
  if p.hasMVar then return none
  -- Type and instance parameters do not make a numeral condition symbolic.
  -- A source value variable still keeps the default normalizer out, even one
  -- of class type: an instance parameter is a registered local instance.
  let insts ← getLocalInstances
  for fvar in (collectFVars {} p).fvarIds do
    let type ← inferType (mkFVar fvar)
    unless (← whnf type).isSort || insts.any (·.fvar == mkFVar fvar) do return none
  -- `norm_num`'s simplification step knows this even without CharZero.
  -- Only the `1 ≠ 0` shortcut is specific to `Ne`; every other closed condition,
  -- equalities included, falls through to `norm_num`.
  try
    match_expr p with
    | Ne α _ _ =>
      let proof ← mkAppOptM ``one_ne_zero #[α, none, none, none]
      if ← isDefEq (← inferType proof) p then return some proof
    | _ => pure ()
  catch _ => pure ()
  try
    let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool p | return none
    return some proof
  catch _ => return none


end

end HexReflectTheory
