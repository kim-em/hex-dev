/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Ambient
public import Mathlib.RingTheory.Algebraic.Integral

public section

/-!
# Algebraicity of infinitesimal ambient closures over the mapped base

If a coefficient field `R` is algebraic over `B`, then the ambient real closure of `R(δ)` is
algebraic over `B(δ)` through `Ambient.mappedHom`; this is `Ambient.mapped_algebraic`.
`Ambient.mappedNative_algebraic` and `Ambient.nativeHom_algebraic` restate it for the native
rational-function field dictionaries used by checked tower conversion. The proof transfers
algebraicity of rational function fields from Mathlib's `RatFunc` to `Hex.RationalFn`.
-/

namespace Hex.RealClosure

attribute [local instance] Polynomial.algebra
attribute [local instance 2000] Field.toGrindField
open scoped Hex.OrderedFn.Infinitesimal

/-- The `RatFunc B`-algebra structure on `RatFunc R` obtained by `RatFunc.liftAlgebra`, using that
`algebraMap B R` is injective. -/
private noncomputable abbrev ratFuncAlgebra (B R : Type*) [Field B] [Field R]
    [Algebra B R] : Algebra (RatFunc B) (RatFunc R) := by
  letI : FaithfulSMul B R :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (RingHom.injective (algebraMap B R))
  exact RatFunc.liftAlgebra B (RatFunc R)

/-- If `R` is algebraic over `B`, then `RatFunc R` is algebraic over `RatFunc B` with the algebra
structure `ratFuncAlgebra B R`. -/
private theorem ratFunc_algebraic (B R : Type*) [Field B] [Field R]
    [Algebra B R] [Algebra.IsAlgebraic B R] :
    letI : Algebra (RatFunc B) (RatFunc R) := ratFuncAlgebra B R
    Algebra.IsAlgebraic (RatFunc B) (RatFunc R) := by
  let : FaithfulSMul B R :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (RingHom.injective (algebraMap B R))
  let : Algebra (RatFunc B) (RatFunc R) := ratFuncAlgebra B R
  let : IsScalarTower (Polynomial B) (RatFunc B) (RatFunc R) :=
    RatFunc.isScalarTower_liftAlgebra B (RatFunc R)
  have hfrac : Algebra.IsAlgebraic (Polynomial R) (RatFunc R) :=
    (IsFractionRing.comap_isAlgebraic_iff
      (A := Polynomial R) (K := RatFunc R) (C := RatFunc R)).mpr inferInstance
  let : Algebra.IsAlgebraic (Polynomial R) (RatFunc R) := hfrac
  have hpoly : Algebra.IsAlgebraic (Polynomial B) (Polynomial R) := inferInstance
  let : Algebra.IsAlgebraic (Polynomial B) (Polynomial R) := hpoly
  have h : Algebra.IsAlgebraic (Polynomial B) (RatFunc R) :=
    Algebra.IsAlgebraic.trans (Polynomial B) (Polynomial R) (RatFunc R)
  exact (IsFractionRing.comap_isAlgebraic_iff
    (A := Polynomial B) (K := RatFunc B) (C := RatFunc R)).mp h

/-- The algebra map of `ratFuncAlgebra B R` is the map of rational functions induced by mapping
polynomial coefficients along `algebraMap B R`. -/
private theorem ratFuncAlgebra_eq_map (B R : Type*) [Field B] [Field R]
    [Algebra B R] :
    letI : Algebra (RatFunc B) (RatFunc R) := ratFuncAlgebra B R
    algebraMap (RatFunc B) (RatFunc R) =
      RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap B R))
        (HexRationalFnTheory.map_nonzero (algebraMap B R)) := by
  let : Algebra (RatFunc B) (RatFunc R) := ratFuncAlgebra B R
  let : FaithfulSMul B R :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (RingHom.injective (algebraMap B R))
  let : IsScalarTower (Polynomial B) (RatFunc B) (RatFunc R) :=
    RatFunc.isScalarTower_liftAlgebra B (RatFunc R)
  apply IsFractionRing.ringHom_ext (A := Polynomial B)
  intro p
  rw [← IsScalarTower.algebraMap_apply (Polynomial B) (RatFunc B) (RatFunc R) p]
  change (algebraMap (Polynomial R) (RatFunc R))
    (Polynomial.map (algebraMap B R) p) = _
  simpa only [RatFunc.coe_mapRingHom_eq_coe_map, map_one, div_one,
    Polynomial.coe_mapRingHom] using
    (RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap B R))
      (HexRationalFnTheory.map_nonzero (algebraMap B R)) p 1).symm

/-- The `Hex.RationalFn B`-algebra structure on `Hex.RationalFn R` given by mapping coefficients
along `algebraMap B R`. -/
private abbrev hexAlgebra (B R : Type*) [Field B] [Field R]
    [DecidableEq B] [DecidableEq R] [Algebra B R] :
    Algebra (Hex.RationalFn B) (Hex.RationalFn R) :=
  RingHom.toAlgebra (HexRationalFnTheory.mapHom (algebraMap B R))

/-- If `R` is algebraic over `B`, then `Hex.RationalFn R` is algebraic over `Hex.RationalFn B` with
the algebra structure `hexAlgebra B R`, transferred from `ratFunc_algebraic`. -/
private theorem hex_algebraic (B R : Type*) [Field B] [Field R]
    [DecidableEq B] [DecidableEq R] [Algebra B R]
    [Algebra.IsAlgebraic B R] :
    letI : Algebra (Hex.RationalFn B) (Hex.RationalFn R) := hexAlgebra B R
    Algebra.IsAlgebraic (Hex.RationalFn B) (Hex.RationalFn R) := by
  let : Algebra (Hex.RationalFn B) (Hex.RationalFn R) := hexAlgebra B R
  let : Algebra (RatFunc B) (RatFunc R) := ratFuncAlgebra B R
  have h : RingHom.comp (algebraMap (RatFunc B) (RatFunc R))
        (HexRationalFnTheory.equiv (K := B)).toRingHom =
      RingHom.comp (HexRationalFnTheory.equiv (K := R)).toRingHom
        (algebraMap (Hex.RationalFn B) (Hex.RationalFn R)) := by
    ext q
    change (algebraMap (RatFunc B) (RatFunc R)) (HexRationalFnTheory.toRatFunc q) =
      HexRationalFnTheory.toRatFunc
        (HexRationalFnTheory.mapHom (algebraMap B R) q)
    rw [ratFuncAlgebra_eq_map B R, HexRationalFnTheory.toRatFunc_mapHom]
  have alg := ratFunc_algebraic B R
  exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq
    (HexRationalFnTheory.equiv (K := B))
    (HexRationalFnTheory.equiv (K := R)) h).mp alg

namespace Ambient

/-- If the old coefficient field is algebraic over the base, the enlarged
real closure is algebraic over the mapped infinitesimal base. -/
theorem mapped_algebraic (B R : Type*) [Field B] [Field R]
    [DecidableEq B] [DecidableEq R] [LinearOrder R] [IsStrictOrderedRing R]
    [Algebra B R] [Algebra.IsAlgebraic B R]
    (ambient : Ambient (Hex.RationalFn R)) :
    letI : Algebra (Hex.RationalFn B) ambient.Carrier :=
      (mappedHom (algebraMap B R) ambient).toAlgebra
    Algebra.IsAlgebraic (Hex.RationalFn B) ambient.Carrier := by
  let : Algebra (Hex.RationalFn B) (Hex.RationalFn R) := hexAlgebra B R
  let : Algebra (Hex.RationalFn R) ambient.Carrier := ambient.inclusion.toAlgebra
  let : Algebra (Hex.RationalFn B) ambient.Carrier :=
    (mappedHom (algebraMap B R) ambient).toAlgebra
  let : IsScalarTower (Hex.RationalFn B) (Hex.RationalFn R) ambient.Carrier :=
    IsScalarTower.of_algebraMap_eq
      (R := Hex.RationalFn B) (S := Hex.RationalFn R) (A := ambient.Carrier)
      (fun _ => rfl)
  let : Algebra.IsAlgebraic (Hex.RationalFn B) (Hex.RationalFn R) :=
    hex_algebraic B R
  let : Algebra.IsAlgebraic (Hex.RationalFn R) ambient.Carrier :=
    ⟨fun x => ambient.algebraic x⟩
  exact Algebra.IsAlgebraic.trans (Hex.RationalFn B) (Hex.RationalFn R) ambient.Carrier

set_option linter.overlappingInstances false in
/-- The algebraicity result uses the native coefficient and rational-function
field dictionaries passed to checked tower conversion. -/
theorem mappedNative_algebraic {B R : Type*} [Field B]
    [g : Lean.Grind.Field B] [DecidableEq B]
    [Field R] [DecidableEq R] [LinearOrder R] [IsStrictOrderedRing R]
    (compatible : Field.toGrindField (K := B) = g)
    (f : B →+* R)
    (halg : letI : Algebra B R := f.toAlgebra; Algebra.IsAlgebraic B R)
    (ambient : Ambient (Hex.RationalFn R)) :
    letI : Field (@Hex.RationalFn B g inferInstance) := HexPolyTheory.fieldOfGrind
    letI : Algebra (@Hex.RationalFn B g inferInstance) ambient.Carrier :=
      (mappedNativeHom compatible f ambient).toAlgebra
    Algebra.IsAlgebraic (@Hex.RationalFn B g inferInstance) ambient.Carrier := by
  subst g
  let : Algebra B R := f.toAlgebra
  let : Algebra.IsAlgebraic B R := halg
  exact mapped_algebraic B R ambient

set_option linter.overlappingInstances false in
/-- The native cast of an algebraic ambient retains algebraicity over its
executable rational-function coefficient field. -/
theorem nativeHom_algebraic {L : Type*} [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] [DecidableEq L]
    [g : Lean.Grind.Field L]
    (compatible : Field.toGrindField (K := L) = g)
    (ambient : Ambient (@Hex.RationalFn L (Field.toGrindField (K := L)) inferInstance)) :
    letI : Field (@Hex.RationalFn L g inferInstance) := HexPolyTheory.fieldOfGrind
    letI : Algebra (@Hex.RationalFn L g inferInstance) ambient.Carrier :=
      (nativeHom compatible ambient).toAlgebra
    Algebra.IsAlgebraic (@Hex.RationalFn L g inferInstance) ambient.Carrier := by
  subst g
  let : Field (Hex.RationalFn L) := HexPolyTheory.fieldOfGrind
  let : Algebra (Hex.RationalFn L) ambient.Carrier :=
    (nativeHom rfl ambient).toAlgebra
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hr⟩ := ambient.algebraic x
  refine ⟨p, hp, ?_⟩
  change Polynomial.eval₂ (nativeHom rfl ambient) x p = 0
  have hmap : nativeHom rfl ambient = ambient.inclusion := by
    ext q
    simpa using nativeHom_apply rfl ambient q
  rw [hmap]
  exact hr

end Ambient

end Hex.RealClosure

/-- info: 'Hex.RealClosure.Ambient.mapped_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Ambient.mapped_algebraic

/-- info: 'Hex.RealClosure.Ambient.mappedNative_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Ambient.mappedNative_algebraic

/-- info: 'Hex.RealClosure.Ambient.nativeHom_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Ambient.nativeHom_algebraic
