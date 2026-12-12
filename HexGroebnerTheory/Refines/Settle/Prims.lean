/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Loop
public import HexGroebnerTheory.Refines.Settle.Prims.Intern
public import HexGroebnerTheory.Refines.Settle.Prims.Search
public import HexGroebnerTheory.Refines.Settle.Prims.Combine
public import HexGroebnerTheory.Refines.Settle.Prims.Table
public import HexGroebnerTheory.Refines.Settle.Prims.Products
public import HexGroebnerTheory.Refines.Settle.Prims.Arith
public import HexGroebnerTheory.Refines.Settle.Prims.Sort
public import HexGroebnerTheory.Refines.Settle.Prims.Multiply
public import HexGroebnerTheory.Refines.Settle.Prims.Cache
public import HexGroebnerTheory.Refines.Settle.Prims.Subtract
public import HexGroebnerTheory.Refines.Settle.Prims.Normalize

/-! Stability (`Settle.Stable`) of the monomial-arena primitives of `Computation`.

* `Settle.Arena.intern_shift`, `Settle.Arena.combine_shift`: the arena
  operations started from work `W` return the outcome started from zero work,
  shifted by `W`, under any limits that fit their requirements; that outcome
  is a success or a hard representation failure.
* `Settle.Stable.intern`, `Settle.Stable.combine`: `Computation.intern` and
  `Computation.combine` are stable.
* `Settle.products_eq`, `Settle.Stable.products`: `Computation.products` is a
  loop of `Computation.combine`, and is stable.
* `Settle.Stable.inverse`, `Settle.Stable.scale`, `Settle.Stable.monic`: the
  coefficient operations are stable, with the results of `inverse_ok`,
  `scale_ok` and `monic_ok`.
* `Settle.Stable.sort`: `Computation.sort` is stable, with a permutation in
  non-increasing order as result.
* `Settle.Stable.multiply`, `Settle.Stable.cachedMultiply`,
  `Settle.Stable.subtract`, `Settle.Stable.normalize`: the polynomial
  operations are stable, with the contracts of `Multiply.multiply_spec`,
  `Cache.multiply_spec`, `Subtract.subtract_spec` and `normalize_ok`. -/

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.intern' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.intern

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.combine

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.products' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.products

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.inverse

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.scale

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.monic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.monic

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.sort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.sort

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.multiply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.multiply

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.cachedMultiply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.cachedMultiply

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.subtract

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HexGroebnerTheory.Refines.Settle.Stable.normalize
