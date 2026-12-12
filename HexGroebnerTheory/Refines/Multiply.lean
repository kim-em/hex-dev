/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Multiply.Multiple
public import HexGroebnerTheory.Refines.Multiply.Run
public import HexGroebnerTheory.Refines.Multiply.Cache
public import HexGroebnerTheory.Refines.Multiply.Subtract

/-! Monomial multiples and differences of packed polynomials.

* `Multiply.Multiple`: the monomial-multiple relation, its canonicity,
  denotation and uniqueness.
* `Multiply.multiply_spec`: `Polynomial.multiply` on canonical input.
* `Cache.multiply_spec`: `ReducerCache.multiply`, under the cache invariant
  `Cache.Valid`.
* `Subtract.subtract_spec`: `Polynomial.subtract` on canonical input. -/
