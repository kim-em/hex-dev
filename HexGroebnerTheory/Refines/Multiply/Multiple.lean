/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.TableCombine
public import HexGroebnerTheory.Refines.Packed
import all HexGroebner.Runtime

@[expose] public section

/-! Monomial multiples of packed polynomials.

`Multiply.Multiple T n p u r` says that `r` is `p` multiplied by the arena
monomial `u`: the same coefficient bytes, one identifier per term, and each
identifier of `r` is the product of the matching identifier of `p` with `u`.
Both `Polynomial.multiply` and a reducer-cache hit produce such an `r`.

For a canonical `p`, a product is canonical (the term order is compatible with
multiplication, so the support stays strictly decreasing) and denotes
`monomial (mono T n u) 1 * ⟦p⟧` (`Multiple.canonical`, `Multiple.denote`). Over a
coherent table the product is unique as a packed polynomial (`Multiple.unique`),
since identifiers are hash-consed, and it survives table extension
(`Multiple.extend`, `Multiple.eq_of_extends`). -/

namespace HexGroebnerTheory.Refines.Multiply
open Hex.Groebner

/-- `r` is the monomial multiple of `p` by the arena identifier `u` over `T`:
`u` and the identifiers of `p` belong to `T`, `r` has the coefficient bytes of
`p` and a support of `p.size` identifiers of `T`, and the `i`th identifier is
the product of the `i`th identifier of `p` with `u`. -/
structure Multiple (T : MonomialTable) (n : Nat) (p : Hex.Groebner.Polynomial) (u : Nat)
    (r : Hex.Groebner.Polynomial) : Prop where
  multiplier : u < T.count
  base : ∀ i < p.size, p.monomial i < T.count
  coefficients : r.coefficients = p.coefficients
  support : r.support.size = 4 * p.size
  ids : ∀ i < p.size, r.monomial i < T.count
  vec : ∀ i < p.size,
    Refines.vec T n (r.monomial i) = combineVec .product (Refines.vec T n (p.monomial i)) (Refines.vec T n u)

variable {T : MonomialTable} {n : Nat} {p r : Hex.Groebner.Polynomial} {u : Nat}

theorem Multiple.size (h : Multiple T n p u r) : r.size = p.size := by
  simp only [Hex.Groebner.Polynomial.size, h.support]; omega

theorem Multiple.coefficient (h : Multiple T n p u r) (field : PrimeField) (i : Nat) :
    r.coefficient field i = p.coefficient field i := by
  simp only [Hex.Groebner.Polynomial.coefficient, h.coefficients]

/-- The Mathlib exponent of a product identifier is the sum of the exponents. -/
theorem mono_product {a b c : Nat}
    (h : Refines.vec T n c = combineVec .product (Refines.vec T n a) (Refines.vec T n b)) :
    mono T n c = mono T n a + mono T n b := by
  apply Finsupp.ext
  intro i
  simp only [mono, h, Finsupp.add_apply, HexMvPolyTheory.monoEquiv_apply]
  exact Table.getElem_combineVec _ _ _ _ i.isLt

theorem Multiple.mono (h : Multiple T n p u r) {i : Nat} (hi : i < p.size) :
    Refines.mono T n (r.monomial i) = Refines.mono T n (p.monomial i) + Refines.mono T n u :=
  mono_product (h.vec i hi)

/-- The product of a canonical polynomial by an arena monomial is canonical. -/
theorem Multiple.canonical {context : Context} (hp : Canonical context T p)
    (h : Multiple T context.variables p u r) : Canonical context T r where
  support := by rw [h.support, h.size]
  coefficients := by rw [h.coefficients, hp.coefficients, h.size]
  ids i hi := h.ids i (h.size ▸ hi)
  nonzero i hi := by rw [h.coefficient]; exact hp.nonzero i (h.size ▸ hi)
  residue i hi := by rw [h.coefficient]; exact hp.residue i (h.size ▸ hi)
  decreasing i j hij hj := by
    rw [h.size] at hj
    rw [h.mono hj, h.mono (by omega), map_add, map_add]
    exact add_lt_add_left (hp.decreasing i j hij hj) _

/-- The product of a polynomial by an arena monomial denotes the Mathlib
monomial multiple of its denotation. -/
theorem Multiple.denote {context : Context} (hT : T.arity = context.variables)
    (h : Multiple T context.variables p u r) :
    denotePoly context T r =
      MvPolynomial.monomial (Refines.mono T context.variables u) 1 * denotePoly context T p := by
  rw [denotePoly_eq_list context hT, denotePoly_eq_list context hT, ← List.sum_map_mul_left,
    h.size]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  simp only [MvPolynomial.monomial_mul_monomial, one_mul, h.coefficient, h.mono hi,
    add_comm]

/-- Two buffers of `k` packed `u32` words with equal words are equal. -/
theorem words_ext {d d' : ByteArray} {k : Nat} (hd : d.size = 4 * k) (hd' : d'.size = 4 * k)
    (h : ∀ i < k, Packed.read .u32 d i = Packed.read .u32 d' i) : d = d' := by
  apply ByteArray.ext
  apply Array.ext (hd.trans hd'.symm)
  intro j hj hj'
  have hjk : j / 4 < k := by have : j < d.size := hj; omega
  have e := congrArg UInt64.toNat (h (j / 4) hjk)
  simp only [Raw.toNat_read, Width.bytes, Native.read] at e
  have b0 := (d[j / 4 * 4]!).toNat_lt; have b1 := (d[j / 4 * 4 + 1]!).toNat_lt
  have b2 := (d[j / 4 * 4 + 1 + 1]!).toNat_lt; have b3 := (d[j / 4 * 4 + 1 + 1 + 1]!).toNat_lt
  have c0 := (d'[j / 4 * 4]!).toNat_lt; have c1 := (d'[j / 4 * 4 + 1]!).toNat_lt
  have c2 := (d'[j / 4 * 4 + 1 + 1]!).toNat_lt; have c3 := (d'[j / 4 * 4 + 1 + 1 + 1]!).toNat_lt
  have hb : d[j]! = d'[j]! := by
    apply UInt8.toNat_inj.mp
    rcases (by omega : j = j / 4 * 4 ∨ j = j / 4 * 4 + 1 ∨ j = j / 4 * 4 + 1 + 1 ∨
      j = j / 4 * 4 + 1 + 1 + 1) with hj4 | hj4 | hj4 | hj4 <;> rw [hj4] <;> omega
  have hs : j < d.size := hj
  have hs' : j < d'.size := hj'
  rw [getElem!_pos d j hs, getElem!_pos d' j hs'] at hb
  exact hb

/-- Over a coherent table the monomial multiple is unique: identifiers are
hash-consed, so two products of `p` by `u` are the same packed polynomial. -/
theorem Multiple.unique {r' : Hex.Groebner.Polynomial} (hT : Coherent T n)
    (h : Multiple T n p u r) (h' : Multiple T n p u r') : r = r' := by
  obtain ⟨rs, rc⟩ := r
  obtain ⟨rs', rc'⟩ := r'
  have hc : rc = rc' := h.coefficients.trans h'.coefficients.symm
  subst hc
  congr 1
  refine words_ext h.support h'.support fun i hi => UInt64.toNat_inj.mp ?_
  exact hT.injective _ (h.ids i hi) _ (h'.ids i hi) ((h.vec i hi).trans (h'.vec i hi).symm)

/-- A product stays a product when the table is extended. -/
theorem Multiple.extend {T' : MonomialTable} (hT : T.arity = n) (hx : Extends T T')
    (h : Multiple T n p u r) : Multiple T' n p u r where
  multiplier := Nat.lt_of_lt_of_le h.multiplier hx.count
  base i hi := Nat.lt_of_lt_of_le (h.base i hi) hx.count
  coefficients := h.coefficients
  support := h.support
  ids i hi := Nat.lt_of_lt_of_le (h.ids i hi) hx.count
  vec i hi := by
    rw [Table.Extends.vec hT hx (h.ids i hi), Table.Extends.vec hT hx (h.base i hi),
      Table.Extends.vec hT hx h.multiplier]
    exact h.vec i hi

/-- A multiple over a table equals every multiple over a coherent extension of
it: arena identifiers keep their exponents and are hash-consed. -/
theorem Multiple.eq_of_extends {T' : MonomialTable} {r' : Hex.Groebner.Polynomial}
    (hT : T.arity = n) (hx : Extends T T') (hc : Coherent T' n) (h : Multiple T n p u r)
    (h' : Multiple T' n p u r') : r = r' :=
  (h.extend hT hx).unique hc h'

/-- info: 'HexGroebnerTheory.Refines.Multiply.Multiple.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Multiple.denote

/-- info: 'HexGroebnerTheory.Refines.Multiply.Multiple.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Multiple.unique

end HexGroebnerTheory.Refines.Multiply
