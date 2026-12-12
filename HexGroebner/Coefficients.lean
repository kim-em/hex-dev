/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.KernelResidue
public import HexGroebner.Digits

@[expose] public section

/-! Natural-number coefficient codes for certificate polynomials.

Certificates store every coefficient as a natural code below the field size.
A `Coefficients` dictionary supplies the code arithmetic used by replay. The
prime field `ZMod p` uses ordinary residues; finite extensions use the
canonical encodings of their field adapters. The dictionary carries no laws:
`HexGroebnerTheory` proves soundness for every dictionary that presents a field
through an injective, operation-preserving encoding. -/

namespace Hex.Groebner

open Hex.MvPoly.Kernel

/-- Code arithmetic for a finite coefficient field. Codes are the naturals
below `size`; every operation must return a code. Prime residues are a
separate constructor so that compiled replay calls the residue arithmetic
directly rather than through closures. -/
inductive Coefficients where
  /-- Ordinary residues modulo `p`, matching `Hex.MvPoly.Kernel.addMod` and its
  companions definitionally. -/
  | prime (p : Nat)
  /-- Code arithmetic given by its size, sum, product and additive inverse. -/
  | ops (size : Nat) (add : Nat → Nat → Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat)
  /-- Codes below `p^k` added digitwise modulo `p` (`digitAdd`), with the given
  product and additive inverse. The sum is the group `(ℤ/p)^k` whatever the
  product, so compiled replay may accumulate sums in any order. -/
  | digits (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat)

namespace Coefficients

/-- Number of field elements, and the exclusive bound on codes. -/
@[inline] def size : Coefficients → Nat
  | prime p => p
  | ops size .. => size
  | digits p k .. => p ^ k

/-- Code of the sum. -/
@[inline] def add : Coefficients → Nat → Nat → Nat
  | prime p, a, b => residueAdd p a b
  | ops _ add _ _, a, b => add a b
  | digits p k _ _, a, b => digitAdd p k a b

/-- Code of the product. -/
@[inline] def mul : Coefficients → Nat → Nat → Nat
  | prime p, a, b => residueMul p a b
  | ops _ _ mul _, a, b => mul a b
  | digits _ _ mul _, a, b => mul a b

/-- Code of the additive inverse. -/
@[inline] def neg : Coefficients → Nat → Nat
  | prime p, a => residueNeg p a
  | ops _ _ _ neg, a => neg a
  | digits _ _ _ neg, a => neg a

variable (C : Coefficients)

/-- Merge canonical code lists, combining colliding coefficients. -/
def addPoly (a b : PolyList Nat) : PolyList Nat :=
  letI : Add Nat := ⟨fun a b => C.add a b⟩
  Hex.MvPoly.Kernel.add a b

/-- Multiply code lists by translated rows and balanced merges. -/
def mulPoly (a b : PolyList Nat) : PolyList Nat :=
  letI : Add Nat := ⟨fun a b => C.add a b⟩
  letI : Mul Nat := ⟨fun a b => C.mul a b⟩
  Hex.MvPoly.Kernel.mul a b

/-- Negate every coefficient, dropping zero results. -/
def negPoly (a : PolyList Nat) : PolyList Nat :=
  mapCoeffs (fun x => C.neg x) a

/-- Multiply every coefficient by the code `c`, dropping zero results. -/
def smulPoly (c : Nat) (a : PolyList Nat) : PolyList Nat :=
  mapCoeffs (fun x => C.mul c x) a

/-- Subtraction through addition of the negation. -/
def subPoly (a b : PolyList Nat) : PolyList Nat :=
  C.addPoly a (C.negPoly b)

/-- Canonical exponents, nonzero coefficients and codes below the field size. -/
def Canonical (n : Nat) (a : PolyList Nat) : Prop :=
  Hex.MvPoly.Kernel.Canonical n a ∧ ∀ t ∈ a, t.2 < C.size

/-- Check canonical form and the code bound on untrusted certificate data. -/
def isCanonical (n : Nat) (a : PolyList Nat) : Bool :=
  Hex.MvPoly.Kernel.isCanonical n a && a.all (fun t => Nat.blt t.2 C.size)

/-- The Boolean check decides canonical code form. -/
theorem isCanonical_iff {n : Nat} {a : PolyList Nat} :
    C.isCanonical n a = true ↔ C.Canonical n a := by
  simp [isCanonical, Canonical, Hex.MvPoly.Kernel.isCanonical_iff, List.all_eq_true, Nat.blt_eq]

/-- The identity polynomial, written with code `1`. -/
def onePoly (n : Nat) : PolyList Nat :=
  if Nat.blt 1 C.size then [(zeroExp n, 1)] else []

@[simp] theorem prime_size (p : Nat) : (prime p).size = p := rfl

theorem addPoly_prime (p : Nat) : (prime p).addPoly = addMod p := rfl
theorem mulPoly_prime (p : Nat) : (prime p).mulPoly = mulMod p := rfl
theorem negPoly_prime (p : Nat) : (prime p).negPoly = negMod p := rfl
theorem smulPoly_prime (p : Nat) : (prime p).smulPoly = smulMod p := rfl
theorem subPoly_prime (p : Nat) : (prime p).subPoly = subMod p := rfl
theorem isCanonical_prime (p : Nat) : (prime p).isCanonical = isCanonicalMod p := rfl
theorem Canonical_prime (p : Nat) : (prime p).Canonical = CanonicalMod p := rfl

end Coefficients
end Hex.Groebner
