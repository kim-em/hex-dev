/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.Irreducible
public import HexBerlekampZassenhausTheory.FactorTransport
public import HexMvPoly.Eval

@[expose] public section

/-!
Result types and assembly theorems for the multivariate `factor_poly` and
`irreducibility` tactics.

Every emitted proof has the same shape: one kernel replay of `checkComplete`
(or `checkIrred`) on literal certificate data, one replay of the univariate
certificate cover for the obligations that data leaves, and representation
lemmas. The theorems below turn those Boolean replays into the stated
results; nothing here searches.

* `MvFactored f` is the answer for a direct `MvPoly n Int cmp` input.
* `Factored P` is the answer for an `MvPolynomial (Fin n) ℤ` input.
* `FactoredExpr subject` is the answer for an expression in an arbitrary
  commutative ring, reified over an atom table. It exposes only *formal*
  irreducibility: evaluating the atoms is a ring homomorphism, not an
  equivalence, and it need not preserve irreducibility (`1 + X 0` is
  formally irreducible, but its value at `X 0 = 0` is the unit `1`).
-/

namespace HexMvFactorTheory

open Hex
open Hex.MvFactor
open MvPolynomial

/-! # Obligations discharged by a univariate certificate cover -/

section Obligations

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

/-- Every univariate obligation of a complete certificate, in order. -/
def obligationList (K : Complete n cmp) : List ZPoly :=
  (K.decomp.factors.zip K.certs).flatMap fun x => obligations x.1.factor x.2

/-- Free-layer irreducibility of a univariate integer polynomial is
Mathlib-free irreducibility in the sense of hex-mv-hensel. -/
theorem irred_of_zpoly {F : ZPoly} (h : Hex.ZPoly.Irreducible F) :
    MvHensel.Irred F :=
  (HexMvHenselTheory.irred_iff_zpoly F).mpr
    ((Hex.ZPoly.Irreducible_iff_polynomialIrreducible F).mp h)

/-- A complete certificate whose obligations are covered by univariate
irreducibility certificates proves the factorization. -/
theorem isFactorizationOf_of_cover {f : MvPoly n Int cmp} {K : Complete n cmp}
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (h : checkComplete f K = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover (obligationList K)
      certified multiPrime = true) :
    IsFactorizationOf f K.decomp :=
  checkComplete_sound h fun x hx F hF => irred_of_zpoly
    (HexBerlekampZassenhausTheory.irreducible_of_checkMultiPrimeCover _ _ _ hcover F
      (List.mem_flatMap.mpr ⟨x, hx, hF⟩))

/-- A single irreducibility certificate whose obligations are covered by
univariate certificates proves Mathlib-free irreducibility. -/
theorem irred_of_cover {g : MvPoly n Int cmp} {c : IrredCert n cmp}
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (h : checkIrred g c = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover (obligations g c)
      certified multiPrime = true) :
    MvHensel.Irred g :=
  checkIrred_sound h fun F hF => irred_of_zpoly
    (HexBerlekampZassenhausTheory.irreducible_of_checkMultiPrimeCover _ _ _ hcover F hF)

/-- The decomposition with integer content `c` and the listed factor powers. -/
@[reducible] def decompOf (c : Int) (fs : List (MvPoly n Int cmp × Nat)) :
    Decomp n cmp :=
  ⟨c, fs.map fun x => ⟨x.1, x.2⟩⟩

private theorem foldl_eq (a : MvPoly n Int cmp) (l : List (MvPoly n Int cmp × Nat)) :
    HexMvPolyTheory.equiv (R := Int) (cmp := cmp)
        ((l.map fun x => (⟨x.1, x.2⟩ : Factor n cmp)).foldl
          (fun acc x => acc * x.factor ^ x.multiplicity) a) =
      HexMvPolyTheory.equiv (R := Int) (cmp := cmp)
        (a * (l.map fun x => x.1 ^ x.2).prod) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.foldl_cons, ih, List.map_cons, List.prod_cons,
        map_mul, map_mul, map_mul, map_mul, mul_assoc]

/-- The product of `decompOf c fs` is the content times the factor powers. -/
theorem product_decompOf (c : Int) (fs : List (MvPoly n Int cmp × Nat)) :
    (decompOf c fs).product = MvPoly.C c * (fs.map fun x => x.1 ^ x.2).prod :=
  (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective (foldl_eq _ fs)

end Obligations

/-! # Direct `MvPoly` results -/

section Direct

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

/-- A certified factorization of an executable multivariate integer
polynomial: an integer scalar, factors with multiplicities, the product
identity, and Mathlib-free irreducibility of every factor. -/
structure MvFactored (f : MvPoly n Int cmp) where
  /-- The integer content (zero exactly for the zero polynomial). -/
  scalar : Int
  /-- The normalized irreducible factors with their multiplicities. -/
  factors : List (MvPoly n Int cmp × Nat)
  /-- The scalar times the factor powers reconstructs `f`. -/
  factors_mul : MvPoly.C scalar * (factors.map fun x => x.1 ^ x.2).prod = f
  /-- Every listed factor is irreducible. -/
  factors_irred : ∀ x ∈ factors, MvHensel.Irred x.1

/-- Assemble `MvFactored` from a complete-certificate replay and a
univariate cover of its obligations. -/
def MvFactored.ofCheck (f : MvPoly n Int cmp) (c : Int)
    (fs : List (MvPoly n Int cmp × Nat)) (certs : List (IrredCert n cmp))
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (h : checkComplete f ⟨decompOf c fs, certs⟩ = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover
      (obligationList (⟨decompOf c fs, certs⟩ : Complete n cmp))
      certified multiPrime = true) : MvFactored f :=
  have hf := isFactorizationOf_of_cover certified multiPrime h hcover
  { scalar := c
    factors := fs
    factors_mul := (product_decompOf c fs).symm.trans hf.2.1.1
    factors_irred := fun x hx => hf.2.2.1 ⟨x.1, x.2⟩ (List.mem_map_of_mem hx) }

/-- The zero polynomial has scalar `0` and no factors. -/
def MvFactored.ofZero (f : MvPoly n Int cmp) (h : (f == 0) = true) : MvFactored f where
  scalar := 0
  factors := []
  factors_mul := by
    rw [eq_of_beq h, List.map_nil, List.prod_nil]
    apply (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective
    simp [HexMvPolyTheory.equiv_apply]
  factors_irred := by simp

end Direct

/-! # `MvPolynomial (Fin n) ℤ` results -/

section Mathlib

variable {n : Nat}

/-- A certified factorization of a Mathlib multivariate integer polynomial:
an integer scalar, factors with multiplicities, the product identity, and
Mathlib irreducibility of every factor. -/
structure Factored (P : MvPolynomial (Fin n) ℤ) where
  /-- The integer content (zero exactly for the zero polynomial). -/
  scalar : ℤ
  /-- The irreducible factors with their multiplicities. -/
  factors : List (MvPolynomial (Fin n) ℤ × ℕ)
  /-- The scalar times the factor powers reconstructs `P`. -/
  factors_mul : MvPolynomial.C scalar * (factors.map fun x => x.1 ^ x.2).prod = P
  /-- Every listed factor is irreducible. -/
  factors_irred : ∀ x ∈ factors, Irreducible x.1

variable {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

local notation "e" => HexMvPolyTheory.toMvPolynomial (R := Int) (cmp := cmp)

/-- Transport of a factor list, assembled one entry at a time from the
parser's per-factor translation proofs. -/
theorem map_cons {q : MvPoly n Int cmp} {Q : MvPolynomial (Fin n) ℤ} {k : Nat}
    {fs : List (MvPoly n Int cmp × Nat)} {Fs : List (MvPolynomial (Fin n) ℤ × ℕ)}
    (hq : e q = Q) (hfs : fs.map (fun x => (e x.1, x.2)) = Fs) :
    ((q, k) :: fs).map (fun x => (e x.1, x.2)) = (Q, k) :: Fs := by
  rw [List.map_cons, hq, hfs]

/-- The empty factor list transports to itself. -/
theorem map_nil :
    ([] : List (MvPoly n Int cmp × Nat)).map (fun x => (e x.1, x.2)) = [] := rfl

/-- Assemble `Factored` from a complete-certificate replay on the parsed
input, a univariate cover of its obligations, and the translation of the
parsed input and of every factor. -/
def Factored.ofCheck (P : MvPolynomial (Fin n) ℤ) (f : MvPoly n Int cmp)
    (hP : e f = P) (c : Int)
    (fs : List (MvPoly n Int cmp × Nat)) (Fs : List (MvPolynomial (Fin n) ℤ × ℕ))
    (hFs : fs.map (fun x => (e x.1, x.2)) = Fs) (certs : List (IrredCert n cmp))
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (h : checkComplete f ⟨decompOf c fs, certs⟩ = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover
      (obligationList (⟨decompOf c fs, certs⟩ : Complete n cmp))
      certified multiPrime = true) : Factored P :=
  have hf := isFactorizationOf_of_cover certified multiPrime h hcover
  { scalar := c
    factors := Fs
    factors_mul := by
      rw [← hFs, ← hP, ← hf.2.1.1, product_decompOf, List.map_map]
      rw [← HexMvPolyTheory.equiv_apply, map_mul, map_list_prod, List.map_map]
      simp only [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.toMvPolynomial_C,
        Function.comp_def, map_pow]
    factors_irred := by
      rw [← hFs]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := (HexMvHenselTheory.irred_iff y.1).mp
        (hf.2.2.1 ⟨y.1, y.2⟩ (List.mem_map_of_mem hy))
      rwa [HexMvPolyTheory.equiv_apply] at this }

/-- The zero polynomial has scalar `0` and no factors. -/
def Factored.ofZero (P : MvPolynomial (Fin n) ℤ) (f : MvPoly n Int cmp)
    (hP : e f = P) (h : (f == 0) = true) : Factored P where
  scalar := 0
  factors := []
  factors_mul := by
    rw [← hP, eq_of_beq h]
    simp
  factors_irred := by simp

/-- Mathlib irreducibility from a replayed certificate on the parsed input
and a univariate cover of its obligations. -/
theorem irreducible_of_cover (P : MvPolynomial (Fin n) ℤ) {g : MvPoly n Int cmp}
    (hP : e g = P) {c : IrredCert n cmp}
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (h : checkIrred g c = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover (obligations g c)
      certified multiPrime = true) :
    Irreducible P := by
  rw [← hP, ← HexMvPolyTheory.equiv_apply]
  exact (HexMvHenselTheory.irred_iff g).mp (irred_of_cover certified multiPrime h hcover)

end Mathlib

/-! # Expressions over an atom table -/

universe u

/-- A certified *formal* factorization of a ring expression. The expression
is reified to `input` over the atom table `atoms`; `decomp` is a checked
factorization of `input` into irreducible integer polynomials, and its
denotation multiplies to `subject`. Irreducibility is formal: it is a
statement about the polynomials, not about their values in `R`. -/
structure FactoredExpr {R : Type u} [CommRing R] (subject : R) where
  /-- The number of atoms. -/
  n : Nat
  /-- The atom table: maximal subexpressions not recognized as ring
  operations, in first-occurrence order. -/
  atoms : Fin n → R
  /-- The reified input polynomial. -/
  input : MvPoly n Int Mono.grevlex
  /-- The checked factorization of `input`. -/
  decomp : MvFactor.Decomp n Mono.grevlex
  /-- The input denotes the subject. -/
  reified : MvPoly.eval₂ (fun z : ℤ => (z : R)) atoms input = subject
  /-- The factorization multiplies to the input. -/
  formal_mul : decomp.product = input
  /-- The denoted factors multiply to the subject. -/
  factors_mul : MvPoly.eval₂ (fun z : ℤ => (z : R)) atoms decomp.product = subject
  /-- Every factor is irreducible as an integer polynomial. -/
  factors_irred : ∀ q ∈ decomp.factors, MvHensel.Irred q.factor

namespace FactoredExpr

variable {R : Type u} [CommRing R]

/-- Assemble a `FactoredExpr` from the reification proof, a replay of the
complete certificate on the reified input, and a univariate cover of its
obligations. -/
def ofCheck (subject : R) (n : Nat) (atoms : Fin n → R)
    (input : MvPoly n Int Mono.grevlex) (decomp : MvFactor.Decomp n Mono.grevlex)
    (certs : List (IrredCert n Mono.grevlex))
    (certified : List (ZPoly × Hex.ZPoly.IrredWitness))
    (multiPrime : List (ZPoly × Hex.ZPolyIrreducibilityCertificate))
    (reified : MvPoly.eval₂ (fun z : ℤ => (z : R)) atoms input = subject)
    (h : checkComplete input ⟨decomp, certs⟩ = true)
    (hcover : HexBerlekampZassenhausTheory.checkMultiPrimeCover
      (obligationList (⟨decomp, certs⟩ : Complete n Mono.grevlex))
      certified multiPrime = true) : FactoredExpr subject :=
  have hf := isFactorizationOf_of_cover certified multiPrime h hcover
  { n, atoms, input, decomp, reified
    formal_mul := hf.2.1.1
    factors_mul := hf.2.1.1 ▸ reified
    factors_irred := hf.2.2.1 }

/-- A subject reified to the zero polynomial has content `0` and no
factors. -/
def ofZero (subject : R) (n : Nat) (atoms : Fin n → R)
    (input : MvPoly n Int Mono.grevlex)
    (reified : MvPoly.eval₂ (fun z : ℤ => (z : R)) atoms input = subject)
    (h : (input == 0) = true) : FactoredExpr subject :=
  have hp : (⟨0, []⟩ : MvFactor.Decomp n Mono.grevlex).product = input :=
    (eq_of_beq h).symm ▸ rfl
  { n, atoms, input, decomp := ⟨0, []⟩, reified
    formal_mul := hp
    factors_mul := hp ▸ reified
    factors_irred := by simp }

end FactoredExpr

end HexMvFactorTheory
