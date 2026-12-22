/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.ExtensionFixtures
import HexGroebner.Basis
import HexPrimality

/-!
Oracle: none (core).
Mode: always.
Covered operations: the prime adapter `Adapter.primeOf` for primes at and above
`2^31`, generic reduced bases, candidate certification, division and
membership over those primes, and complete certificate replay.
Covered properties: every fixture system is certified in every order, the
generic route agrees with the optimized prime route at `2^31 - 1`, codes and
inverses are residues, and the adapter installs the native residue kernel
exactly below `2^62`.
Covered edge cases: primes just above `2^31` and `2^32`, the Mersenne prime
`2^61 - 1`, the largest prime below `2^62` and the largest below `2^64`; codes
at the modulus, cross-prime replay and composite candidates rejected by the
checked primality decision.
-/

namespace Hex.Groebner.WidePrimeConformance

open ExtensionFixtures

/-- `2^31 + 11`, the least prime above `2^31`. -/
theorem prime31 : Hex.Nat.Prime 2147483659 := by primality
/-- `2^32 + 15`, the least prime above `2^32`. -/
theorem prime32 : Hex.Nat.Prime 4294967311 := by primality
/-- The Mersenne prime `2^61 - 1`. -/
theorem prime61 : Hex.Nat.Prime 2305843009213693951 := by primality
/-- `2^62 - 57`, the largest prime below `2^62`. -/
theorem prime62 : Hex.Nat.Prime 4611686018427387847 := by primality
/-- `2^64 - 59`, the largest prime below `2^64`. -/
theorem prime64 : Hex.Nat.Prime 18446744073709551557 := by primality

def fields : List Adapter := [
  Adapter.primeOf 2147483659 prime31, Adapter.primeOf 4294967311 prime32,
  Adapter.primeOf 2305843009213693951 prime61, Adapter.primeOf 4611686018427387847 prime62,
  Adapter.primeOf 18446744073709551557 prime64]

def basis? (F : Adapter) (n : Nat) (order : TermOrder) (g : Array Certificate.Polynomial) :
    Option (F.Basis n order g) :=
  match F.basisWith n order {} g with
  | .success b _ => some b
  | _ => none

-- Prime fields of degree one, with the native residue kernel below `2^62` and
-- the portable route from `2^62` on.
#guard fields.all fun F => F.degree == 1 && F.modulus == [0, 1] && F.arithmetic == .prime &&
  F.size == F.characteristic &&
  (match F.kernel with
    | some (.prime q) => q == F.characteristic && F.characteristic < 2 ^ 62
    | none => F.characteristic ≥ 2 ^ 62
    | _ => false)

-- Inverses are residues: `c * c⁻¹ = 1` for small, middle and top codes.
#guard fields.all fun F => [1, 2, 3, F.size / 2, F.size - 2, F.size - 1].all fun c =>
  F.coefficients.mul c (F.inv c) == 1

-- Every fixture system is certified in every order, monic with residue codes,
-- and its target's division by the basis is accepted.
#guard fields.all fun F => orders.all fun (_, order) => systems.all fun s =>
  let g := (s.generators.map (realize F)).toArray
  match basis? F s.variables order g with
  | none => false
  | some b =>
    b.polynomials.all (fun f => ((Certificate.leading order f).map (·.2 == 1)).getD false &&
      f.all fun t => t.2 < F.size) &&
    (F.divideWith s.variables order {} b (realize F s.target)).toBool &&
    (F.memberWith s.variables order {} b (realize F s.target)).toBool

/-- The Mersenne prime `2^31 - 1`, the top of the optimized range. -/
theorem primeMersenne31 : Hex.Nat.Prime 2147483647 := by primality

/-- The optimized-range field `2^31 - 1`, through both routes. -/
def mersenne31 : PrimeField := ⟨2147483647, primeMersenne31, by decide⟩

-- `Adapter.prime` is `Adapter.primeOf` at the field's modulus.
#guard (Adapter.prime mersenne31).identity ==
  (Adapter.primeOf 2147483647 mersenne31.prime).identity

-- At `2^31 - 1` the generic route returns the basis of the optimized prime route.
#guard orders.all fun (_, order) => systems.all fun s =>
  let F := Adapter.primeOf 2147483647 mersenne31.prime
  let g := (s.generators.map (realize F)).toArray
  match basis? F s.variables order g, Checked.basisWith ⟨mersenne31, s.variables, order⟩ {} g with
  | some b, .success c _ => b.polynomials == c.value.polynomials
  | _, _ => false

def twisted (F : Adapter) : Array Certificate.Polynomial :=
  ((systems.find? (·.name == "twisted")).map fun s => (s.generators.map (realize F)).toArray).getD #[]

-- A certificate over one prime does not replay over another.
#guard match fields with
  | F :: G :: _ => match basis? F 2 .grevlex (twisted F) with
    | some b => (F.setting 2 .grevlex).checkBasis (twisted F) b.polynomials b.certificate &&
        !(G.setting 2 .grevlex).checkBasis (twisted F) b.polynomials b.certificate
    | none => false
  | _ => false

-- The code `p` is not a residue.
#guard fields.all fun F => match F.basisWith 2 .grevlex {} #[[([1, 0], F.size)]] with
  | .invalid 0 => true
  | _ => false

-- Raw moduli are admitted through the checked primality decision: these five
-- are prime and their odd neighbours are composite.
#guard [2147483659, 4294967311, 2305843009213693951, 4611686018427387847,
  18446744073709551557].all fun p =>
    Hex.Nat.isPrime? p (Hex.Rand.ofSeed p) (Hex.Nat.defaultPrimeFuel p) matches .ok (true, _) &&
    Hex.Nat.isPrime? (p + 2) (Hex.Rand.ofSeed p) (Hex.Nat.defaultPrimeFuel p) matches .ok (false, _)

end Hex.Groebner.WidePrimeConformance
