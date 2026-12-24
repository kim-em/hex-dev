/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.SelectedSigns
public import HexSignDet.Reencode
public import HexSturm.Basic

public section

/-!
# Rational selected-root expressions

Rational selected-root expressions: unreduced polynomial expressions at a
checked selected root, with syntactic ring operations. `Expression.sign?` returns
the checked sign or the producer's `BuildError` diagnostic. Canonical-zero storage
is `Element` (`HexRealClosure/Element.lean`). -/
namespace Hex.RealClosure

/-- A checked descriptor tagged with a rational-base context version number.
The tag identifies the version only and carries no dependency graph. -/
abbrev Root (context : Nat) :=
  SignDet.Descriptor Rat Nat Sturm.orderSign context

/-- Validate untrusted root-selection input in its exact context. -/
@[expose] def Root.validate (context : Nat) (raw : SignDet.RawDescriptor Rat Nat) :
    Option (Root context) :=
  SignDet.Descriptor.validate Sturm.orderSign context raw

/-- A validated selected-root descriptor has a positive-degree head. -/
theorem Root.head_degree_pos {context : Nat} (d : Root context) :
    0 < d.raw.head.natDegree := by
  have hw := (SignDet.RawDescriptor.check_eq d.accepted).1
  simp only [SignDet.RawDescriptor.wellFormed, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  exact hw.1.1.1.1

/-- An old descriptor cannot be validated in a different context version. -/
theorem Root.validate_context {context : Nat} (raw : SignDet.RawDescriptor Rat Nat)
    (h : raw.context ≠ context) : Root.validate context raw = none := by
  unfold Root.validate
  cases hv : SignDet.Descriptor.validate Sturm.orderSign context raw with
  | none => rfl
  | some d =>
    have hb := (SignDet.Descriptor.validate_eq_some.mp hv)
    rw [SignDet.Descriptor.build_context h] at hb
    cases hb

/-- A checked conversion to a new rational-base version tag. Validation is
rerun with the new literal binding; the old descriptor remains unchanged.
Ownership of a full context and dependent objects is not supplied here. -/
structure Rebinding {context : Nat} (source : Root context) (version : Nat) where
  /-- The descriptor revalidated under the new version tag. -/
  target : Root version
  /-- `target` is the result of validating the source's raw descriptor with the new version tag. -/
  checked : Root.validate version { source.raw with context := version } = some target

/-- Revalidate root selection under a new context version. -/
@[expose] def Root.rebind? {context : Nat} (source : Root context) (version : Nat) :
    Option (Rebinding source version) :=
  match h : Root.validate version { source.raw with context := version } with
  | none => none
  | some target => some ⟨target, h⟩

/-- A polynomial expression at the selected root. Distinct expressions may
denote the same value; this type carries no field instance. -/
structure Expression {context : Nat} (d : Root context) where
  /-- The rational polynomial representing the expression at the selected root. -/
  polynomial : DensePoly Rat

namespace Expression

/-- The expression of a rational polynomial. -/
@[expose] def ofPoly {context : Nat} {d : Root context} (p : DensePoly Rat) : Expression d := ⟨p⟩
/-- The zero polynomial expression. -/
@[expose] def zero {context : Nat} {d : Root context} : Expression d := ⟨0⟩
/-- The constant polynomial expression `1`. -/
@[expose] def one {context : Nat} {d : Root context} : Expression d := ⟨1⟩
/-- The sum of the polynomials. -/
@[expose] def add {context : Nat} {d : Root context} (a b : Expression d) : Expression d :=
  ⟨a.polynomial + b.polynomial⟩
/-- The negated polynomial. -/
@[expose] def neg {context : Nat} {d : Root context} (a : Expression d) : Expression d :=
  ⟨-a.polynomial⟩
/-- The difference of the polynomials. -/
@[expose] def sub {context : Nat} {d : Root context} (a b : Expression d) : Expression d :=
  ⟨a.polynomial - b.polynomial⟩
/-- The product of the polynomials. -/
@[expose] def mul {context : Nat} {d : Root context} (a b : Expression d) : Expression d :=
  ⟨a.polynomial * b.polynomial⟩

/-- Return a checked sign or the producer's actual diagnostic. This does not
replace a missing total-success theorem by an arbitrary default sign. -/
@[expose] def sign? {context : Nat} {d : Root context} (a : Expression d) :
    Except SignDet.BuildError Int := do
  let signs ← d.buildSigns [a.polynomial]
  return signs.value

/-- Return the monic gcd and its cofactor for checked re-encoding. This
computation does not by itself prove that the selected root lies in the cofactor. -/
@[expose] def inverseFactor {context : Nat} {d : Root context}
    (a : Expression d) : DensePoly Rat × DensePoly Rat :=
  let g := DensePoly.monicize (DensePoly.gcd d.raw.head a.polynomial)
  (g, (DensePoly.divMod d.raw.head g).1)

/-- Scale the one-sided Bézout coefficient by its computed constant gcd. -/
@[expose] def inverseCandidate {context : Nat} {d : Root context}
    (a : Expression d) : Expression d :=
  let h := a.inverseFactor.2
  let eg := DensePoly.xgcdLeft a.polynomial h
  ⟨DensePoly.scale eg.gcd.leadingCoeff⁻¹ eg.left⟩

/-- Check the Bézout candidate at the selected root. The product query is a
runtime cross-check: the companion proves its sign is zero whenever both
producer calls succeed on a nonzero value. A producer failure remains an
error, distinct from a failed product check. -/
inductive InverseError where
  | build (error : SignDet.BuildError)
  | candidate
  deriving DecidableEq, Repr

/-- Return `none` only for a checked zero operand; report failure of either
sign construction or candidate verification explicitly. -/
@[expose] def inverse? {context : Nat} {d : Root context} (a : Expression d) :
    Except InverseError (Option (Expression d)) :=
  match a.sign? with
  | .error err => .error (.build err)
  | .ok sa =>
    if sa = 0 then .ok none
    else
      let candidate := a.inverseCandidate
      match (sub (mul a candidate) one).sign? with
      | .error err => .error (.build err)
      | .ok sc => if sc = 0 then .ok (some candidate) else .error .candidate

/-- The checked zero branch returns no inverse. -/
theorem inverse?_zero {context : Nat} {d : Root context} (a : Expression d)
    (h : a.sign? = .ok 0) : a.inverse? = .ok none := by
  simp [inverse?, h]

/-- Repack the same polynomial under checked selected-root re-encoding. -/
@[expose] def transport {context : Nat} {d : Root context} {head : DensePoly Rat}
    {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper) (a : Expression d) :
    Expression r.target := ⟨a.polynomial⟩

/-- Copy a stored rational polynomial through checked context rebinding. -/
@[expose] def rebind {context version : Nat} {d : Root context}
    (r : Rebinding d version) (a : Expression d) : Expression r.target :=
  ⟨a.polynomial⟩

end Expression

/-- A checked head change followed by checked context rebinding. -/
structure Refinement {context : Nat} (source : Root context)
    (head : DensePoly Rat) (lower upper : Endpoint Rat) (version : Nat) where
  /-- The checked re-encoding with defining polynomial `head` and open interval `(lower, upper)`,
  with joint evidence for the source root constraints. -/
  encoding : SignDet.Reencoding source head lower upper
  /-- The rebinding of the re-encoded descriptor to the new version tag. -/
  binding : Rebinding encoding.target version

/-- Check whether the cofactor selects the same root, then rebind its version.
`none` also covers an invalid target domain; producer failures are errors. -/
@[expose] def Expression.split? {context : Nat} {d : Root context}
    (a : Expression d) (version : Nat) (lower upper : Endpoint Rat) :
    Except SignDet.BuildError
      (Option (Refinement d a.inverseFactor.2 lower upper version)) :=
  match d.buildReencoding a.inverseFactor.2 lower upper with
  | .error err => .error err
  | .ok none => .ok none
  | .ok (some encoding) =>
    match Root.rebind? encoding.target version with
    | none => .ok none
    | some binding => .ok (some ⟨encoding, binding⟩)

/-- Transport a value through both checks of a rational refinement. -/
@[expose] def Expression.refine {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version) (a : Expression d) :
    Expression r.binding.target :=
  rebind r.binding (transport r.encoding a)

end Hex.RealClosure
