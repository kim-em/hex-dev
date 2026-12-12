/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateContainment

@[expose] public section

/-! Compiled replay of shared derivations over digit codes.

`containment` is `checkContainment` with a native provider for
`Coefficients.digits` (`ffi/containment_digits.c`). The provider's Lean body,
`containmentDigitsAttemptPortable`, is the portable check on a range where
every exponent fits a machine word and every product the derivation forms is a
code; outside it the body is `none` and `containment` runs the portable check.
`containment_eq` states that the dispatch is the specification. -/

namespace Hex.Groebner.Certificate

/-- Every exponent is below `2^32`. -/
def replayFits (f : Polynomial) : Bool :=
  f.all fun t => t.1.all (· < 4294967296)

/-- Static part of the native range: `2 ≤ p < 2^32`, `p^k < 2^32`, at most 4096
variables, fewer than `2^31` nodes, and every exponent of the generators, the
targets and the multiplication factors below `2^32`. -/
def containmentDigitsFits (p k n : Nat) (generators targets : Array Polynomial)
    (certificate : Containment) : Bool :=
  2 ≤ p && p < 4294967296 && p ^ k < 4294967296 && n ≤ 4096 &&
    certificate.nodes.length < 2147483648 &&
    generators.toList.all replayFits && targets.toList.all replayFits &&
    certificate.nodes.all fun
      | .multiply factor _ => replayFits factor
      | _ => true

/-- `evaluate`, except that a scaling or product forming a value that is not a
code is unsupported (`none`). `some none` is a rejection. -/
def evaluateDigits (C : Coefficients) (n : Nat) (generators values : Array Polynomial) :
    Node → Option (Option Polynomial)
  | .scale coefficient source =>
    if coefficient ≥ C.size then some none else
      match values[source]? with
      | none => some none
      | some a =>
        if a.all fun t => Nat.blt (C.mul coefficient t.2) C.size then
          some (some (C.smulPoly coefficient a))
        else none
  | .multiply factor source =>
    if !C.isCanonical n factor then some none else
      match values[source]? with
      | none => some none
      | some a =>
        if factor.all fun s => a.all fun t => Nat.blt (C.mul s.2 t.2) C.size then
          some (some (C.mulPoly factor a))
        else none
  | node => some (evaluate C n generators values node)

/-- `replay` through `evaluateDigits`: `none` at the first unsupported node,
`some none` at the first rejected one. -/
def replayDigits (C : Coefficients) (n : Nat) (generators : Array Polynomial) :
    List Node → Array Polynomial → Option (Option (Array Polynomial))
  | [], values => some (some values)
  | node :: nodes, values =>
    match evaluateDigits C n generators values node with
    | none => none
    | some none => some none
    | some (some value) => replayDigits C n generators nodes (values.push value)

theorem evaluateDigits_some {C : Coefficients} {n : Nat} {generators values : Array Polynomial}
    {node : Node} {r : Option Polynomial} (h : evaluateDigits C n generators values node = some r) :
    r = evaluate C n generators values node := by
  cases node with
  | scale c s =>
    simp only [evaluateDigits] at h
    simp only [evaluate]
    split at h
    · rename_i hc; simp_all
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        subst h
        rw [hs]
        rfl
      · rename_i a hs
        rw [hs]
        split at h
        · simp_all
        · simp at h
  | multiply f s =>
    simp only [evaluateDigits] at h
    simp only [evaluate]
    split at h
    · rename_i hc; simp_all
    · rename_i hc
      simp only [hc]
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        subst h
        rw [hs]
        rfl
      · rename_i a hs
        rw [hs]
        split at h
        · simp_all
        · simp at h
  | zero | generator _ | add _ _ =>
    simp only [evaluateDigits, Option.some.injEq] at h
    exact h.symm

theorem replayDigits_some {C : Coefficients} {n : Nat} {generators : Array Polynomial} :
    ∀ (nodes : List Node) (values : Array Polynomial) (r : Option (Array Polynomial)),
      replayDigits C n generators nodes values = some r → r = replay C n generators nodes values
  | [], values, r, h => by
    simp only [replayDigits, Option.some.injEq] at h
    simp [replay, h]
  | node :: nodes, values, r, h => by
    simp only [replayDigits] at h
    split at h
    · simp at h
    · rename_i heq
      have e := evaluateDigits_some heq
      simp only [Option.some.injEq] at h
      simp [replay, ← e, h]
    · rename_i value heq
      have e := evaluateDigits_some heq
      simp only [replay, ← e, Option.bind_eq_bind, Option.bind_some]
      exact replayDigits_some nodes _ r h

/-- Pure model of the native attempt: `none` outside the static range or at
an unsupported node, otherwise the portable answer. -/
def containmentDigitsAttemptPortable (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat)
    (n : Nat) (generators targets : Array Polynomial) (certificate : Containment) :
    Option Bool :=
  let C := Coefficients.digits p k mul neg
  if !containmentDigitsFits p k n generators targets certificate then none else
  if !generators.toList.all (C.isCanonical n) ||
      !targets.toList.all (C.isCanonical n) ||
      certificate.roots.size != targets.size then some false else
    match replayDigits C n generators certificate.nodes #[] with
    | none => none
    | some none => some false
    | some (some values) => some (checkRoots targets certificate.roots values)

/-- Native replay over digit codes (`lean_hex_groebner_containment_digits`, in
`ffi/containment_digits.c`). All arguments are borrowed; no Lean object is
retained or mutated. The provider first validates `containmentDigitsFits`,
then the canonical forms and the root count, then evaluates the nodes in
order with exponents in `uint64` words, forming every scaling and product with
the `mul` closure itself and returning `none` at the first one that is not a
code below `p^k`. Sums merge descending term lists, adding codes digitwise
modulo `p` and dropping zeros; products sort and combine their terms. Every
value is then canonical with codes below `p^k`, where digitwise addition is
the group `(ℤ/p)^k`, so each value is the unique canonical list of the sum the
portable `addPoly`, `smulPoly` and `mulPoly` form, and the roots are compared
with the targets exactly; that agreement is the audited native obligation,
exercised by `ExtensionConformance`. Exponents cannot overflow: inputs are
below `2^32` and each of fewer than `2^31` nodes adds at most `2^32`. -/
@[extern "lean_hex_groebner_containment_digits"]
def containmentDigitsAttempt (p k : @& Nat) (mul : @& (Nat → Nat → Nat)) (neg : @& (Nat → Nat))
    (n : @& Nat) (generators targets : @& Array Polynomial) (certificate : @& Containment) :
    Option Bool :=
  containmentDigitsAttemptPortable p k mul neg n generators targets certificate

theorem containmentDigitsAttempt_some {p k : Nat} {mul : Nat → Nat → Nat} {neg : Nat → Nat}
    {n : Nat} {generators targets : Array Polynomial} {certificate : Containment} {b : Bool}
    (h : containmentDigitsAttempt p k mul neg n generators targets certificate = some b) :
    b = checkContainment (.digits p k mul neg) n generators targets certificate := by
  unfold containmentDigitsAttempt containmentDigitsAttemptPortable at h
  simp only at h
  split at h
  · simp at h
  · unfold checkContainment
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      simp only [hc, ↓reduceIte, h]
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split at h
      · simp at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        rw [replayList_nil, ← replayDigits_some _ _ _ heq, ← h]
        rfl
      · rename_i values heq
        simp only [Option.some.injEq] at h
        rw [replayList_nil, ← replayDigits_some _ _ _ heq, ← h]
        simp only [Option.map_some, fetch_reverse]
        rfl

/-- The containment check, natively for digit codes where supported. -/
def containment (C : Coefficients) (n : Nat) (generators targets : Array Polynomial)
    (certificate : Containment) : Bool :=
  match C with
  | .digits p k mul neg =>
    match containmentDigitsAttempt p k mul neg n generators targets certificate with
    | some answer => answer
    | none => checkContainment (.digits p k mul neg) n generators targets certificate
  | C => checkContainment C n generators targets certificate

/-- The dispatching check denotes its portable specification. -/
theorem containment_eq (C : Coefficients) (n : Nat) (generators targets : Array Polynomial)
    (certificate : Containment) :
    containment C n generators targets certificate =
      checkContainment C n generators targets certificate := by
  cases C with
  | digits p k mul neg =>
    show (match containmentDigitsAttempt p k mul neg n generators targets certificate with
      | some answer => answer
      | none => _) = _
    split
    · rename_i h; exact containmentDigitsAttempt_some h
    · rfl
  | prime | ops => rfl

end Hex.Groebner.Certificate
