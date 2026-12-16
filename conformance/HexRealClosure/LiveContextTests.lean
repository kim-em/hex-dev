/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.LiveContext
public import HexRealClosure.TowerOrder
public meta import HexRealClosure.LiveContext

public section

/-!
# Shared live-context conformance checks

Checks assembly of a shared target context from several owner contexts with `Shared.gather?`,
`Shared.add?` and `Shared.register?`, and its enlargement by a fresh infinitesimal with
`Shared.enlarge?`, over owners built from `√2`, `√3`, `ε` and `δ`.

- **Oracle:** none (expected values are hand-determined root equations, signs and the strict order
  of infinitesimals, and hand-counted root levels of each shared signature)
- **Mode:** always
- **Covered operations:**
  - `Shared.gather?`
  - `Shared.add?`
  - `Shared.register?`
  - `Shared.enlarge?`
  - `Shared.value`
  - `Shared.polynomial`
  - `Context.enlarge?`
  - `Inclusion.base?`
- **Covered properties:**
  - owner maps preserve root equations, signs and the order `δ < ε < √2`, and transport
    polynomial coefficients together
  - enlargement adds a positive parameter below every earlier infinitesimal and commutes with the
    owner maps
  - registration reuses a root already present in the target: the same owner again, an owner and
    its enlargement in either order, alternative isolating intervals, an equivalent non-monic
    reducible defining polynomial, and independent roots adjoined in the opposite order
  - a conjugate root selected by a different interval or by a derivative sign is identified with
    the negation of the existing root
  - a linear root and a cached rational value stay in the coefficient field and add no root level,
    while an uncached rational root selected by a reducible polynomial adds one
  - parent/child and sibling owners share their common ancestor and keep coefficient dependencies
  - a reducible defining polynomial sharing the factor `X² - 2` but selecting `√3` appends a root
    level
  - serialized values and polynomials of the previous target are rejected by the enlarged target
- **Covered edge cases:**
  - decreasing infinitesimal depth is rejected
  - an owner base deeper than the declared target is rejected
  - a non-monic linear defining polynomial
  - a reducible defining polynomial whose selected root is rational
-/

namespace Hex.RealClosure.Tower.LiveTests

private def registry : BaseContext.Registry := fun _ => none
private abbrev rational := BaseContext.rational registry
private abbrev first := rational.infinitesimal
private abbrev second := first.infinitesimal

private def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

def run : IO Unit := do
  let base := Context.base rational
  let two : base.Value := 1 + 1
  let x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]
  let some descriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x * x - DensePoly.C two,
        lower := .finite 1, upper := .finite two, indices := [], signs := [] }
    | throw (IO.userError "rational selected root failed")
  let extension := base.adjoin descriptor
  let alpha := extension.generator
  let epsilon : (Context.base first).Value := BaseContext.Element.infinitesimal rational
  let delta : (Context.base second).Value := BaseContext.Element.infinitesimal first
  let owners := [extension.context, Context.base first, Context.base second]
  let some shared := Shared.gather? (.pack second) owners
    | throw (IO.userError "compatible live-context assembly failed")
  require (shared.input.context.signature.roots.length == 1)
    "registration duplicated the selected root"
  let a := shared.value 0 alpha
  let e := shared.value 1 epsilon
  let d := shared.value 2 delta
  require (shared.input.context.equal (a * a) (1 + 1)) "shared root equation failed"
  require (shared.input.context.sign a == 1 && shared.input.context.sign e == 1 &&
    shared.input.context.sign d == 1) "shared positive values changed signs"
  require (shared.input.context.compare d e == .lt &&
    shared.input.context.compare e a == .lt) "staged inclusions lost strict order"
  let old : DensePoly extension.context.Value := DensePoly.ofCoeffs #[-alpha, 1]
  require (shared.input.context.equal ((shared.polynomial 0 old).eval a) 0)
    "live polynomial coefficients were not transported together"
  require ((Inclusion.base? (.pack second) (.pack first)).isNone)
    "decreasing infinitesimal depth was accepted"
  require (extension.context.equal (alpha * alpha) (1 + 1))
    "original root context no longer works"
  let some enlarged := shared.enlarge?
    | throw (IO.userError "shared-context enlargement failed")
  let next := enlarged.shared
  require (next.input.context.signature.roots.length == 1)
    "enlargement duplicated an algebraic dependency"
  let some sameTarget := next.add? next.input.context
    | throw (IO.userError "enlarged shared-target registration failed")
  require (sameTarget.input.context.signature.roots.length == 1)
    "registration duplicated the enlarged shared target"
  require (sameTarget.input.context.equal
    (sameTarget.value ⟨0, by simp [owners]⟩ alpha)
    (sameTarget.value ⟨3, by simp [owners]⟩ (next.value 0 alpha)))
    "shared-target owner map disagrees with the retained original owner"
  let a' := next.value 0 alpha
  let e' := next.value 1 epsilon
  let d' := next.value 2 delta
  let t := enlarged.parameter
  require (next.input.context.equal (a' * a') (1 + 1))
    "enlargement changed the original root equation"
  require (next.input.context.sign t == 1 &&
    next.input.context.compare t d' == .lt &&
    next.input.context.compare d' e' == .lt &&
    next.input.context.compare e' a' == .lt)
    "shared enlargement lost the infinitesimal order"
  require (next.input.context.equal (enlarged.previous.value a) a' &&
    next.input.context.equal (enlarged.previous.value e) e' &&
    next.input.context.equal (enlarged.previous.value d) d')
    "original-owner maps disagree with the shared-context inclusion"
  require (next.input.context.equal ((next.polynomial 0 old).eval a') 0)
    "enlargement did not transport the live polynomial"
  require (shared.input.context.equal (a * a) (1 + 1))
    "previous shared context no longer works"
  require (match next.input.context.read (shared.input.context.write a) with
    | .error _ => true | .ok _ => false)
    "enlargement accepted a stale serialized value"
  require (match next.input.context.readPoly (shared.input.context.writePoly
    (shared.polynomial 0 old)) with | .error _ => true | .ok _ => false)
    "enlargement accepted a stale serialized polynomial"
  let y : DensePoly extension.context.Value := DensePoly.ofCoeffs #[0, 1]
  let some dependent := SignDet.Descriptor.validate extension.context.sign
      extension.context.signature
      { context := extension.context.signature, head := y * y - DensePoly.C alpha,
        lower := .finite 0, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "dependent live-root descriptor failed")
  let child := extension.context.adjoin dependent
  let some registration := next.register? child.context
    | throw (IO.userError "dependent root registration after enlargement failed")
  let registered := registration.shared
  require (registered.input.context.signature.roots.length == 2)
    "parent/child registration duplicated their common root"
  let retained := registered.value ⟨0, by simp [owners]⟩ alpha
  let b := registered.value ⟨3, by simp [owners]⟩ child.generator
  require (registered.input.context.equal (b * b) retained)
    "registered root did not retain its transported coefficient dependency"
  require (registered.input.context.sign b == 1)
    "registration selected a different dependent root"
  let previousParameter := registration.previous.value t
  let computed := (a' + e') * (d' + t)
  let expected := (retained + registered.value ⟨1, by simp [owners]⟩ epsilon) *
    (registered.value ⟨2, by simp [owners]⟩ delta + previousParameter)
  require (registered.input.context.equal (registration.previous.value computed) expected)
    "registration lost a value computed in the previous shared target"
  require (registered.input.context.sign previousParameter == 1)
    "registration lost the previous shared infinitesimal"
  require (registered.input.context.compare previousParameter
      (registered.value ⟨2, by simp [owners]⟩ delta) == .lt)
    "registration lost the earlier infinitesimal order"
  let some again := registered.enlarge?
    | throw (IO.userError "registered target's second enlargement failed")
  let retainedParameter := again.previous.value previousParameter
  require (again.shared.input.context.sign retainedParameter == 1 &&
    again.shared.input.context.compare again.parameter retainedParameter == .lt)
    "second enlargement lost the earlier shared infinitesimal"
  let some reversed := Shared.gather? (.pack rational) [child.context, extension.context]
    | throw (IO.userError "child/parent registration failed")
  require (reversed.input.context.signature.roots.length == 2)
    "child/parent registration did not reuse the cached predecessor"
  let some repeated := reversed.add? child.context
    | throw (IO.userError "repeated owner registration failed")
  require (repeated.input.context.signature.roots.length == 2)
    "repeated owner registration adjoined its roots again"
  let some siblingDescriptor := SignDet.Descriptor.validate extension.context.sign
      extension.context.signature
      { context := extension.context.signature, head := y * y - DensePoly.C (alpha + 1),
        lower := .finite 1, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "sibling live-root descriptor failed")
  let sibling := extension.context.adjoin siblingDescriptor
  let some branches := Shared.gather? (.pack rational) [child.context, sibling.context]
    | throw (IO.userError "sibling registration failed")
  require (branches.input.context.signature.roots.length == 3)
    "sibling registration duplicated their common ancestor"
  let alpha' := branches.value 0 (child.embed alpha)
  let siblingRoot := branches.value 1 sibling.generator
  require (branches.input.context.equal (siblingRoot * siblingRoot) (alpha' + 1))
    "sibling root lost its common coefficient dependency"
  require ((shared.add? (Context.base second.infinitesimal)).isNone)
    "registration accepted an original base deeper than the declared target"
  let some sameOriginalTarget := shared.add? shared.input.context
    | throw (IO.userError "shared-target registration failed")
  require (sameOriginalTarget.input.context.signature.roots.length == 1)
    "registration duplicated the shared target"
  let some enlargedOwner := extension.context.enlarge?
    | throw (IO.userError "original owner enlargement failed")
  let some mixedOwners := Shared.gather? (.pack first)
      [extension.context, enlargedOwner.context]
    | throw (IO.userError "original/enlarged owner registration failed")
  require (mixedOwners.input.context.signature.roots.length == 1)
    "registration duplicated an owner and its exact enlarged target"
  require (mixedOwners.input.context.equal (mixedOwners.value 0 alpha)
    (mixedOwners.value 1 (enlargedOwner.value alpha)))
    "original and enlarged owner maps selected different roots"
  let some reverseMixed := Shared.gather? (.pack first)
      [enlargedOwner.context, extension.context]
    | throw (IO.userError "enlarged/original owner registration failed")
  require (reverseMixed.input.context.signature.roots.length == 1)
    "reverse mixed owners duplicated the same selected root"
  require (reverseMixed.input.context.equal
    (reverseMixed.value 0 (enlargedOwner.value alpha)) (reverseMixed.value 1 alpha))
    "reverse mixed-owner maps selected different roots"
  let some deeperMixed := Shared.gather? (.pack second)
      [extension.context, enlargedOwner.context]
    | throw (IO.userError "intermediate-depth owner registration failed")
  require (deeperMixed.input.context.signature.roots.length == 1)
    "intermediate-depth owners duplicated the same selected root"
  require (deeperMixed.input.context.equal
    (deeperMixed.value 0 alpha) (deeperMixed.value 1 (enlargedOwner.value alpha)))
    "intermediate-depth maps selected different roots"
  let some enlargedBranches := registered.add? sibling.context
    | throw (IO.userError "sibling registration after enlargement failed")
  require (enlargedBranches.input.context.signature.roots.length == 3)
    "sibling registration after enlargement duplicated a common ancestor"
  require (enlargedBranches.input.context.equal
    (enlargedBranches.value ⟨4, by simp [owners]⟩ sibling.generator *
      enlargedBranches.value ⟨4, by simp [owners]⟩ sibling.generator)
    (enlargedBranches.value ⟨0, by simp [owners]⟩ alpha + 1))
    "enlarged sibling lost its transported coefficient dependency"
  let some alternativeDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x * x - DensePoly.C two,
        lower := .finite 1, upper := .finite ((1 + 1 + 1) / (1 + 1)),
        indices := [], signs := [] }
    | throw (IO.userError "alternative root interval failed")
  let alternative := base.adjoin alternativeDescriptor
  let some sameRoot := Shared.gather? (.pack rational) [extension.context, alternative.context]
    | throw (IO.userError "alternative root presentation registration failed")
  require (sameRoot.input.context.signature.roots.length == 1)
    "alternative intervals duplicated the same selected root"
  require (sameRoot.cache.candidates.length == 1)
    "equivalent owners retained duplicate generator images"
  require (sameRoot.input.context.equal (sameRoot.value 0 alpha)
    (sameRoot.value 1 alternative.generator))
    "alternative descriptors did not retain the same selected real root"
  require (sameRoot.input.context.sign (sameRoot.value 0 alpha) == 1)
    "alternative presentations selected the negative conjugate"
  let z : DensePoly alternative.context.Value := DensePoly.ofCoeffs #[0, 1]
  let some alternativeChildDescriptor := SignDet.Descriptor.validate alternative.context.sign
      alternative.context.signature
      { context := alternative.context.signature,
        head := z * z - DensePoly.C alternative.generator,
        lower := .finite 0, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "child of reused owner descriptor failed")
  let alternativeChild := alternative.context.adjoin alternativeChildDescriptor
  let some reusedParent := sameRoot.add? alternativeChild.context
    | throw (IO.userError "reused owner predecessor lookup failed")
  let reusedChild := reusedParent.value ⟨2, by simp⟩ alternativeChild.generator
  require (reusedParent.input.context.signature.roots.length == 2 &&
    reusedParent.input.context.equal (reusedChild * reusedChild)
      (reusedParent.value ⟨0, by simp⟩ alpha))
    "exact hit on a reused owner lost its coefficient interpretation"
  let some unmatchedDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature,
        head := (x * x - DensePoly.C two) * (x * x - DensePoly.C (two + 1)),
        lower := .finite ((two + 1) / two), upper := .finite two, indices := [], signs := [] }
    | throw (IO.userError "unmatched reducible descriptor failed")
  let unmatched := base.adjoin unmatchedDescriptor
  let some newRoot := sameRoot.add? unmatched.context
    | throw (IO.userError "constraint rejection did not append the new root")
  let beta := newRoot.value ⟨2, by simp⟩ unmatched.generator
  require (newRoot.input.context.signature.roots.length == 2 &&
    newRoot.input.context.equal (beta * beta) (1 + 1 + 1) &&
    newRoot.input.context.compare (newRoot.value ⟨0, by simp⟩ alpha) beta == .lt)
    "head equality bypassed the strict interval constraints"
  let some reducibleDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature,
        head := DensePoly.C two * (x * x - DensePoly.C two) * (x - DensePoly.C (two + 1)),
        lower := .finite 1, upper := .finite two, indices := [], signs := [] }
    | throw (IO.userError "equivalent nonmonic reducible descriptor failed")
  let reducible := base.adjoin reducibleDescriptor
  let some differentHead := sameRoot.add? reducible.context
    | throw (IO.userError "equivalent defining polynomial registration failed")
  require (differentHead.input.context.signature.roots.length == 1)
    "equivalent nonmonic reducible head appended a root level"
  require (differentHead.input.context.equal (differentHead.value ⟨0, by simp⟩ alpha)
    (differentHead.value ⟨2, by simp⟩ reducible.generator))
    "equivalent defining polynomial changed the selected root"
  let some negativeDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x * x - DensePoly.C two,
        lower := .finite (-two), upper := .finite (-1), indices := [], signs := [] }
    | throw (IO.userError "negative conjugate descriptor failed")
  let negative := base.adjoin negativeDescriptor
  let some conjugates := sameRoot.add? negative.context
    | throw (IO.userError "negative conjugate registration failed")
  require (conjugates.input.context.signature.roots.length == 1)
    "existing negative generator appended a root level"
  require (conjugates.input.context.sign (conjugates.value ⟨2, by simp⟩ negative.generator) == -1 &&
    conjugates.input.context.equal (conjugates.value ⟨2, by simp⟩ negative.generator)
      (-conjugates.value ⟨0, by simp⟩ alpha))
    "constraint check accepted the wrong conjugate"
  let some thomDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x * x - DensePoly.C two,
        lower := .finite (-two), upper := .finite two, indices := [1], signs := [-1] }
    | throw (IO.userError "derivative-selected conjugate descriptor failed")
  let thom := base.adjoin thomDescriptor
  let some selectedConjugate := sameRoot.add? thom.context
    | throw (IO.userError "derivative-selected conjugate registration failed")
  require (selectedConjugate.input.context.signature.roots.length == 1 &&
    selectedConjugate.input.context.equal (selectedConjugate.value ⟨2, by simp⟩ thom.generator)
      (-selectedConjugate.value ⟨0, by simp⟩ alpha))
    "derivative signs did not distinguish the two existing conjugates"
  let some afterEnlargement := next.add? alternative.context
    | throw (IO.userError "equivalent root registration after enlargement failed")
  require (afterEnlargement.input.context.signature.roots.length == 1 &&
    afterEnlargement.input.context.equal
      (afterEnlargement.value ⟨3, by simp [owners]⟩ alternative.generator)
      (afterEnlargement.value ⟨0, by simp [owners]⟩ alpha))
    "post-enlargement candidates duplicated an equivalent selected root"
  let some linearDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := DensePoly.C two * (x - DensePoly.C (two + 1)),
        lower := .finite two, upper := .finite (two + two), indices := [], signs := [] }
    | throw (IO.userError "nonmonic linear descriptor failed")
  let linear := base.adjoin linearDescriptor
  let some linearAfterRoot := sameRoot.add? linear.context
    | throw (IO.userError "linear root registration in an algebraic target failed")
  require (linearAfterRoot.input.context.signature.roots.length == 1 &&
    linearAfterRoot.input.context.equal
      (linearAfterRoot.value ⟨2, by simp⟩ linear.generator) (1 + 1 + 1))
    "linear root added a redundant level above an existing algebraic root"
  let some linearProductDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature,
        head := (x - DensePoly.C (two + 1)) * (x * x - DensePoly.C two),
        lower := .finite ((two + two + 1) / two), upper := .finite (two + two),
        indices := [], signs := [] }
    | throw (IO.userError "reducible coefficient-field descriptor failed")
  let linearProduct := base.adjoin linearProductDescriptor
  let some reusedConstant := linearAfterRoot.add? linearProduct.context
    | throw (IO.userError "previously reused coefficient-field candidate failed")
  require (reusedConstant.input.context.signature.roots.length == 1 &&
    reusedConstant.input.context.equal
      (reusedConstant.value ⟨3, by simp⟩ linearProduct.generator) (1 + 1 + 1))
    "previously reused coefficient-field value was not searched"
  let some uncachedConstant := sameRoot.add? linearProduct.context
    | throw (IO.userError "uncached reducible coefficient-field root failed")
  require (uncachedConstant.input.context.signature.roots.length == 2)
    "candidate search invented an uncached coefficient-field root"
  let some linearShared := Shared.gather? (.pack rational) [linear.context]
    | throw (IO.userError "linear root registration failed")
  require (linearShared.input.context.signature.roots.length == 0 &&
    linearShared.input.context.equal (linearShared.value 0 linear.generator) (1 + 1 + 1))
    "linear root did not remain in the coefficient field"
  let some independentDescriptor := SignDet.Descriptor.validate base.sign base.signature
      { context := base.signature, head := x * x - DensePoly.C (two + 1),
        lower := .finite 1, upper := .finite two, indices := [], signs := [] }
    | throw (IO.userError "independent root descriptor failed")
  let independent := base.adjoin independentDescriptor
  let some positioned := Shared.gather? (.pack first)
      [independent.context, extension.context, enlargedOwner.context]
    | throw (IO.userError "mixed owner registration after independent root failed")
  require (positioned.input.context.signature.roots.length == 2)
    "mixed owners duplicated a root below an independent level"
  require (positioned.input.context.equal (positioned.value 1 alpha)
    (positioned.value 2 (enlargedOwner.value alpha)))
    "mixed owner position changed its selected real root"
  require (positioned.input.context.sign (positioned.value 1 alpha) == 1)
    "mixed owner position selected the negative conjugate"
  let v : DensePoly independent.context.Value := DensePoly.ofCoeffs #[0, 1]
  let some laterAlpha := SignDet.Descriptor.validate independent.context.sign
      independent.context.signature
      { context := independent.context.signature, head := v * v - DensePoly.C (1 + 1),
        lower := .finite 1, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "reordered alpha descriptor failed")
  let betaAlpha := independent.context.adjoin laterAlpha
  let some laterBeta := SignDet.Descriptor.validate extension.context.sign
      extension.context.signature
      { context := extension.context.signature, head := y * y - DensePoly.C (1 + 1 + 1),
        lower := .finite 1, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "reordered beta descriptor failed")
  let alphaBeta := extension.context.adjoin laterBeta
  let some reordered := Shared.gather? (.pack rational) [alphaBeta.context, betaAlpha.context]
    | throw (IO.userError "reordered independent roots registration failed")
  require (reordered.input.context.signature.roots.length == 2)
    "reordered presentations duplicated their existing selected roots"
  require (reordered.input.context.equal (reordered.value 0 (alphaBeta.embed alpha))
    (reordered.value 1 betaAlpha.generator))
    "reordered presentation changed alpha"
  require (reordered.input.context.equal (reordered.value 0 alphaBeta.generator)
    (reordered.value 1 (betaAlpha.embed independent.generator)))
    "reordered presentation changed beta"
  require (reordered.input.context.sign (reordered.value 0 (alphaBeta.embed alpha)) == 1 &&
    reordered.input.context.sign (reordered.value 0 alphaBeta.generator) == 1)
    "reordered presentations selected negative conjugates"
  let z : DensePoly next.input.context.Value := DensePoly.ofCoeffs #[0, 1]
  let some newDescriptor := SignDet.Descriptor.validate next.input.context.sign
      next.input.context.signature
      { context := next.input.context.signature, head := z * z - DensePoly.C a',
        lower := .finite 0, upper := .finite (1 + 1), indices := [], signs := [] }
    | throw (IO.userError "root over enlarged shared target failed")
  let newChild := next.input.context.adjoin newDescriptor
  let some derived := next.add? newChild.context
    | throw (IO.userError "registration of derived shared-target context failed")
  require (derived.input.context.signature.roots.length == 2)
    "derived shared-target registration duplicated an ancestor"
  require (derived.input.context.equal
    (derived.value ⟨3, by simp [owners]⟩ newChild.generator *
      derived.value ⟨3, by simp [owners]⟩ newChild.generator)
    (derived.value ⟨0, by simp [owners]⟩ alpha))
    "derived shared-target root lost its retained coefficient dependency"

end Hex.RealClosure.Tower.LiveTests

#eval Hex.RealClosure.Tower.LiveTests.run
