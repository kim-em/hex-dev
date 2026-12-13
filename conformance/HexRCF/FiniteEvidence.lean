/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public meta import HexRCF.ProofEvidence
public meta import HexRCF.RealCoefficients.FieldRuntime
public meta section

namespace Hex.RCF.FiniteEvidence
open Lean Meta Hex

private meta def polynomial (argument : Expr) : MetaM ZPoly := do
  -- An ordinary-imported reducible alias needs no executable import of its
  -- defining module. Normalize that alias before evaluating the literal data.
  RealCoefficients.FieldRuntime.evalZPoly (← withReducible (whnf argument))

/-- Presentation literals and irreducibility-class parameters found in one
declaration's type and body. -/
meta structure Found where
  presentations : Array Expr
  parameters : Array Expr

/-- Per-declaration scan results, shared by the roots of one audit. -/
meta abbrev Cache := IO.Ref (NameMap Found)

meta def Cache.new : BaseIO Cache := IO.mkRef {}

private meta def found (cache : Cache) (name : Name) : MetaM Found := do
  if let some result := (← cache.get).find? name then return result
  let names : NameHashSet := ({} : NameHashSet).insert name
  let result : Found := {
    presentations := ← ProofEvidence.closedArguments names ``RealCoefficients.Field.literalRep 4 0
    parameters := ← ProofEvidence.classArguments names ``ZPoly.CheckedIrreducible }
  cache.modify (·.insert name result)
  return result

/-- Inspect every presentation in this root's own proof closure. Only the
explicit original source polynomials may carry an irreducibility class.
Required degrees prevent the intended common/nested case from disappearing.
With a `cache`, each declaration is scanned once across the roots of one audit
and a root's findings are the union over its closure; the found sets are the same. -/
meta def checkClasses (root : Name) (sources : Array ZPoly)
    (requiredDegrees : Array Nat := #[]) (cache : Option Cache := none) : MetaM Nat := do
  let dependencies ← ProofEvidence.projectDependencies #[root]
  let (arguments, parameters) ← match cache with
    | none => pure (← ProofEvidence.closedArguments dependencies
        ``RealCoefficients.Field.literalRep 4 0,
        ← ProofEvidence.classArguments dependencies ``ZPoly.CheckedIrreducible)
    | some cache => do
      let mut arguments : ExprMap Unit := {}
      let mut parameters : ExprMap Unit := {}
      for name in dependencies.toArray do
        let result ← found cache name
        for argument in result.presentations do arguments := arguments.insert argument ()
        for parameter in result.parameters do parameters := parameters.insert parameter ()
      pure (arguments.toArray.map (·.1), parameters.toArray.map (·.1))
  unless !arguments.isEmpty do throwError "no actual finite presentation in {root}"
  let mut presentations : Array ZPoly := #[]
  for argument in arguments do
    let value ← polynomial argument
    unless presentations.contains value do
      presentations := presentations.push value
  let quoted ← parameters.mapM polynomial
  for polynomial in presentations do
    if !sources.contains polynomial && quoted.contains polynomial then
      throwError "{root} quotes irreducibility of a non-source presentation: {polynomial.toArray}"
  for degree in requiredDegrees do
    unless presentations.any (·.natDegree == degree) do
      throwError "{root} no longer contains its degree-{degree} presentation"
  return presentations.size

end Hex.RCF.FiniteEvidence
