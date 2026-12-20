/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Hex.Conformance.Emit
public import HexGroebner.ExtensionConformance

public section

/-! Oracle profile: Singular reduced bases and normal forms over explicitly
presented extension fields, `if_available` by default and `required` with
`--require-oracles` or `HEX_REQUIRE_ORACLES=1`. Codes are transported to
Singular through the presentation isomorphism that sends the code
`Σ dᵢ pⁱ` to `Σ dᵢ aⁱ`, with `a` a root of the recorded defining polynomial.
Small fields also emit their complete addition, multiplication and inverse
tables, which the oracle recomputes from the defining polynomial alone.

Every emitted basis was accepted by complete certificate replay, every
remainder by the independent division check, and every membership answer by
the corresponding certificate checker. Before emitting, the compiled native
code arithmetic is compared with its portable definitions. -/

namespace Hex.Groebner.EmitExtension

open ExtensionFixtures

private def array (values : List String) : String :=
  "[" ++ String.intercalate "," values ++ "]"

private def polynomial (f : Certificate.Polynomial) : String :=
  array (f.map fun t => "[" ++ array (t.1.map toString) ++ "," ++ toString t.2 ++ "]")

private def arithmeticName : Arithmetic → String
  | .prime => "prime"
  | .extension => "extension"
  | .binary => "binary"

private def field (name : String) (A : Adapter) : String :=
  "{" ++ s!"\"name\":\"{name}\",\"p\":{A.characteristic},\"degree\":{A.degree}," ++
    s!"\"modulus\":{array (A.modulus.map toString)},\"arithmetic\":\"{arithmeticName A.arithmetic}\"" ++ "}"

private def table (name : String) (A : Adapter) : IO Unit := do
  let codes := List.range A.size
  let row (op : Nat → Nat → Nat) (a : Nat) := array (codes.map fun b => toString (op a b))
  let value := "{\"field\":" ++ field name A ++
    ",\"add\":" ++ array (codes.map (row A.coefficients.add)) ++
    ",\"mul\":" ++ array (codes.map (row A.coefficients.mul)) ++
    ",\"neg\":" ++ array (codes.map fun a => toString (A.coefficients.neg a)) ++
    ",\"inv\":" ++ array ((codes.drop 1).map fun a => toString (A.inv a)) ++ "}"
  Hex.Conformance.Emit.emitResult "HexGroebner" s!"{name}/table" "extension-table" value

private def case (name : String) (A : Adapter) (orderName : String) (order : TermOrder)
    (system : System) : IO Unit := do
  let n := system.variables
  let generators := (system.generators.map (realize A)).toArray
  let target := realize A system.target
  let label := s!"{name}/{orderName}/{system.name}"
  let (basis, work) ← match A.basisWith n order {} generators with
    | .success basis work => pure (basis, work)
    | .invalid i => throw (IO.userError s!"{label}: invalid generator {i}")
    | .rejected _ => throw (IO.userError s!"{label}: certificate rejected")
    | .exhausted _ => throw (IO.userError s!"{label}: exhausted")
    | .internal _ => throw (IO.userError s!"{label}: internal")
  match A.certifyWith n order {} generators basis.polynomials with
  | .success .. => pure ()
  | _ => throw (IO.userError s!"{label}: candidate not certified")
  let division ← match A.divideWith n order {} basis target with
    | .ok value => pure value
    | .error _ => throw (IO.userError s!"{label}: division failed")
  let member ← match A.memberWith n order {} basis target with
    | .ok (.member ..) => pure true
    | .ok (.nonmember ..) => pure false
    | .error _ => throw (IO.userError s!"{label}: membership failed")
  if member != division.value.remainder.isEmpty then
    throw (IO.userError s!"{label}: membership disagrees with the normal form")
  let value := "{\"field\":" ++ field name A ++ s!",\"variables\":{n},\"order\":\"{orderName}\"," ++
    "\"generators\":" ++ array (generators.toList.map polynomial) ++
    ",\"basis\":" ++ array (basis.polynomials.toList.map polynomial) ++
    ",\"target\":" ++ polynomial target ++
    ",\"remainder\":" ++ polynomial division.value.remainder ++
    s!",\"member\":{member},\"work\":{work}" ++ "}"
  Hex.Conformance.Emit.emitResult "HexGroebner" label "extension" value

private def emit : IO Unit := do
  for (name, A) in fields do
    if A.size ≤ 64 then table name A
    for (orderName, order) in orders do
      for system in systems do
        case name A orderName order system

/-- Cyclic-`n` with constant term `-a`, in `n` variables. -/
def cyclic (n : Nat) : System :=
  let term (start len : Nat) : List Nat :=
    (List.range n).map fun i => if (i + n - start) % n < len then 1 else 0
  let sums := (List.range (n - 1)).map fun k =>
    (List.range n).map fun s => (term s (k + 1), Coeff.one)
  ⟨s!"cyclic{n}", n, sums ++ [[(term 0 n, .one), (List.replicate n 0, .neg (.a 1))]], []⟩

/-- Wall-clock timing of certified generic bases, for manual comparison with
Singular on the same presentations. -/
private def bench : IO Unit := do
  for (name, A) in fields do
    for system in [cyclic 4, cyclic 5] do
      let generators := (system.generators.map (realize A)).toArray
      let start ← IO.monoNanosNow
      let result := A.basisWith system.variables .grevlex { work := 10 ^ 10 } generators
      let size := match result with | .success b _ => b.polynomials.size | _ => 0
      let stop ← IO.monoNanosNow
      IO.println s!"{name} {system.name} basis={size} ms={(stop - start) / 1000000}"

end Hex.Groebner.EmitExtension

def main (args : List String) : IO Unit := do
  -- Compiled native code arithmetic against the portable definitions.
  unless Hex.Groebner.ExtensionConformance.fieldCodes &&
      Hex.Groebner.ExtensionConformance.digitCodes &&
      Hex.Groebner.ExtensionConformance.digitField &&
      Hex.Groebner.ExtensionConformance.Replay.native &&
      Hex.Groebner.ExtensionConformance.Pairs.native do
    throw (IO.userError "native extension-field code arithmetic mismatch")
  if args == ["--bench"] then Hex.Groebner.EmitExtension.bench else Hex.Groebner.EmitExtension.emit
