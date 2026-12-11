/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CheckedBasis
public import HexGroebner.CertificateReplay

public section

namespace Hex.Groebner.Certificate.BasisVerification

private def witness (context : Context) (budget : Budget) (f : Polynomial) : Work Unit := do
  try Arithmetic.validate context budget 0 f
  catch e => match e with
    | .invalid _ => throw .rejected
    | e => throw e

/-- Length of an already reserved replay value, charging one unit per visit. -/
private def length (budget : Budget) (f : Polynomial) : Work Nat := do
  let count := f.length
  spend budget (count+1)
  return count

private def width (context : Context) (budget : Budget) : Nat :=
  (context.variables + 1) * (budget.exponentBits / 64 + 3)

/-- Reserve one derivation node before evaluating it. Factors are validated
here, so exponent allowances are enforced before any product is formed. -/
private def chargeNode (context : Context) (budget : Budget) (values : Array Polynomial) :
    Node → Work Unit
  | .zero | .generator _ => pure ()
  | .add i j => do
    let some a := values[i]? | throw .rejected
    let some b := values[j]? | throw .rejected
    let l ← length budget a
    let r ← length budget b
    spend budget ((l + r) * (context.variables + 1) * (budget.exponentBits / 64 + 2) * 4)
    reserve budget context.variables (l + r)
  | .scale _ i => do
    let some f := values[i]? | throw .rejected
    let size ← length budget f
    spend budget (size * 4 + 1)
    reserve budget context.variables size
  | .multiply factor i => do
    witness context budget factor
    let some f := values[i]? | throw .rejected
    let x ← length budget factor
    let y ← length budget f
    let depth := x.log2 + 4
    spend budget ((x * y * (depth + 2) + x + y + 1) * width context budget * 8)
    reserve budget context.variables (x * y * depth)

/-- Bounded replay of a shared derivation. Every node is reserved before it is
evaluated by the same `evaluate` as `checkContainment`, and every product is
validated against the exponent allowance. The returned values carry the proof
that they are exactly the pure replay, so the final Boolean check reuses them
instead of evaluating the derivation a second time. -/
def replayWith (context : Context) (budget : Budget) (generators : Array Polynomial)
    (all : List Node) : (nodes : List Node) → (values : Array Polynomial) →
      replay (.prime context.field.modulus.toNat) context.variables generators nodes values =
        replay (.prime context.field.modulus.toNat) context.variables generators all #[] →
      Work { out // replay (.prime context.field.modulus.toNat) context.variables generators all #[] = some out }
  | [], values, hv => pure ⟨values, by rw [← hv]; rfl⟩
  | node :: nodes, values, hv => do
    spend budget 1
    let used ← get
    if used.nodes ≥ budget.nodes then throw (.exhausted .nodes)
    modify fun s => { s with nodes := s.nodes + 1 }
    reserveBytes budget 64
    chargeNode context budget values node
    match h : evaluate (.prime context.field.modulus.toNat) context.variables generators values node with
    | none => throw .rejected
    | some value => do
      if let .multiply .. := node then witness context budget value
      checkAddress (64 + (values.size+1)*16)
      -- Tail call: the replay equation travels in the accumulator, so long
      -- derivations use constant native stack.
      replayWith context budget generators all nodes (values.push value) (by
        rw [← hv]; simp only [replay, h, Option.bind_eq_bind, Option.bind_some])

/-- Replay one containment and reserve every root comparison. -/
private def containment (context : Context) (budget : Budget) (generators targets : Array Polynomial)
    (certificate : Containment) :
    Work { out // replay (.prime context.field.modulus.toNat) context.variables generators
      certificate.nodes #[] = some out } := do
  spend budget 1
  if certificate.roots.size != targets.size then throw .rejected
  let result ← replayWith context budget generators certificate.nodes certificate.nodes #[] rfl
  for i in [:targets.size] do
    spend budget 1
    let some value := result.1[certificate.roots[i]!]? | throw .rejected
    let size ← length budget value
    let targetSize ← length budget targets[i]!
    spend budget ((size + targetSize + 1) * (context.variables + 1) *
      (budget.exponentBits / 64 + 3) * 4)
  return result

/-- Reserve one sparse quotient row. Quotients are validated here; the
S-polynomial target is formed by the Boolean check from two monomial
translations of validated basis members. The identity itself is charged for the
native sparse accumulator (one hash update per product term) when `native`
holds, and for the portable canonical list summation otherwise. -/
private def reserveQuotients (context : Context) (budget : Budget) (native : Bool)
    (divisorSizes : Array Nat) (quotients : List (Nat × Polynomial)) (targetSize : Nat) :
    Work Unit := do
  spend budget 1
  let w := width context budget
  spend budget ((targetSize + 1) * w * 8)
  -- Two translated rows, the negated right row and their merge.
  reserve budget context.variables (3 * targetSize)
  reserveBytes budget ((targetSize + 1) * context.variables * 96)
  let mut total := 0
  let mut quotientTerms := 0
  for (k, q) in quotients do
    spend budget 1
    let some b := divisorSizes[k]? | throw .rejected
    witness context budget q
    let a ← length budget q
    quotientTerms := quotientTerms+a
    -- Leading-term scan and the product-bound comparison.
    spend budget ((a + 1) * (3 * context.variables + 1) * (budget.exponentBits / 64 + 2))
    let product := a*b
    if native then
      spend budget ((product + a + b + 1) * w * 2)
      reserveBytes budget ((product + a + b + 1) * (context.variables * 4 + 32) * 2)
    else
      let depth := a.log2+4
      reserve budget context.variables (product*depth)
      spend budget ((product*(depth+2)+a+b+1)*w*8)
      reserveBytes budget ((product+1)*context.variables*96)
      total := total+product
      reserve budget context.variables (total+product)
      spend budget ((total+product+1)*w*4)
  spend budget ((quotientTerms+targetSize+quotients.length+1)*w*4)
  reserveBytes budget (quotients.length*32)
  spend budget ((total+targetSize+1)*w*4)

/-- Validate all literal data, replay both containments once, and reserve the
remaining pure checks. Returns the replayed containment values. -/
private def prepare (context : Context) (budget : Budget) (generators basis : Array Polynomial)
    (certificate : Basis) :
    Work ({ out // replay (.prime context.field.modulus.toNat) context.variables generators
        certificate.forward.nodes #[] = some out } ×
      { out // replay (.prime context.field.modulus.toNat) context.variables basis
        certificate.backward.nodes #[] = some out }) := do
  let initial ← get
  for i in [:generators.size] do Arithmetic.validate context budget i generators[i]!
  for f in basis do witness context budget f
  let validated ← get
  spend budget ((validated.work-initial.work)*3)
  let beforeForward ← get
  let forward ← containment context budget generators basis certificate.forward
  spend budget ((← get).nodes-beforeForward.nodes)
  let beforeBackward ← get
  let backward ← containment context budget basis generators certificate.backward
  spend budget ((← get).nodes-beforeBackward.nodes)
  checkAddress (64 + basis.size*16)
  let beforeHeads ← get
  let mut sizes : Array Nat := #[]
  let mut total := 0
  for f in basis do
    let size ← Arithmetic.size budget f
    total := total+size
    sizes := sizes.push size
    let _ ← Arithmetic.leading context budget f
  let afterHeads ← get
  reserveAgain budget beforeHeads afterHeads
  let width := width context budget
  spend budget ((total + basis.size + 1) * (basis.size + 1) * width * 8)
  reserveBytes budget ((total + 1) * context.variables * 96 + basis.size * 64)
  -- The justification table (one boxed word per slot) and final coverage scan.
  checkAddress (64 + basis.size*basis.size*8)
  reserveBytes budget (basis.size*basis.size*8 + 64)
  spend budget ((basis.size*basis.size + 1) * width)
  let p := context.field.modulus.toNat
  let range := 2 ≤ p && p < 4294967296 && context.variables ≤ 4096
  for pair in certificate.pairs do
    spend budget 1
    let used ← get
    if used.pairs ≥ budget.pairs then throw (.exhausted .pairs)
    modify fun s => { s with pairs := s.pairs + 1 }
    match pair with
    | .chain i j k =>
      if i ≥ basis.size || j ≥ basis.size || k ≥ basis.size then throw .rejected
      spend budget (width * 4)
      -- The temporary pair LCM.
      reserveBytes budget (context.variables * 48 + 64)
    | .reduce i j quotients =>
      if i ≥ basis.size || j ≥ basis.size then throw .rejected
      -- An S-polynomial term is `(lcm - lm f) + t` with `t` a term of `f`, so
      -- validated basis exponents below 2^30 keep the target below 2^31, inside
      -- the native range. Quotients are validated by the reservation itself.
      let native := range && (← get).maxExponentBits ≤ 30
      reserveQuotients context budget native sizes quotients (sizes[i]! + sizes[j]!)
      if native && (← get).maxExponentBits > 31 then
        -- A quotient left the native range after the native estimate.
        reserveQuotients context budget false sizes quotients (sizes[i]! + sizes[j]!)
  return (forward, backward)

/-- Sealed identity and cumulative replay reservations. -/
structure State where
  private mk ::
  context : Context
  generators : Array Polynomial
  basis : Array Polynomial
  certificate : Basis
  usage : Usage
  nodeBase : Nat
  pairBase : Nat

inductive Result where
  | checked (basis : CheckedBasis) (usage : Usage)
  | invalid (index : Nat) (usage : Usage)
  | rejected (usage : Usage)
  | exhausted (resource : Resource) (state : State)
  | address (state : State)
  | internal (usage : Usage)

private def failure (state : State) : Error → Result
  | .invalid i => .invalid i state.usage
  | .rejected => .rejected state.usage
  | .exhausted r => .exhausted r state
  | .address => .address state
  | .arithmetic => .internal state.usage

/-- Resume independent complete basis replay. Each shared derivation is replayed
once under the budget, and every remaining pure check is reserved before the
Boolean predicate runs on the replayed values. Retrying charges the repeated preflight. -/
def resumeWith (budget : Budget) (initial : State) : Result := Id.run do
  if initial.context.variables > budget.variables then return .exhausted .variables initial
  match checkUsage budget initial.usage with
  | .error e => return failure initial e
  | .ok _ => pure ()
  let (result,usage) := (prepare initial.context budget initial.generators initial.basis
    initial.certificate).run { initial.usage with nodes := initial.nodeBase, pairs := initial.pairBase }
  let state := { initial with usage }
  match result with
  | .error e => return failure state e
  | .ok (forward, backward) =>
    if h : checkBasisFrom initial.context initial.generators initial.basis initial.certificate
        forward.1 backward.1 = true then
      return .checked (.ofCertificate initial.context initial.generators initial.basis
        initial.certificate ((checkBasis_eq_from forward.2 backward.2).trans h)) usage
    else return .rejected usage

/-- Check a literal witness with caller-supplied cumulative parent counters.
The caller is responsible for preserving that parent accounting. -/
def verifyFrom (context : Context) (budget : Budget) (generators basis : Array Polynomial)
    (certificate : Basis) (usage : Usage) : Result :=
  resumeWith budget ⟨context,generators,basis,certificate,usage,usage.nodes,usage.pairs⟩

def verifyWith (context : Context) (budget : Budget) (generators basis : Array Polynomial)
    (certificate : Basis) : Result :=
  verifyFrom context budget generators basis certificate {}

end Hex.Groebner.Certificate.BasisVerification
