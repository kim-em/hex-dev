/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CheckedBasis
public import HexGroebner.CertificateReplay
public import HexGroebner.CertificateReplayNative
public import HexGroebner.CertificatePairBatch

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

/-- `chargeNode` with every value's term count supplied by native replay. -/
private def chargeSized (context : Context) (budget : Budget) (sizes : Array Nat) (k : Nat) :
    Node → Work Unit
  | .zero | .generator _ => pure ()
  | .add i j => do
    if i ≥ k || j ≥ k then throw .rejected
    let l := sizes[i]!
    let r := sizes[j]!
    spend budget (l+1)
    spend budget (r+1)
    spend budget ((l + r) * (context.variables + 1) * (budget.exponentBits / 64 + 2) * 4)
    reserve budget context.variables (l + r)
  | .scale _ i => do
    if i ≥ k then throw .rejected
    let size := sizes[i]!
    spend budget (size+1)
    spend budget (size * 4 + 1)
    reserve budget context.variables size
  | .multiply factor i => do
    witness context budget factor
    if i ≥ k then throw .rejected
    let x ← length budget factor
    let y := sizes[i]!
    spend budget (y+1)
    let depth := x.log2 + 4
    spend budget ((x * y * (depth + 2) + x + y + 1) * width context budget * 8)
    reserve budget context.variables (x * y * depth)

/-- The charges of `witness` on a canonical product with `size` terms whose
coordinates are below `2^31` and have at most `bits` bits. -/
private def witnessSized (context : Context) (budget : Budget) (size bits : Nat) : Work Unit := do
  spend budget 1
  spend budget (size * ((context.variables + 1) * (budget.exponentBits / 64 + 2) + context.variables))
  if size != 0 && bits > budget.exponentBits then throw (.exhausted .exponentBits)
  if size != 0 then modify fun s => { s with maxExponentBits := max s.maxExponentBits bits }
  reserve budget context.variables size

/-- The charges of `replayWith` and the root comparisons of `containment`, from
the term counts and product bit lengths reported by native replay. -/
private def chargeReplay (context : Context) (budget : Budget) (targets : Array Polynomial)
    (certificate : Containment) (sizes bits : Array Nat) : Work Unit := do
  spend budget 1
  if certificate.roots.size != targets.size then throw .rejected
  let mut k := 0
  for node in certificate.nodes do
    spend budget 1
    let used ← get
    if used.nodes ≥ budget.nodes then throw (.exhausted .nodes)
    modify fun s => { s with nodes := s.nodes + 1 }
    reserveBytes budget 64
    chargeSized context budget sizes k node
    if let .multiply .. := node then witnessSized context budget sizes[k]! bits[k]!
    checkAddress (64 + (k+1)*16)
    k := k+1
  for i in [:targets.size] do
    spend budget 1
    let r := certificate.roots[i]!
    if r ≥ sizes.size then throw .rejected
    spend budget (sizes[r]!+1)
    let targetSize ← length budget targets[i]!
    spend budget ((sizes[r]! + targetSize + 1) * (context.variables + 1) *
      (budget.exponentBits / 64 + 3) * 4)

/-- A native root comparison decides the containment check. -/
private theorem containment_native {p n : Nat} {generators targets : Array Polynomial}
    {certificate : Containment} {cap : Nat} {answer : Bool} {sizes bits : Array Nat}
    (h : replayAttempt p n generators certificate.nodes certificate.roots targets cap =
      some (answer, sizes, bits)) :
    checkContainment (.prime p) n generators targets certificate = answer := by
  obtain ⟨hs, values, hv, hr⟩ := replayAttempt_some h
  simp only [replaySupported, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsize⟩, hg⟩, ht⟩, _⟩ := hs
  have fits : ∀ f, combinationFits p n f = true → (Coefficients.prime p).isCanonical n f = true :=
    fun f hf => by
      simp only [combinationFits, Bool.and_eq_true] at hf
      exact hf.1
  have hg' : generators.toList.all ((Coefficients.prime p).isCanonical n) = true := by
    rw [List.all_eq_true]; intro f hf
    exact fits f ((Array.all_eq_true_iff_forall_mem.mp hg) f (Array.mem_toList_iff.mp hf))
  have ht' : targets.toList.all ((Coefficients.prime p).isCanonical n) = true := by
    rw [List.all_eq_true]; intro f hf
    exact fits f ((Array.all_eq_true_iff_forall_mem.mp ht) f (Array.mem_toList_iff.mp hf))
  simp only [checkContainment, hg', ht', replayList_nil, hv, Option.map_some, fetch_reverse,
    Bool.not_true, Bool.false_or]
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact hr

/-- Whether a list has at most `bound` elements, visiting at most `bound + 1`. -/
private def lengthAtMost {α : Type} : List α → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: rest, bound + 1 => lengthAtMost rest bound

/-- Replay one containment and reserve every root comparison. Native packed
replay is attempted first, for at most the remaining nodes and with its word
operations and scratch (`replayCost`, at most one 4-byte word stored per unit)
within the remaining work, byte and term allowances; its reported sizes are then
charged exactly as the portable replay would charge them. Any native refusal
or failed charge reruns the portable replay from the same counters, which
decides every failure. -/
private def containment (context : Context) (budget : Budget) (packed : Bool)
    (generators targets : Array Polynomial) (certificate : Containment) :
    Work { b // checkContainment (.prime context.field.modulus.toNat) context.variables generators
      targets certificate = b } := do
  let start ← get
  let n := context.variables
  if !packed || !lengthAtMost certificate.nodes (budget.nodes - start.nodes) then portable start else
  let cap := min (budget.work - start.work)
    (min ((budget.allocatedBytes - start.allocatedBytes) / 4) ((budget.allocatedTerms - start.allocatedTerms) * (n + 1)))
  match h : replayAttempt context.field.modulus.toNat n generators certificate.nodes certificate.roots
      targets cap with
  | some (answer, sizes, bits) =>
    match ((chargeReplay context budget targets certificate sizes bits).run).run start with
    | (.ok _, s) => do
      set s
      return ⟨answer, containment_native h⟩
    | (.error _, _) => portable start
  | none => portable start
where
  /-- The portable replay and root comparisons. -/
  portable (start : Usage) :
      Work { b // checkContainment (.prime context.field.modulus.toNat) context.variables generators
        targets certificate = b } := do
    set start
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
    return ⟨checkContainmentFrom (.prime context.field.modulus.toNat) context.variables generators
      targets certificate.roots result.1, checkContainment_eq_from result.2⟩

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

/-- Reserve every division for its full fuel, each step bounded by a scan, a
translated member, a merge of the whole remainder and a divisor search over
the basis, and leave the answers to the portable check. -/
private def divisionsPortable (context : Context) (budget : Budget) (basis : Array Polynomial)
    (sizes : Array Nat) (entries : List (Nat × Nat × Nat)) :
    Work { d // d = divideAnswers (.prime context.field.modulus.toNat) context.variables context.order
      basis (basis.map (leading context.order)) entries } := do
  let w := width context budget
  let longest := sizes.foldl Nat.max 0
  if !entries.isEmpty then exponent budget (divisionExponent context.order basis entries)
  for (i, j, fuel) in entries do
    -- The quotient array and the final remainder test.
    spend budget ((basis.size + 1) * w)
    reserveBytes budget ((basis.size + 1) * 64)
    let some a := sizes[i]? | throw .rejected
    let some b := sizes[j]? | throw .rejected
    let s ← get
    if s.steps + fuel > budget.steps then throw (.exhausted .steps)
    set { s with steps := s.steps + fuel }
    let remainder := a + b + fuel * longest
    spend budget (fuel * (remainder + longest + fuel + basis.size + 1) * w * 8)
    reserve budget context.variables (fuel * (remainder + longest + fuel + 1))
    reserveBytes budget (fuel * (basis.size + 1) * 32)
  return ⟨_, rfl⟩

/-- The native divisions of `entries` (`dividesAttempt`) under the remaining
allowances, or `none` outside the native range. The range check, the packed
members, every entry's S-polynomial with its heap insertions, columns and final
divisor search, the fixed tables of the call and one refused step are charged
before the call. Then every step costs one divisor search over the basis, every
reducer term its multiply-add and the bytes of its cached column and shifted
member, and every new monomial of a division (`DivideCounts.pushes`) a heap
insertion and removal at `heapLog` comparisons, the heap holding at most the
monomials of degree at most the LCM degree, and the bytes of a column of the
shared index, its accumulator, order key and heap slot (`divideColumnBytes`). The
call is capped by the step, work and byte allowances at those rates and by the
new monomials that keep its column index addressable (`divideColumns`), and
what it took is charged. A call that stops at a cap is charged for what it took
before the refused step, whose own work was charged in advance; it then
exhausts the binding allowance, or returns `none` when the column bound or the
`divideCeiling` clamp of an allowance was binding. Every formed exponent is
charged against the exponent allowance (`divisionExponent`). -/
def divideNative (context : Context) (budget : Budget) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) :
    Work (Option { d // d = divideAnswers (.prime context.field.modulus.toNat) context.variables
      context.order basis (basis.map (leading context.order)) entries }) := do
  let p := context.field.modulus.toNat
  let n := context.variables
  let w := width context budget
  let sizes := basis.map List.length
  let total := sizes.foldl (· + ·) 0
  let longest := sizes.foldl Nat.max 0
  spend budget ((total + entries.length + 1) * w)
  if !divideSupported p n context.order basis entries then return none
  let some columns := divideColumns n context.order basis entries | return none
  if !entries.isEmpty then exponent budget (divisionExponent context.order basis entries)
  let targets := entries.foldl (fun t e => t + sizes[e.1]?.getD 0 + sizes[e.2.1]?.getD 0) 0
  let monomials := monomialsUpTo n (divideDegree (basis.map (leading context.order)) entries) (2 ^ 32)
  let heapLog := Nat.log2 (monomials + 2) + 1
  let stepWork := (basis.size + 1) * w
  let pushWork := 2 * heapLog * w
  -- The packed members, the S-polynomials, the final divisor searches and one
  -- refused step: its divisor search and the translation of its reducer.
  spend budget (targets * (w + pushWork) + entries.length * stepWork + total * w +
    stepWork + longest * (w + pushWork))
  -- Unpacked and packed members, the answers, the fixed initial tables, the
  -- S-polynomial columns, and the columns and shifted member of one refused step.
  reserveBytes budget (total * (4 * n + 32) + basis.size * 64 + entries.length * 64 + n * 8 +
    divideTableBytes + (targets + longest) * (divideTermBytes + divideColumnBytes))
  let start ← get
  let steps := budget.steps - start.steps
  let work := budget.work - start.work
  let bytes := budget.allocatedBytes - start.allocatedBytes
  let caps : DivideCaps :=
    { steps := min steps divideCeiling
      pushes := min columns divideCeiling
      work := min work divideCeiling
      bytes := min bytes divideCeiling
      stepWork, pushWork
      termWork := w
      termBytes := divideTermBytes
      pushBytes := divideColumnBytes }
  let charge (counts : DivideCounts) : Work Unit := do
    let s ← get
    if s.steps + counts.steps > budget.steps then throw (.exhausted .steps)
    set { s with steps := s.steps + counts.steps }
    spend budget (counts.steps * caps.stepWork + counts.terms * caps.termWork +
      counts.pushes * caps.pushWork)
    reserveBytes budget (counts.terms * caps.termBytes + counts.pushes * caps.pushBytes)
  match h : dividesAttempt p n context.order basis entries caps with
  | some (.ok (answers, counts)) =>
    charge counts
    return some ⟨answers, dividesAttempt_some h⟩
  | some (.error (reason, counts)) =>
    charge counts
    if reason == 0 && steps ≤ divideCeiling then throw (.exhausted .steps)
    if reason == 2 && work ≤ divideCeiling then throw (.exhausted .work)
    if reason == 3 && bytes ≤ divideCeiling then throw (.exhausted .allocatedBytes)
    -- The column index, or the clamp of an allowance, bounded the call.
    return none
  | none => return none

/-- Work, bytes and steps of the divisions of a basis replay: natively by
`divideNative` where it applies, and otherwise reserved by `divisionsPortable`. -/
private def divisionsWith (context : Context) (budget : Budget) (basis : Array Polynomial)
    (sizes : Array Nat) (entries : List (Nat × Nat × Nat)) :
    Work { d // d = divideAnswers (.prime context.field.modulus.toNat) context.variables context.order
      basis (basis.map (leading context.order)) entries } := do
  match ← divideNative context budget basis entries with
  | some d => return d
  | none => divisionsPortable context budget basis sizes entries

/-- Validate all literal data, replay both containments once, and reserve the
remaining pure checks. Returns both containment answers. -/
private def prepare (context : Context) (budget : Budget) (packed : Bool)
    (generators basis : Array Polynomial) (certificate : Basis) (known : Option Divisions) :
    Work ({ b // checkContainment (.prime context.field.modulus.toNat) context.variables generators
        basis certificate.forward = b } ×
      { b // checkContainment (.prime context.field.modulus.toNat) context.variables basis
        generators certificate.backward = b } ×
      { d // d = divideAnswers (.prime context.field.modulus.toNat) context.variables context.order
        basis (basis.map (leading context.order)) (divisions certificate.pairs) }) := do
  let initial ← get
  for i in [:generators.size] do Arithmetic.validate context budget i generators[i]!
  for f in basis do witness context budget f
  let validated ← get
  spend budget ((validated.work-initial.work)*3)
  let beforeForward ← get
  let forward ← containment context budget packed generators basis certificate.forward
  spend budget ((← get).nodes-beforeForward.nodes)
  let beforeBackward ← get
  let backward ← containment context budget packed basis generators certificate.backward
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
    | .divide i j _ =>
      if i ≥ basis.size || j ≥ basis.size then throw .rejected
      -- The S-polynomial, and the quotient row checked after the division.
      let target := sizes[i]! + sizes[j]!
      spend budget ((target + 1) * width * 8)
      reserve budget context.variables (3 * target)
      reserveBytes budget ((target + 1) * context.variables * 96)
  let divided ← match known with
    | none => divisionsWith context budget basis sizes (divisions certificate.pairs)
    | some d =>
      -- The comparison reads the decided basis and pairs once.
      spend budget ((sizes.foldl (· + ·) 0 + certificate.pairs.length + 1) * width)
      if h : d.p = context.field.modulus.toNat ∧ d.n = context.variables ∧ d.order = context.order ∧
          d.basis = basis ∧ d.pairs = certificate.pairs then
        pure ⟨d.answers, by
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
          rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₅]
          exact d.eq⟩
      else divisionsWith context budget basis sizes (divisions certificate.pairs)
  return (forward, backward, divided)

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
  /-- Division answers already decided by the caller (`Divisions`). -/
  known : Option Divisions := none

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
Boolean predicate runs on the replayed values. Retrying charges the repeated preflight.
`packed := false` disables native packed containment replay (division
entries are always divided natively where supported); the result is the
same. -/
def resumeWith (budget : Budget) (initial : State) (packed : Bool := true) : Result := Id.run do
  if initial.context.variables > budget.variables then return .exhausted .variables initial
  match checkUsage budget initial.usage with
  | .error e => return failure initial e
  | .ok _ => pure ()
  let (result,usage) := (prepare initial.context budget packed initial.generators initial.basis
    initial.certificate initial.known).run { initial.usage with nodes := initial.nodeBase, pairs := initial.pairBase }
  let state := { initial with usage }
  match result with
  | .error e => return failure state e
  | .ok (forward, backward, divided) =>
    let context := initial.context
    let C := Coefficients.prime context.field.modulus.toNat
    if h : (forward.1 && backward.1 && checkShape context.order initial.basis &&
        checkPairsFrom C context.variables context.order initial.basis initial.certificate.pairs
          divided.1) = true then
      return .checked (.ofCertificate initial.context initial.generators initial.basis
        initial.certificate (by
          simp only [checkBasis, Setting.checkBasis, Context.setting, Certificate.containment_eq,
            forward.2, backward.2]
          rw [checkPairsFrom_eq _ _ _ _ _ divided.2] at h
          simpa only [Packed.checkPairs_eq] using h)) usage
    else return .rejected usage

/-- Check a literal witness with caller-supplied cumulative parent counters.
The caller is responsible for preserving that parent accounting. Division
answers in `known`, which the caller has already charged, are used when they
are for this basis and these pairs. -/
def verifyFrom (context : Context) (budget : Budget) (generators basis : Array Polynomial)
    (certificate : Basis) (usage : Usage) (packed : Bool := true) (known : Option Divisions := none) :
    Result :=
  resumeWith budget ⟨context,generators,basis,certificate,usage,usage.nodes,usage.pairs,known⟩ packed

def verifyWith (context : Context) (budget : Budget) (generators basis : Array Polynomial)
    (certificate : Basis) (packed : Bool := true) : Result :=
  verifyFrom context budget generators basis certificate {} packed

end Hex.Groebner.Certificate.BasisVerification
