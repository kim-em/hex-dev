/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Producer.Compute

public section

namespace Hex.Groebner.Producer
open Certificate

private def childBudget (budget : Budget) (usage : Usage) : Budget := { budget with
  work := budget.work-usage.work
  allocatedBytes := budget.allocatedBytes-usage.allocatedBytes
  allocatedTerms := budget.allocatedTerms-usage.allocatedTerms
  steps := budget.steps-usage.steps
  nodes := budget.nodes-usage.nodes
  pairs := budget.pairs-usage.pairs }

private def chargeChild (usage : Usage) : Certificate.Work Unit := do
  modify fun s => { s with
    work := s.work+usage.work
    allocatedBytes := s.allocatedBytes+usage.allocatedBytes
    allocatedTerms := s.allocatedTerms+usage.allocatedTerms
    steps := s.steps+usage.steps
    nodes := s.nodes+usage.nodes
    pairs := s.pairs+usage.pairs
    maxExponentBits := max s.maxExponentBits usage.maxExponentBits }

private def divide (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (target : Certificate.Polynomial) : Certificate.Work (Array Certificate.Polynomial) := do
  let remaining := childBudget budget (← get)
  let result := Certificate.Division.computeWith context remaining basis target
  let value ← match result with
    | .candidate value usage => chargeChild usage; pure value
    | .invalid i usage => chargeChild usage; throw (.invalid i)
    | .exhausted resource state => chargeChild state.usage; throw (.exhausted resource)
    | .address state => chargeChild state.usage; throw .address
    | .internal usage => chargeChild usage; throw .arithmetic
  spend budget 1
  if !value.remainder.isEmpty then throw .rejected
  return value.quotients

private def node (budget : Budget) (nodes : Array Certificate.Node) (value : Certificate.Node) :
    Certificate.Work (Array Certificate.Node) := do
  spend budget 1
  let used ← get
  if used.nodes ≥ budget.nodes then throw (.exhausted .nodes)
  modify fun s => { s with nodes := s.nodes+1 }
  reserveBytes budget 64
  checkAddress (64+(nodes.size+1)*16)
  return nodes.push value

/-- Express each target as a combination of `basis` by exact division, sharing
one generator node per basis member. Every remainder must be zero. -/
def containment (context : Context) (budget : Budget) (basis targets : Array Certificate.Polynomial) :
    Certificate.Work Certificate.Containment := do
  let mut nodes : Array Certificate.Node := #[]
  checkAddress (64+basis.size*16)
  reserveBytes budget (64+basis.size*8)
  let mut sources := Array.replicate basis.size 0
  if !targets.isEmpty then nodes ← node budget nodes .zero
  let zeroRoot := nodes.size-1
  checkAddress (64+targets.size*16)
  reserveBytes budget (64+targets.size*8)
  let mut roots := Array.emptyWithCapacity targets.size
  for target in targets do
    let cofactors ← divide context budget basis target
    let mut root := zeroRoot
    for i in [:cofactors.size] do
      spend budget 1
      if !cofactors[i]!.isEmpty then
        let source ← if sources[i]! != 0 then pure (sources[i]!-1) else do
          let source := nodes.size
          nodes ← node budget nodes (.generator i)
          sources := sources.set! i (source+1)
          pure source
        let product := nodes.size
        nodes ← node budget nodes (.multiply cofactors[i]! source)
        nodes ← node budget nodes (.add root product)
        root := nodes.size-1
    roots := roots.push root
  spend budget nodes.size
  reserveBytes budget (nodes.size*24)
  return ⟨nodes.toList,roots⟩

/-- Sort key of a monomial for a reduction whose monomials all have total
degree below `bound`. In a graded order every exponent is then below `bound`,
so the degree and exponents, in the order's comparison direction, are packed as
digits of one number; lex and block orders keep the exponent list. -/
private def key (order : TermOrder) (bound : Nat) (e : List Nat) : Nat × List Nat :=
  match order with
  | .lex | .block .. => (0,e)
  | .grlex => (e.foldl (fun n x => n*bound+x) e.sum,[])
  | .grevlex => (e.foldr (fun x n => n*bound+(bound-1-x)) e.sum,[])

/-- Key comparison. Block-order keys are exponent lists compared in the order
itself, since block monomials below the LCM need not have bounded degree. -/
private def compareKey (order : TermOrder) (a b : Nat × List Nat) : Ordering :=
  (Ord.compare a.1 b.1).then <| match order with
    | .block .. => Certificate.compare order a.2 b.2
    | _ => Hex.MvPoly.Kernel.expCmp a.2 b.2

/-- Ordered dividend for S-pair reduction, keyed by `key`, largest monomial
last; values are the exponents and coefficient. -/
private abbrev Terms (context : Context) :=
  Std.TreeMap (Nat × List Nat) (List Nat × Nat) (compareKey context.order)

/-- Add `c * x^shift * g` to the dividend, dropping cancelled terms. Every
shifted exponent width is checked, as in `Arithmetic.multiply`, including for
terms that cancel. -/
private def addScaled (context : Context) (budget : Budget) (bound : Nat) (acc : Terms context)
    (c : Nat) (shift : List Nat) (g : Certificate.Polynomial) : Certificate.Work (Terms context) := do
  let p := context.field.modulus.toNat
  let mut acc := acc
  for (e,a) in g do
    let e := e.zipWith (· + ·) shift
    for x in e do Certificate.exponent budget x
    acc := acc.alter (key context.order bound e) fun
      | none => some (e,c*a % p)
      | some (_,w) => let v := (w+c*a) % p; if v == 0 then none else some (e,v)
  return acc

/-- Reduce the S-polynomial of basis members `i` and `j`, whose monic heads have
LCM `l`, to zero by the basis, returning its nonzero quotient rows. The dividend
is an ordered map, so each step costs one divisor product instead of a merge
with the whole dividend. Divisor selection is the first dividing head, as in
`Certificate.Division`. -/
private def reduceSparse (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (exps : Array (List Nat)) (i j : Nat) (l : List Nat) :
    Certificate.Work (List (Nat × Certificate.Polynomial)) := do
  let p := context.field.modulus.toNat
  let s := basis.size
  let width := (context.variables+1)*(budget.exponentBits/64+3)
  let charge (n size : Nat) : Certificate.Work Unit := do
    -- One packed-key comparison per tree level for each inserted term.
    spend budget ((n+1)*(size.log2+2)*width)
    reserve budget context.variables n
  let initial := basis[i]!.length+basis[j]!.length
  charge initial initial
  let bound := l.sum+1
  let mut active : Terms context := {}
  active ← addScaled context budget bound active 1 (difference l exps[i]!) basis[i]!
  active ← addScaled context budget bound active (p-1) (difference l exps[j]!) basis[j]!
  checkAddress (64+s*16)
  reserveBytes budget (64+s*8)
  let mut quotients : Array Certificate.Polynomial := Array.replicate s []
  -- `Certificate.step` enforces the step allowance; one extra iteration
  -- observes an empty dividend after the last permitted step.
  for _ in [:budget.steps+1] do
    match active.maxEntry? with
    | none => break
    | some (_,e,c) =>
      Certificate.step budget
      spend budget (s*width)
      let mut divisor := none
      for k in [:s] do
        if Certificate.divides exps[k]! e then
          divisor := some k
          break
      let some k := divisor | throw .rejected
      let shift := difference e exps[k]!
      let g := basis[k]!
      charge (g.length+1) active.size
      active ← addScaled context budget bound active (p-c) shift g
      quotients := quotients.modify k ((shift,c) :: ·)
  if !active.isEmpty then throw (.exhausted .steps)
  let mut sparse : List (Nat × Certificate.Polynomial) := []
  for k' in [:s] do
    let k := s-1-k'
    if !quotients[k]!.isEmpty then
      sparse := (k,← Arithmetic.canonicalize context budget quotients[k]!) :: sparse
  return sparse

/-- S-pair justifications for a proposed reduced basis. Pairs are visited in
increasing LCM order. Coprime pairs need no entry; a pair is justified by the
chain criterion when some middle element's leading monomial divides its LCM
and both of its pairs are already justified; otherwise division of its
S-polynomial gives a sparse quotient row. Entries remain untrusted. -/
def pairWitnesses (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial) :
    Certificate.Work (List Certificate.Pair) := do
  let s := basis.size
  let width := (context.variables+1)*(budget.exponentBits/64+3)
  checkAddress (64+s*16)
  reserveBytes budget (64+s*8)
  let mut heads : Array (Option (List Nat × Nat)) := Array.emptyWithCapacity s
  for polynomial in basis do
    heads := heads.push (← Arithmetic.leading context budget polynomial)
  let mut exps : Array (List Nat) := Array.emptyWithCapacity s
  for head in heads do
    let some head := head | throw .rejected
    if head.2 != 1 then throw .rejected
    exps := exps.push head.1
  -- Candidate pairs with non-coprime leading monomials, and their LCMs.
  checkAddress (64+s*s*8)
  reserveBytes budget (64+s*s*8)
  spend budget (s*s*width)
  let mut candidates : Array (List Nat × Nat × Nat) := #[]
  for i in [:s] do
    for j in [i+1:s] do
      if !Certificate.coprime exps[i]! exps[j]! then
        reserveBytes budget (context.variables*16+32)
        let some l := Certificate.lcm exps[i]! exps[j]! | throw .rejected
        candidates := candidates.push (l,i,j)
  let count := candidates.size
  -- Merge sort is `O(c log c)` comparisons even when many LCMs are equal.
  spend budget ((count+1)*(count.log2+1)*width)
  reserveBytes budget (count*48+64)
  let sorted := candidates.toList.mergeSort fun a b => Certificate.compare context.order a.1 b.1 != .gt
  checkAddress (64+s*s*8)
  reserveBytes budget (s*s*8+64)
  let mut table := Array.replicate (s*s) false
  let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity count
  for (l,i,j) in sorted do
    spend budget 1
    let usage ← get
    if usage.pairs ≥ budget.pairs then throw (.exhausted .pairs)
    modify fun st => { st with pairs := st.pairs+1 }
    spend budget (s*width)
    -- An explicit scan keeps `table` uniquely referenced for the update below.
    let mut middle := none
    for k in [:s] do
      if k != i && k != j && Certificate.divides exps[k]! l &&
          (table[i*s+k]! || Certificate.coprime exps[i]! exps[k]!) &&
          (table[k*s+j]! || Certificate.coprime exps[k]! exps[j]!) then
        middle := some k
        break
    match middle with
    | some k => pairs := pairs.push (.chain i j k)
    | none =>
      let sparse ← reduceSparse context budget basis exps i j l
      pairs := pairs.push (.reduce i j sparse)
    table := (table.set! (i*s+j) true).set! (j*s+i) true
  return pairs.toList

/-- Witnesses generated directly from a supplied candidate before any F4 run:
its reverse containment and S-pair justifications, for the canonical
generators and candidate basis they were computed against. -/
structure Prepared where
  generators : Array Certificate.Polynomial
  basis : Array Certificate.Polynomial
  backward : Certificate.Containment
  pairs : List Certificate.Pair
  deriving Inhabited

/-- Charge retained witness structure once against the node and pair caps. -/
private def count (budget : Budget) (prepared : Prepared) : Certificate.Work Unit := do
  for _ in prepared.backward.nodes do
    spend budget 1
    let used ← get
    if used.nodes ≥ budget.nodes then throw (.exhausted .nodes)
    modify fun s => { s with nodes := s.nodes+1 }
  for _ in prepared.pairs do
    spend budget 1
    let used ← get
    if used.pairs ≥ budget.pairs then throw (.exhausted .pairs)
    modify fun s => { s with pairs := s.pairs+1 }

/-- Separate certificate generation from a traced F4 candidate. Quotients and
S-pair witnesses remain untrusted until complete independent basis replay.
Witnesses prepared from the same candidate polynomials and generators are
reused rather than regenerated. -/
def assemble (context : Context) (budget : Budget) (candidate : Candidate)
    (prepared : Option Prepared := none) : Certificate.Work Certificate.Basis := do
  if let some prepared := prepared then
    let mut total := 0
    for f in candidate.generators do total := total+(← Arithmetic.size budget f)
    for f in candidate.polynomials do total := total+(← Arithmetic.size budget f)
    spend budget ((total+1)*(context.variables+1))
    if prepared.generators == candidate.generators && prepared.basis == candidate.polynomials then
      count budget prepared
      return ⟨candidate.forward,prepared.backward,prepared.pairs⟩
  let backward ← containment context budget candidate.polynomials candidate.generators
  let pairs ← pairWitnesses context budget candidate.polynomials
  return ⟨candidate.forward,backward,pairs⟩

/-- Atomic certificate generation/replay continuation, retaining the separately
completed traced candidate and all consumed work/allocation. -/
structure CertState where
  private mk ::
  candidate : Candidate
  usage : Usage
  nodeBase : Nat
  pairBase : Nat
  prepared : Option Prepared := none

inductive CertResult where
  | success (basis : CheckedBasis) (usage : Usage)
  | invalid (index : Nat) (usage : Usage)
  | rejected (usage : Usage)
  | exhausted (resource : Certificate.Resource) (state : CertState)
  | address (state : CertState)
  | internal (usage : Usage)

private def failure (state : CertState) : Certificate.Error → CertResult
  | .invalid i => .invalid i state.usage
  | .rejected => .rejected state.usage
  | .exhausted resource => .exhausted resource state
  | .address => .address state
  | .arithmetic => .internal state.usage

/-- Repeated atomic generation charges repeated work, while structural caps
count the proposed certificate once. Final replay is independent of F4. -/
def resumeCertifyWith (budget : Budget) (initial : CertState) : CertResult := Id.run do
  match checkUsage budget initial.usage with
  | .error error => return failure initial error
  | .ok _ => pure ()
  let action : Certificate.Work Certificate.Basis := do
    if initial.candidate.context.variables > budget.variables then throw (.exhausted .variables)
    let mut count := 0
    for _ in initial.candidate.forward.nodes do
      spend budget 1
      count := count+1
      if initial.nodeBase+count > budget.nodes then throw (.exhausted .nodes)
    modify fun s => { s with nodes := initial.nodeBase+count }
    assemble initial.candidate.context budget initial.candidate initial.prepared
  let (result,usage) := action.run { initial.usage with nodes := initial.nodeBase,pairs := initial.pairBase }
  let state := { initial with usage }
  match result with
  | .error e => return failure state e
  | .ok certificate =>
    let replayUsage := { usage with nodes := initial.nodeBase,pairs := initial.pairBase }
    match Certificate.BasisVerification.verifyFrom state.candidate.context budget state.candidate.generators
        state.candidate.polynomials certificate replayUsage with
    | .checked basis usage => return .success basis usage
    | .invalid i usage => return .invalid i usage
    | .rejected usage => return .rejected usage
    | .exhausted resource replay => return .exhausted resource { state with usage := replay.usage }
    | .address replay => return .address { state with usage := replay.usage }
    | .internal usage => return .internal usage

def certifyFrom (budget : Budget) (candidate : Candidate) (usage : Usage)
    (prepared : Option Prepared := none) : CertResult :=
  resumeCertifyWith budget ⟨candidate,usage,usage.nodes,usage.pairs,prepared⟩

end Hex.Groebner.Producer
