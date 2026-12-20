/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Producer.Compute

public section

/-! # S-pair witnesses from one shared reduction matrix

Every S-pair that needs an explicit quotient row is reduced against a single
Macaulay matrix built once for the whole basis, instead of re-forming the
divisor products for each pair. Symbolic preprocessing starts from the
monomials that survive in some S-polynomial and gives every reachable monomial
the reducer `x^shift · gₖ` of the first basis member `gₖ` whose leading
monomial divides it. Columns are the reachable monomials in descending order;
each S-polynomial is then reduced in a dense accumulator by the reducer of its
largest nonzero column, recording the coefficient as its quotient term.

This is the same division as the one-pair-at-a-time reduction: the largest
remaining monomial is always reduced by the first dividing basis member, so the
quotient rows are unchanged. Only the products are shared across pairs.
Exponent widths are checked on the terms of the S-polynomial halves and of the
reducers the division applies, the same terms the one-pair reduction forms.
Reducers that preprocessing builds but no division applies cost work and
allocation only. Their number is capped by a multiple of the surviving
S-polynomial support, and their cost by half of the remaining allowances,
since a term that cancels during division can start an arbitrarily long chain
of unused reducers; past either cap, and for exponent
allowances wider than a machine word, each S-polynomial is divided on its own
by `divideOne`, with the same result. The witnesses remain untrusted; the
replay checker validates every quotient row. -/

namespace Hex.Groebner.Producer
open Certificate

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
LCM `l`, to zero by the basis on its own, returning its nonzero quotient rows.
This is the fallback of `pairWitnesses` when the shared matrix is not built. The dividend
is an ordered map, so each step costs one divisor product instead of a merge
with the whole dividend. Divisor selection is the first dividing head, as in
`Certificate.Division`. -/
private def divideOne (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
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

/-- Rows `x^shift · basis[k]` of the shared matrix with flat column and
coefficient storage. Columns are numbered in insertion order until they are
sorted. -/
private structure Shared where
  columns : Std.HashMap (List Nat) Nat := {}
  monomials : Array (List Nat) := #[]
  rows : Std.HashMap (Nat × List Nat) Nat := {}
  member : Array Nat := #[]
  shift : Array (List Nat) := #[]
  start : Array Nat := #[0]
  /-- Column of each row's leading monomial `m`. -/
  lead : Array Nat := #[]
  cols : Array Nat := #[]
  coefs : Array Nat := #[]

/-- The row of `m / lm(basis[k]) · basis[k]`, built once per `(k, m)`. Its
translated exponent lists, shift, flat entries and new columns are charged
before construction. -/
private def row (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (exps : Array (List Nat)) (lengths : Array Nat) (shared : Shared) (k : Nat) (m : List Nat) :
    Certificate.Work (Shared × Nat) := do
  let width := (context.variables+1)*(budget.exponentBits/64+3)
  spend budget width
  if let some r := shared.rows[(k,m)]? then return (shared,r)
  let g := basis[k]!
  let length := lengths[k]!
  spend budget ((length+1)*width)
  reserve budget context.variables length
  reserveBytes budget (64+length*32+context.variables*16)
  checkAddress (64+(shared.cols.size+length)*16)
  checkAddress (64+(shared.monomials.size+length)*16)
  let shift := difference m exps[k]!
  let mut shared := shared
  for (t,a) in g do
    let e := t.zipWith (· + ·) shift
    let c ← match shared.columns[e]? with
      | some c => pure c
      | none =>
        reserveBytes budget 48
        let c := shared.monomials.size
        shared := { shared with columns := shared.columns.insert e c, monomials := shared.monomials.push e }
        pure c
    shared := { shared with cols := shared.cols.push c, coefs := shared.coefs.push a }
  let r := shared.member.size
  checkAddress (64+(r+1)*16)
  return ({ shared with
    rows := shared.rows.insert (k,m) r
    member := shared.member.push k
    shift := shared.shift.push shift
    start := shared.start.push shared.cols.size
    lead := shared.lead.push (shared.columns[m]?.getD 0) },r)

/-- `acc += c · row` over the flat entries `[t, stop)`, also returning the
largest column touched. -/
private def axpy (p c : Nat) (cols coefs : Array Nat) (stop : Nat) (acc : Array Nat) (high t : Nat) :
    Array Nat × Nat :=
  if t < stop then
    let col := cols[t]!
    axpy p c cols coefs stop (acc.set! col ((acc[col]!+c*coefs[t]!) % p)) (max high col) (t+1)
  else (acc,high)
termination_by stop-t

/-- The first column at or after `x` and at most `high` with a nonzero entry,
or `high+1`. -/
private def seek (acc : Array Nat) (high x : Nat) : Nat :=
  if x ≤ high then
    if acc[x]! != 0 then x else seek acc high (x+1)
  else x
termination_by high+1-x

/-- Append to `out` the columns `[t, stop)` of `cols` whose entry in `acc` is
nonzero and that are not yet `seen`, clearing those entries of `acc`. -/
private def surviving (cols : Array Nat) (stop : Nat) (acc : Array Nat) (seen : Array Bool)
    (out : Array Nat) (t : Nat) : Array Nat × Array Bool × Array Nat :=
  if t < stop then
    let col := cols[t]!
    if acc[col]! != 0 then
      if seen[col]! then surviving cols stop (acc.set! col 0) seen out (t+1)
      else surviving cols stop (acc.set! col 0) (seen.set! col true) (out.push col) (t+1)
    else surviving cols stop acc seen out (t+1)
  else (acc,seen,out)
termination_by stop-t

/-- Width-check the columns of row `r` not yet checked, as the one-pair
reduction checks every term of every product it forms. -/
private def checkRow (budget : Budget) (monomials : Array (List Nat)) (cols : Array Nat)
    (start : Array Nat) (rowChecked colChecked : Array Bool) (r : Nat) :
    Certificate.Work (Array Bool × Array Bool) := do
  if rowChecked[r]! then return (rowChecked,colChecked)
  spend budget (start[r+1]!-start[r]!+1)
  let mut colChecked := colChecked
  for t in [start[r]!:start[r+1]!] do
    let col := cols[t]!
    if !colChecked[col]! then
      for x in monomials[col]! do Certificate.exponent budget x
      colChecked := colChecked.set! col true
  return (rowChecked.set! r true,colChecked)

/-- Quotient rows for the S-polynomials of `targets`, each `(i, j, lcm)`, of a
canonical monic basis with leading monomials `exps`. -/
private def reduceShared (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (exps : Array (List Nat)) (targets : Array (Nat × Nat × List Nat)) :
    Certificate.Work (Option (Array (List (Nat × Certificate.Polynomial)))) := do
  if targets.isEmpty then return some #[]
  let p := context.field.modulus.toNat
  let s := basis.size
  let width := (context.variables+1)*(budget.exponentBits/64+3)
  let mut lengths : Array Nat := Array.emptyWithCapacity s
  for g in basis do lengths := lengths.push (← Arithmetic.size budget g)
  -- Both halves of every S-polynomial.
  let mut shared : Shared := {}
  let mut halves : Array (Nat × Nat) := Array.emptyWithCapacity targets.size
  for (i,j,l) in targets do
    let (next,a) ← row context budget basis exps lengths shared i l
    let (next,b) ← row context budget basis exps lengths next j l
    shared := next
    halves := halves.push (a,b)
  -- Preprocessing starts from the monomials that survive in some
  -- S-polynomial, so cancelled terms get no reducer.
  let initial := shared.monomials.size
  checkAddress (64+initial*16)
  reserveBytes budget (64+initial*24)
  let mut scratch := Array.replicate initial 0
  let mut seen := Array.replicate initial false
  let mut work : Array Nat := #[]
  for (a,b) in halves do
    let sa := shared.start[a]!
    let ea := shared.start[a+1]!
    let sb := shared.start[b]!
    let eb := shared.start[b+1]!
    spend budget (2*(ea-sa+eb-sb)+1)
    reserveBytes budget ((ea-sa+eb-sb)*16)
    (scratch,_) := axpy p 1 shared.cols shared.coefs ea scratch 0 sa
    (scratch,_) := axpy p (p-1) shared.cols shared.coefs eb scratch 0 sb
    (scratch,seen,work) := surviving shared.cols ea scratch seen work sa
    (scratch,seen,work) := surviving shared.cols eb scratch seen work sb
  -- Every queued column gets the reducer of its first dividing leading
  -- monomial, and every column of that reducer is queued in turn. Reducers
  -- are built speculatively, before any division needs them, so their number
  -- is capped by a multiple of the surviving S-polynomial support, and their
  -- cost by half of the work, term and byte allowances still remaining;
  -- beyond either cap the caller divides each S-polynomial on its own.
  let cap := 4*work.size+4096
  let before ← get
  let half (limit used : Nat) : Nat := used+(limit-used)/2
  spend budget ((work.size+1)*width)
  reserveBytes budget (work.size*48+64)
  let mut queued : Std.HashSet Nat := {}
  for col in work do queued := queued.insert col
  let mut pivots : Std.HashMap Nat Nat := {}
  let mut next := 0
  while next < work.size do
    let col := work[next]!
    next := next+1
    spend budget (s*width)
    let m := shared.monomials[col]!
    let mut divisor := none
    for k in [:s] do
      if Certificate.divides exps[k]! m then
        divisor := some k
        break
    let some k := divisor | continue
    if pivots.size ≥ cap then return none
    let now ← get
    if now.work > half budget.work before.work ||
        now.allocatedTerms > half budget.allocatedTerms before.allocatedTerms ||
        now.allocatedBytes > half budget.allocatedBytes before.allocatedBytes then
      return none
    let (updated,r) ← row context budget basis exps lengths shared k m
    shared := updated
    pivots := pivots.insert col (r+1)
    let first := shared.start[r]!
    let stop := shared.start[r+1]!
    spend budget (stop-first+1)
    reserveBytes budget ((stop-first)*48+48)
    for t in [first:stop] do
      let c := shared.cols[t]!
      if !queued.contains c then
        queued := queued.insert c
        work := work.push c
  -- Columns in descending order, largest monomial first. Merge sort makes at
  -- most `n (log n + 1)` comparisons, each charged as in `Arithmetic.leading`.
  let n := shared.monomials.size
  let compares := (n+1)*(n.log2+1)
  spend budget (compares*(5*context.variables+1)*(budget.exponentBits/64+2))
  reserveBytes budget (n*48+64+compares*context.variables*96)
  checkAddress (64+n*16)
  let monomials := shared.monomials
  let sorted := ((List.range n).mergeSort fun a b =>
    Certificate.compare context.order monomials[a]! monomials[b]! != .lt).toArray
  spend budget (3*n+shared.cols.size+shared.lead.size+1)
  reserveBytes budget ((3*n+shared.cols.size+shared.lead.size)*8)
  let mut rank := Array.replicate n 0
  for r in [:n] do
    rank := rank.set! sorted[r]! r
  let pivot := sorted.map (pivots.getD · 0)
  let monomials := sorted.map (monomials[·]!)
  let cols := shared.cols.map (rank[·]!)
  let lead := shared.lead.map (rank[·]!)
  let coefs := shared.coefs
  let start := shared.start
  let member := shared.member
  let shifts := shared.shift
  -- Reduce each S-polynomial in a dense accumulator that returns to zero.
  let rowCount := member.size
  checkAddress (64+n*16)
  checkAddress (64+rowCount*16)
  checkAddress (64+s*16)
  reserveBytes budget ((2*n+rowCount)*8+64)
  let mut acc := Array.replicate n 0
  let mut rowChecked := Array.replicate rowCount false
  let mut colChecked := Array.replicate n false
  let mut rows : Array (List (Nat × Certificate.Polynomial)) := Array.emptyWithCapacity targets.size
  for (a,b) in halves do
    reserveBytes budget (64+s*8)
    let mut quotients : Array Certificate.Polynomial := Array.replicate s []
    let mut low := n
    let mut high := 0
    for (r,c) in [(a,1),(b,p-1)] do
      (rowChecked,colChecked) ← checkRow budget monomials cols start rowChecked colChecked r
      spend budget (start[r+1]!-start[r]!+1)
      (acc,high) := axpy p c cols coefs (start[r+1]!) acc high (start[r]!)
      low := min low lead[r]!
    -- Each scanned column is charged before the scan reaches it.
    spend budget (high+1-low)
    let mut x := low
    while x ≤ high do
      x := seek acc high x
      if x > high then break
      let v := acc[x]!
      Certificate.step budget
      let r := pivot[x]!
      if r == 0 then throw .rejected
      let r := r-1
      reserve budget 0 1
      (rowChecked,colChecked) ← checkRow budget monomials cols start rowChecked colChecked r
      spend budget (start[r+1]!-start[r]!+1)
      let previous := high
      (acc,high) := axpy p (p-v) cols coefs (start[r+1]!) acc high (start[r]!)
      spend budget (high-previous)
      -- A canonical monic reducer clears its own leading column.
      if acc[x]! != 0 then throw .rejected
      quotients := quotients.modify member[r]! ((shifts[r]!,v) :: ·)
      x := x+1
    let mut sparse : List (Nat × Certificate.Polynomial) := []
    for k' in [:s] do
      let k := s-1-k'
      if !quotients[k]!.isEmpty then
        sparse := (k,← Arithmetic.canonicalize context budget quotients[k]!) :: sparse
    rows := rows.push sparse
  return some rows

/-- S-pair justifications for a proposed reduced basis. Pairs are visited in
increasing LCM order. Coprime pairs need no entry; a pair is justified by the
chain criterion when some middle element's leading monomial divides its LCM
and both of its pairs are already justified. Every other pair is left to the
checker's own division (`Pair.divide`, with the step allowance as its fuel)
when `divide` holds and the divisions lie in the checker's native range
(`divideSupported`); otherwise division of its S-polynomial gives a sparse
quotient row, computed for all such pairs at once by `reduceShared`. The basis
must be canonical (as `Arithmetic.validate` establishes on the candidate path);
a non-monic leading term is rejected, and so is a division that does not reach
zero, except that a division entry is not run here unless `confirm` holds;
the answers of the divisions run here are returned for replay to reuse.
Entries remain untrusted. -/
def pairWitnessesWith (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (divide : Bool := true) (confirm : Bool := false) :
    Certificate.Work (List Certificate.Pair × Option Certificate.Divisions) := do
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
  -- Merge sort is `O(c log c)` comparisons even when many LCMs are equal;
  -- each comparison is charged as in `Arithmetic.leading`.
  let compares := (count+1)*(count.log2+1)
  spend budget (compares*(5*context.variables+1)*(budget.exponentBits/64+2))
  reserveBytes budget (count*48+64+compares*context.variables*96)
  let sorted := candidates.toList.mergeSort fun a b => Certificate.compare context.order a.1 b.1 != .gt
  checkAddress (64+s*s*8)
  reserveBytes budget (s*s*8+64)
  let mut table := Array.replicate (s*s) false
  -- `none` marks a pair whose quotient row comes from `targets`, in order.
  let mut chosen : Array (Option Certificate.Pair) := Array.emptyWithCapacity count
  let mut targets : Array (Nat × Nat × List Nat) := #[]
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
    | some k => chosen := chosen.push (some (.chain i j k))
    | none =>
      chosen := chosen.push none
      targets := targets.push (i,j,l)
    table := (table.set! (i*s+j) true).set! (j*s+i) true
  let entries := targets.toList.map fun (i, j, _) => (i, j, budget.steps)
  -- The range check reads every member and target once.
  if divide then spend budget ((basis.foldl (fun t f => t + f.length) 0 + targets.size + 1) * width)
  if divide && Certificate.divideSupported context.field.modulus.toNat context.variables context.order
      basis entries then
    let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity count
    let mut next := 0
    for entry in chosen do
      match entry with
      | some pair => pairs := pairs.push pair
      | none =>
        let (i,j,_) := targets[next]!
        pairs := pairs.push (.divide i j budget.steps)
        next := next+1
    let result := pairs.toList
    if !confirm then return (result, none)
    -- The divisions run here, so that a candidate whose S-polynomial does not
    -- reduce to zero is rejected; their answers are handed to replay.
    match ← BasisVerification.divideNative context budget basis (Certificate.divisions result) with
    | some d =>
      if d.1.any (· == false) then throw .rejected
      return (result, some ⟨_, _, _, basis, result, d.1, d.2⟩)
    | none => pure ()
  -- Coordinates wider than a machine word share hash codes, so the shared
  -- matrix's monomial table is used only within the default width.
  let shared ← if budget.exponentBits ≤ 64 then reduceShared context budget basis exps targets
    else pure none
  let rows ← match shared with
    | some rows => pure rows
    | none => targets.mapM fun (i,j,l) => divideOne context budget basis exps i j l
  let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity count
  let mut next := 0
  for entry in chosen do
    match entry with
    | some pair => pairs := pairs.push pair
    | none =>
      let (i,j,_) := targets[next]!
      pairs := pairs.push (.reduce i j rows[next]!)
      next := next+1
  return (pairs.toList, none)

/-- `pairWitnessesWith` without the division answers. -/
def pairWitnesses (context : Context) (budget : Budget) (basis : Array Certificate.Polynomial)
    (divide : Bool := true) (confirm : Bool := false) : Certificate.Work (List Certificate.Pair) :=
  (·.1) <$> pairWitnessesWith context budget basis divide confirm

end Hex.Groebner.Producer
