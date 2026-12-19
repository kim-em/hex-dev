/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebner.NativeInstall

public section

/-! Critical pairs in a persistent leftist degree/sugar heap. Pair resolution is explicit:
the resolved chain criterion cites completed dependencies; Gebauer–Möller
installation and proper-LCM chains retain a separate deferred-obligation contract. -/

namespace Hex.Groebner
open Computation

/-- A critical pair, with stable basis indices, its actual LCM and sugar degree. -/
structure CriticalPair where
  left : Nat
  right : Nat
  lcm : Nat
  sugar : Nat
  /-- Cached scheduling key, distinct from the propagated sugar label. Queue
  installation supplies it explicitly; manually constructed pairs default to sugar. -/
  priority : Nat := sugar
  deriving Inhabited

/-- A queued critical pair: its stable basis indices, sugar degree and scheduling
key. Its LCM is interned only when the pair leaves the queue (`select`). -/
structure QueuedPair where
  left : Nat
  right : Nat
  sugar : Nat
  /-- Cached scheduling key, distinct from the propagated sugar label. Queue
  installation supplies it explicitly; manually constructed pairs default to sugar. -/
  priority : Nat := sugar
  deriving Inhabited

/-- Persistent leftist heap. Cached rank bounds the right spine; cached count
makes queue bounds constant-time. Checkpoints share untouched subtrees. -/
inductive PairHeap where
  | empty
  | node (rank count : Nat) (pair : QueuedPair) (left right : PairHeap)
  deriving Inhabited

namespace PairHeap

/-- Outstanding pair count, cached at each node. -/
def size : PairHeap → Nat
  | .empty => 0
  | .node _ count _ _ _ => count

/-- Whether no critical pair remains. -/
def isEmpty : PairHeap → Bool
  | .empty => true
  | .node .. => false

/-- Least pair, when present. -/
def first? : PairHeap → Option QueuedPair
  | .empty => none
  | .node _ _ pair _ _ => some pair

private def rank : PairHeap → Nat
  | .empty => 0
  | .node rank _ _ _ _ => rank

private def branch (pair : QueuedPair) (a b : PairHeap) : PairHeap :=
  let count := a.size + b.size + 1
  if rank a ≥ rank b then .node (rank b + 1) count pair a b
  else .node (rank a + 1) count pair b a

private def before (a b : QueuedPair) : Bool :=
  a.priority < b.priority || (a.priority == b.priority &&
    (a.left < b.left || (a.left == b.left && a.right < b.right)))

/-- Meld visits only the right spines. It preserves sharing with saved
checkpoints instead of copying the outstanding pair array. -/
def meld (a b : PairHeap) : PairHeap :=
  match a, b with
  | .empty, b => b
  | a, .empty => a
  | .node ra ca x left right, .node rb cb y left' right' =>
    if before x y then branch x left (meld right (.node rb cb y left' right'))
    else branch y left' (meld (.node ra ca x left right) right')
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; omega

end PairHeap

/-- A set of pairs of natural numbers as bit rows: `(i, j)` is bit `i % 8` of
byte `i / 8` of row `j`. Rows grow on demand, and `size` counts the distinct
pairs inserted. Inserting into an unshared set updates one row in place. -/
structure PairSet where
  rows : Array ByteArray := #[]
  size : Nat := 0

namespace PairSet

instance : EmptyCollection PairSet := ⟨⟨#[], 0⟩⟩

open Native.Install (bit mark)

/-- Whether `k` is in the set. -/
def contains (s : PairSet) (k : Nat × Nat) : Bool :=
  bit (s.rows.getD k.2 .empty) k.1

instance : Membership (Nat × Nat) PairSet := ⟨fun s k => s.contains k = true⟩

/-- Whether no pair has been inserted. -/
def isEmpty (s : PairSet) : Bool := s.size == 0

/-- Add `k`. The row is taken out of the row array while it is updated, so an
unshared set updates it in place. -/
def insert (s : PairSet) (k : Nat × Nat) : PairSet :=
  if s.contains k then s else
  let rows := if k.2 < s.rows.size then s.rows
    else s.rows ++ Array.replicate (k.2 + 1 - s.rows.size) ByteArray.empty
  let row := rows.getD k.2 .empty
  let rows := rows.set! k.2 ByteArray.empty
  ⟨rows.set! k.2 (mark row k.1), s.size + 1⟩

/-- Insert `(i, j)` for every set bit `i < bound` of `row`, in increasing order. -/
def insertBits (s : PairSet) (j : Nat) (row : ByteArray) : Nat → PairSet
  | 0 => s
  | bound + 1 =>
    let s := insertBits s j row bound
    if bit row bound then s.insert (bound, j) else s

/-- Add `(i, j)` for every set bit `i` of `row`, of which there are `count`.
When row `j` is still empty, `row` becomes row `j` as it stands. -/
def insertRow (s : PairSet) (j : Nat) (row : ByteArray) (count : Nat) : PairSet :=
  if (s.rows.getD j .empty).size == 0 then
    let rows := if j < s.rows.size then s.rows
      else s.rows ++ Array.replicate (j + 1 - s.rows.size) ByteArray.empty
    ⟨rows.set! j row, s.size + count⟩
  else insertBits s j row (8 * row.size)

end PairSet

/-- Priority-ordered queue plus completed pair obligations. Pairs omitted by GM
retain implicit dependencies on retained pairs; they are deliberately absent
from `resolved`. Retirement also leaves future pairs ungenerated. A complete
producer proof must cover queued, completed, installation-omitted and
retirement-omitted pairs. -/
structure PairQueue where
  heap : PairHeap := .empty
  resolved : PairSet := ∅
  /-- Stable indices eligible for future pairs. Retired polynomials and existing
  obligations remain in their original basis and queue positions. -/
  active : Array Nat := #[]
  /-- The leading monomials of `active`, position by position. -/
  leads : Array Nat := #[]
  /-- First basis index not yet considered for GM eligibility. This remains
  unchanged during Buchberger installation; a later GM call fills the gap. -/
  frontier : Nat := 0
  /-- The mean number of terms per row of the last Macaulay matrix
  (`SymbolicMatrix.density`), recorded by the F4 drivers. -/
  density : Option Nat := none

namespace PairQueue

/-- Canonical unordered pair key. -/
def key (i j : Nat) : Nat × Nat := (min i j, max i j)

/-- Record a resolved obligation. The logarithmic comparison bound of a balanced
tree of the resolved pairs is charged, even when the key is already present. -/
def resolve (limits : Limits) (queue : PairQueue) (i j : Nat) : Computation PairQueue := do
  spend limits (4 * (queue.resolved.size + 2).log2)
  return { queue with resolved := queue.resolved.insert (key i j) }

/-- Persistent heap insertion is logarithmic in the outstanding pair count. -/
def push (limits : Limits) (queue : PairQueue) (pair : QueuedPair) : Computation PairQueue := do
  spend limits (queue.heap.size.log2 + 2)
  return { queue with heap := queue.heap.meld (.node 1 1 pair .empty .empty) }

/-- Remove the least priority pair, sharing all untouched checkpoint subtrees. -/
def pop (limits : Limits) (queue : PairQueue) : Computation (Option QueuedPair × PairQueue) := do
  match queue.heap with
  | .empty => return (none, queue)
  | .node _ count pair left right =>
    spend limits (2 * (count.log2 + 2))
    return (some pair, { queue with heap := left.meld right })

/-- The basis of a round's reducer index. Under a degree-compatible order
(`grlex`, `grevlex`) it is the basis with every retired element, one below
`frontier` that is not active, replaced by the zero polynomial: the leading
monomial of a retired element is a multiple of an active one's, so a reducer
index of the result finds a reducer for every monomial a basis element divides,
as the trie of the whole basis does, without the retired elements' leaves.
Under other orders it is the whole basis: there the degree of a pair does not
follow the order, a retired element's pairs with the active elements dividing
it are often still queued, and reducing by the retired element supplies those
reductions early. -/
def restrict (context : Context) (limits : Limits) (queue : PairQueue)
    (basis : Array BasisElement) : Computation (Array BasisElement) := do
  match context.order with
  | .grlex | .grevlex =>
    spend limits (basis.size + queue.active.size + 1)
    let live := basis.mapIdx fun i g => if queue.frontier ≤ i then g else ⟨{}, 0⟩
    return queue.active.foldl (fun out i => out.set! i basis[i]!) live
  | _ => return basis

private def coprime (table : MonomialTable) (a b : Nat) : Bool := Id.run do
  if table.mask a &&& table.mask b == 0 then return true
  for i in [:table.arity] do
    if table.exponent a i != 0 && table.exponent b i != 0 then return false
  return true

/-- The total degree of the LCM of `a` and `b`, without interning it. -/
def lcmDegree (table : MonomialTable) (a b : Nat) : Nat :=
  (List.range table.arity).foldl
    (fun d i => d + max (table.exponent a i).toNat (table.exponent b i).toNat) 0

private def installBuchberger (context : Context) (limits : Limits) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) : Computation PairQueue := do
  let mut queue := queue
  for i in [:new] do
    let state ← get
    if state.statistics.pairs ≥ limits.pairs then throw (.exhausted .pairs)
    set { state with statistics.pairs := state.statistics.pairs + 1 }
    spend limits (context.variables + 1)
    let a := basis[i]!.polynomial.monomial 0
    let b := basis[new]!.polynomial.monomial 0
    if coprime (← get).table a b then
      queue ← queue.resolve limits i new
      modify fun s => { s with statistics.productPairs := s.statistics.productPairs + 1 }
    else
      let table := (← get).table
      let degree := lcmDegree table a b
      let sugar := max (basis[i]!.sugar + degree - table.degree a)
        (basis[new]!.sugar + degree - table.degree b)
      let priority := match limits.scheduling with
        | .degree => degree
        | .sugar => sugar
      queue ← queue.push limits ⟨i, new, sugar, priority⟩
  return queue

/-- Charge the plan's considered pairs in order, as one sequential loop: the
pair allowance, the per-pair unit, the one retirement charge and the GM count
of equal-LCM duplicates. Commits all of them at once when they fit; otherwise
the plan may cover only the prefix up to the first position that cannot fit. -/
private def chargeScan (limits : Limits) (plan : Native.Install.Plan) (n unit : Nat) :
    Computation Unit := do
  let state ← get
  let retire := if plan.retire < n then plan.retire else 0
  if state.statistics.pairs + n ≤ limits.pairs && state.statistics.work + n * unit + retire ≤ limits.work then
    set { state with statistics.pairs := state.statistics.pairs + n
                     statistics.work := state.statistics.work + n * unit + retire
                     statistics.gmPairs := state.statistics.gmPairs + plan.duplicates }
    return
  for p in [:n] do
    let state ← get
    if state.statistics.pairs ≥ limits.pairs then throw (.exhausted .pairs)
    let work := state.statistics.work + unit
    if work > limits.work then
      set { state with statistics.pairs := state.statistics.pairs + 1 }
      throw (.exhausted .work)
    set { state with statistics.pairs := state.statistics.pairs + 1, statistics.work := work }
    if p == plan.retire then spend limits p
    if plan.flags[p]! &&& 2 != 0 then
      modify fun s => { s with statistics.gmPairs := s.statistics.gmPairs + 1 }

/-- Resolve every product pair of `new` at once: they all lie in row `new`.
Charges the row length plus a logarithmic set charge. -/
private def resolveRow (limits : Limits) (queue : PairQueue) (new : Nat)
    (plan : Native.Install.Plan) : Computation PairQueue := do
  if plan.products == 0 then return queue
  spend limits (plan.row.size + 4 * (queue.resolved.size + 2).log2)
  modify fun s => { s with statistics.productPairs := s.statistics.productPairs + plan.products }
  return { queue with resolved := queue.resolved.insertRow new plan.row plan.products }

/-- The positions whose flag byte has bit 2 clear (the new leading monomial
does not divide theirs), with their leading monomials. -/
def keep (flags : ByteArray) (active leads : Array Nat) : Array Nat × Array Nat :=
  Nat.fold active.size (fun p _ r =>
    if flags[p]! &&& 4 == 0 then (r.1.push active[p]!, r.2.push leads[p]!) else r) (#[], #[])

/-- Install minimal new LCMs using the Gebauer–Möller strategy (Becker and
Weispfenning, algorithm UPDATE). A product pair (coprime leading monomials) is
resolved and forms no LCM group: it is neither queued nor used as a divisibility
filter. Equal LCMs of the other pairs prefer the earliest basis index.
Omitted pairs are never marked resolved: their justification can still depend
on retained pairs. Coverage uses LCM, then maximum basis index, then a final
level: zero for a retained representative, one for another equal-LCM group
member, and two plus a retirement rank for an ungenerated pair. Every index
removed from eligibility has a witness, an index whose leading monomial divides
its own, that is eligible or of smaller rank: UPDATE's removal of an old index
whose leading monomial the new one divides (witness the new index), and the
exclusion of a new index whose leading monomial an eligible one divides
(witness that index, which is smaller). Replacement along the witnesses
decreases the level; connecting obligations have smaller maximum index.
Proper-LCM chains decrease the first component, even with retired reducers.

This is UPDATE’s removal from its eligible basis set G; the polynomial arena
retains the removed entries for reduction and derivations.

In either mode, for i < j, (i,j) was considered at j's installation unless j
was installed under GM after i was removed from eligibility. Buchberger
installation never removes an index or changes an existing witness. The
drivers install indices in increasing order. `active` is ascending and lies
below `frontier`; every earlier index has been installed. `leads` caches the
leading monomials of `active`, and is rebuilt if its length disagrees. A gap
before `new` consists of indices already installed by the Buchberger route. The
helper also allows isolated installations, which alone establish no global pair
coverage. A repeated earlier installation conservatively adds all Buchberger
pairs and retains eligibility metadata; the drivers do not need this fallback.

Proper old-pair pruning is deferred to selection. Retired basis entries remain
in the basis for heap pairs and derivations; future new-pair installation
omits them, and so does the reducer index of a round (`restrict`) under `grlex`
and `grevlex`. Installation with the retiring polynomial precedes retirement, retaining
the necessary connecting obligation. A new index excluded from eligibility still
receives its pairs with every considered index, including the queued pair with
its divisor; it retires nothing.

LCMs are compared as transient exponent vectors (`Native.Install.plan`, or the
portable `Native.Install.planWith` for block orders); a product pair is found
from the cached support masks and forms no LCM. Installation interns no LCM: a
queued pair carries only its LCM degree, which the plan reports, and selection
interns the LCM when it pops the pair. All product pairs of `new` lie in row
`new` of `resolved`, which the plan builds as one bit row. Charges follow the
plan in phases: per considered pair `2 * (variables + 1)` units (bookkeeping,
then the transient LCM and its grouping probe) and the pair allowance, with the
retirement charge at the first retiring position; then one charge for the
product row, of its length plus a logarithmic set charge; the sort reservation;
and, per distinct non-product LCM in increasing order, its divisor tests
followed by any queued pair's insertion charge. The queued pairs form a
fresh heap, melded into the queue once at the end. -/
def install (context : Context) (limits : Limits) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) : Computation PairQueue := do
  if !limits.gebauerMoller then return ← installBuchberger context limits queue basis new
  let mut queue := queue
  if new < queue.frontier then return ← installBuchberger context limits queue basis new
  let mut active := queue.active
  let mut leads := if queue.leads.size == active.size then queue.leads
    else active.map fun i => basis[i]!.polynomial.monomial 0
  queue := { queue with active := #[], leads := #[] }
  spend limits (new - queue.frontier)
  for i in [queue.frontier:new] do
    active := active.push i
    leads := leads.push (basis[i]!.polynomial.monomial 0)
  let b := basis[new]!.polynomial.monomial 0
  let sugarB := basis[new]!.sugar
  let table := (← get).table
  let degreeB := table.degree b
  let n := active.size
  let unit := 2 * (context.variables + 1)
  -- Plan only a prefix the scan charges can reach, so exhaustion is observed
  -- before planning beyond it. Flags, duplicates and the first retirement are
  -- prefix-closed, and the sequential charge throws inside a truncated prefix.
  let statistics := (← get).statistics
  let fit := min (limits.pairs - statistics.pairs) ((limits.work - statistics.work) / unit)
  let planned := if fit < n then leads.extract 0 (fit + 1) else leads
  let ids := if fit < n then active.extract 0 (fit + 1) else active
  -- Block orders have no native order code and take the portable plan.
  let plan := match context.order with
    | .lex => Native.Install.plan limits.nativeMonomials 0 table.width.bytes table.arity
        table.count b table.exponents table.metadata planned ids
    | .grlex => Native.Install.plan limits.nativeMonomials 1 table.width.bytes table.arity
        table.count b table.exponents table.metadata planned ids
    | .grevlex => Native.Install.plan limits.nativeMonomials 2 table.width.bytes table.arity
        table.count b table.exponents table.metadata planned ids
    | order@(.block ..) =>
      Native.Install.planWith (fun x y => order.compareExponents x y == .lt)
        table.width.bytes table.arity table.count b table.exponents table.metadata planned ids
  if plan.status != 1 then throw (.representation .index)
  chargeScan limits plan n unit
  queue ← resolveRow limits queue new plan
  let groups := plan.groups.size / 12
  spend limits (groups * (groups.log2 + 1) * (context.variables + 1))
  let mut fresh : PairHeap := .empty
  for g in [:groups] do
    let position := (Packed.read .u32 plan.groups (3*g)).toNat
    let tested := (Packed.read .u32 plan.groups (3*g+1)).toNat
    let dominated := (Packed.read .u32 plan.groups (3*g+2)).toNat / 2 % 2 == 1
    -- One charge per divisor tested, up to and including the first that divides.
    spendEach limits (if dominated then tested + 1 else tested) (context.variables + 1)
    if dominated then
      modify fun s => { s with statistics.gmPairs := s.statistics.gmPairs + 1 }
      continue
    let i := active[position]!
    let a := leads[position]!
    let degree := (Packed.read .u32 plan.degrees (2*g)).toNat +
      4294967296 * (Packed.read .u32 plan.degrees (2*g+1)).toNat
    let sugar := max (basis[i]!.sugar + degree - table.degree a) (sugarB + degree - degreeB)
    let priority := match limits.scheduling with
      | .degree => degree
      | .sugar => sugar
    spend limits ((queue.heap.size + fresh.size).log2 + 2)
    fresh := fresh.meld (.node 1 1 ⟨i, new, sugar, priority⟩ .empty .empty)
  queue := { queue with heap := queue.heap.meld fresh }
  -- A new element whose leading monomial an eligible one divides stays out of
  -- eligibility and retires nothing; otherwise it retires those it divides.
  let redundant := plan.redundant < n
  let retired := !redundant && plan.retire < n
  -- Conservatively charge a complete copy, even if retained is already unique.
  spend limits (active.size + 1)
  let (kept, keptLeads) := if retired then keep plan.flags active leads else (active, leads)
  if redundant then return { queue with active := kept, leads := keptLeads, frontier := new + 1 }
  return { queue with active := kept.push new, leads := keptLeads.push b, frontier := new + 1 }

/-- A completed chain and a proper-LCM chain have different dependency contracts. -/
inductive PairCriterion where
  | keep | resolved | proper
  deriving BEq, Repr

/-- Indexed chain criteria. A resolved chain cites two completed obligations.
A proper-LCM chain cites two strictly smaller LCMs; it can be omitted by
well-founded induction on the LCM, but must never enter the resolved-pair set. -/
def chain (context : Context) (limits : Limits) (queue : PairQueue)
    (index : ReducerIndex) (basis : Array BasisElement) (pair : CriticalPair) :
    Computation PairCriterion := do
  let table := (← get).table
  let left := basis[pair.left]!.polynomial.monomial 0
  let right := basis[pair.right]!.polynomial.monomial 0
  for k in ← index.divisors context limits pair.lcm do
    if k == pair.left || k == pair.right then continue
    spend limits (1 + 8 * (queue.resolved.size + 2).log2)
    if queue.resolved.contains (key pair.left k) && queue.resolved.contains (key k pair.right) then
      return .resolved
    if !limits.gebauerMoller then continue
    spend limits (2 * context.variables)
    let middle := basis[k]!.polynomial.monomial 0
    let mut properLeft := false
    let mut properRight := false
    for i in [:context.variables] do
      let bound := table.exponent pair.lcm i
      let value := table.exponent middle i
      if max (table.exponent left i) value < bound then properLeft := true
      if max (table.exponent right i) value < bound then properRight := true
    if properLeft && properRight then return .proper
  return .keep

/-- The most pairs per basis element that a class's first batch takes when it
takes the whole class. Each selected pair can add a basis element, and every
new element is installed against the basis and the other new ones, so a class
of `c` pairs over a basis of `b` elements can cost `c * (b + c / 2)` pair
considerations at once; splitting it lets the first batch's elements retire
others and keep the basis small. Classes of every corpus input stay below
eight pairs per element except those formed by all pairs of the input at once,
as on `triangular`, where they reach half the basis size. -/
def classFactor : Nat := 16

/-- Select one fair priority batch of at most `batchSize` pairs. When `previous`
is the batch's priority and `limits.batchProbe` is nonzero, the batch goes on
past `batchSize` while at most `batchProbe` thousandths of the pairs popped by
this selection were pruned, up to the end of the priority class. When
`previous` is given and `limits.batchProbe` is nonzero, a batch of another
priority, the first of its class, takes the whole class over GF(2) or when
the rows of the last matrix averaged at most `limits.sparseTerms` terms, up
to `classFactor` pairs per basis element.
Only completed-dependency chains enter `resolved`. Proper-LCM omissions
remain distinct; both classes are removed atomically with the checkpoint. -/
def select (context : Context) (limits : Limits) (queue : PairQueue)
    (index : ReducerIndex) (basis : Array BasisElement) (previous : Option Nat := none) :
    Computation (Array CriticalPair × PairQueue) := do
  let mut queue := queue
  let mut selected := #[]
  let mut priority : Option Nat := none
  let count := queue.heap.size
  for _ in [:count] do
    if queue.heap.isEmpty || (selected.size ≥ max 1 limits.batchSize &&
        !(limits.batchProbe != 0 && previous.isSome &&
          (priority == previous &&
              (count - queue.heap.size) * (1000 - min 1000 limits.batchProbe) ≤ selected.size * 1000 ||
            priority != previous && selected.size < classFactor * basis.size &&
              (context.field.modulus == 2 || queue.density.any (· ≤ limits.sparseTerms))))) then break
    if let some d := priority then
      if queue.heap.first?.any (fun pair => pair.priority != d) then break
    let (queued, next) ← queue.pop limits
    queue := next
    if let some q := queued then
      let lcm ← combine limits .lcm (basis[q.left]!.polynomial.monomial 0)
        (basis[q.right]!.polynomial.monomial 0)
      let pair : CriticalPair := ⟨q.left, q.right, lcm, q.sugar, q.priority⟩
      match ← queue.chain context limits index basis pair with
      | .resolved =>
        queue ← queue.resolve limits pair.left pair.right
        modify fun s => { s with statistics.chainPairs := s.statistics.chainPairs + 1 }
      | .proper =>
        modify fun s => { s with statistics.gmPairs := s.statistics.gmPairs + 1 }
      | .keep =>
        priority := some pair.priority
        selected := selected.push pair
  return (selected, queue)

end PairQueue
end Hex.Groebner
