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

/-- Persistent leftist heap. Cached rank bounds the right spine; cached count
makes queue bounds constant-time. Checkpoints share untouched subtrees. -/
inductive PairHeap where
  | empty
  | node (rank count : Nat) (pair : CriticalPair) (left right : PairHeap)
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
def first? : PairHeap → Option CriticalPair
  | .empty => none
  | .node _ _ pair _ _ => some pair

private def rank : PairHeap → Nat
  | .empty => 0
  | .node rank _ _ _ _ => rank

private def branch (pair : CriticalPair) (a b : PairHeap) : PairHeap :=
  let count := a.size + b.size + 1
  if rank a ≥ rank b then .node (rank b + 1) count pair a b
  else .node (rank a + 1) count pair b a

private def before (a b : CriticalPair) : Bool :=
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

/-- Byte `j` of a row; bytes past its end are zero. -/
@[inline] def byte (row : ByteArray) (j : Nat) : UInt8 :=
  if h : j < row.size then row[j] else 0

/-- Bit `i` of a row. -/
@[inline] def bit (row : ByteArray) (i : Nat) : Bool :=
  (byte row (i / 8)).toNat.testBit (i % 8)

/-- Whether `k` is in the set. -/
def contains (s : PairSet) (k : Nat × Nat) : Bool :=
  bit (s.rows.getD k.2 .empty) k.1

instance : Membership (Nat × Nat) PairSet := ⟨fun s k => s.contains k = true⟩

/-- Whether no pair has been inserted. -/
def isEmpty (s : PairSet) : Bool := s.size == 0

/-- `row` zero-extended to at least `bytes` bytes. -/
def widen (row : ByteArray) (bytes : Nat) : ByteArray :=
  if row.size < bytes then widen (row.push 0) bytes else row
termination_by bytes - row.size
decreasing_by simp only [ByteArray.size_push]; omega

/-- Set bit `i` of a row. -/
def mark (row : ByteArray) (i : Nat) : ByteArray :=
  let row := widen row (i / 8 + 1)
  row.set! (i / 8) (UInt8.ofNat ((byte row (i / 8)).toNat ||| 1 <<< (i % 8)))

/-- Add `k`. The row is taken out of the row array while it is updated, so an
unshared set updates it in place. -/
def insert (s : PairSet) (k : Nat × Nat) : PairSet :=
  if s.contains k then s else
  let rows := if k.2 < s.rows.size then s.rows
    else s.rows ++ Array.replicate (k.2 + 1 - s.rows.size) ByteArray.empty
  let row := rows.getD k.2 .empty
  let rows := rows.set! k.2 ByteArray.empty
  ⟨rows.set! k.2 (mark row k.1), s.size + 1⟩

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
  /-- First basis index not yet considered for GM eligibility. This remains
  unchanged during Buchberger installation; a later GM call fills the gap. -/
  frontier : Nat := 0

namespace PairQueue

/-- Canonical unordered pair key. -/
def key (i j : Nat) : Nat × Nat := (min i j, max i j)

/-- Record a resolved obligation. The logarithmic comparison bound of a balanced
tree of the resolved pairs is charged, even when the key is already present. -/
def resolve (limits : Limits) (queue : PairQueue) (i j : Nat) : Computation PairQueue := do
  spend limits (4 * (queue.resolved.size + 2).log2)
  return { queue with resolved := queue.resolved.insert (key i j) }

/-- Persistent heap insertion is logarithmic in the outstanding pair count. -/
def push (limits : Limits) (queue : PairQueue) (pair : CriticalPair) : Computation PairQueue := do
  spend limits (queue.heap.size.log2 + 2)
  return { queue with heap := queue.heap.meld (.node 1 1 pair .empty .empty) }

/-- Remove the least priority pair, sharing all untouched checkpoint subtrees. -/
def pop (limits : Limits) (queue : PairQueue) : Computation (Option CriticalPair × PairQueue) := do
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
      let lcm ← combine limits .lcm a b
      let table := (← get).table
      let sugar := max (basis[i]!.sugar + table.degree lcm - table.degree a)
        (basis[new]!.sugar + table.degree lcm - table.degree b)
      let priority := match limits.scheduling with
        | .degree => table.degree lcm
        | .sugar => sugar
      queue ← queue.push limits ⟨i, new, lcm, sugar, priority⟩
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

/-- Install minimal new LCMs using the Gebauer–Möller strategy (Becker and
Weispfenning, algorithm UPDATE). Product pairs remain available as divisibility
filters. Equal LCMs prefer a product pair, then the earliest basis index.
Omitted pairs are never marked resolved: their justification can still depend
on retained pairs. Coverage uses LCM, then maximum basis index, then a final
level: zero for a retained representative, one for another equal-LCM group
member, and one plus the prior retirement-chain depth for an ungenerated pair.
At installation of the larger index, active indices have depth zero; a removed
index has depth one plus the depth of its replacement. Replacement along that
chain decreases depth; connecting obligations have smaller maximum index.
Proper-LCM chains decrease the first component, even with retired reducers.
This is a dependency contract for the outstanding producer proof.

This is UPDATE’s removal from its eligible basis set G; the polynomial arena
retains the removed entries for reduction and derivations.

In either mode, for i < j, (i,j) was considered at j's installation unless j
was installed under GM after i was removed from eligibility. Buchberger
installation never removes an index or changes an existing replacement chain.
The drivers install indices in increasing order. `active` is ascending and lies
below `frontier`; every earlier index has been installed. A gap before `new`
consists of indices already installed by the Buchberger route. The helper also
allows isolated installations, which alone establish no global pair coverage.
A repeated earlier installation conservatively adds all Buchberger pairs and
retains eligibility metadata; the drivers do not need this fallback.

Proper old-pair pruning is deferred to selection. Retired basis entries remain
in the basis for heap pairs and derivations; future new-pair installation
omits them, and so does the reducer index of a round (`restrict`) under `grlex`
and `grevlex`. Installation with the retiring polynomial precedes retirement, retaining
the necessary connecting obligation.

LCMs are compared as transient exponent vectors (`Native.Install.plan`, or the
portable `Native.Install.planWith` for block orders); only a
queued pair interns its LCM in the shared monomial table. Charges follow the
plan in phases: per considered pair `2 * (variables + 1)` units (bookkeeping,
then the transient LCM and its grouping probe) and the pair allowance, with the
retirement charge at the first retiring position; then every product pair's
resolution; the sort reservation; and, per distinct LCM in increasing order,
its divisor tests followed by any queued pair's LCM interning and insertion. -/
def install (context : Context) (limits : Limits) (queue : PairQueue)
    (basis : Array BasisElement) (new : Nat) : Computation PairQueue := do
  if !limits.gebauerMoller then return ← installBuchberger context limits queue basis new
  let mut queue := queue
  if new < queue.frontier then return ← installBuchberger context limits queue basis new
  let mut active := queue.active
  queue := { queue with active := #[] }
  spend limits (new - queue.frontier)
  for i in [queue.frontier:new] do active := active.push i
  let b := basis[new]!.polynomial.monomial 0
  let sugarB := basis[new]!.sugar
  let table := (← get).table
  let degreeB := table.degree b
  let leads := active.map fun i => basis[i]!.polynomial.monomial 0
  let n := active.size
  let unit := 2 * (context.variables + 1)
  -- Plan only a prefix the scan charges can reach, so exhaustion is observed
  -- before planning beyond it. Flags, duplicates and the first retirement are
  -- prefix-closed, and the sequential charge throws inside a truncated prefix.
  let statistics := (← get).statistics
  let fit := min (limits.pairs - statistics.pairs) ((limits.work - statistics.work) / unit)
  let planned := if fit < n then leads.extract 0 (fit + 1) else leads
  -- Block orders have no native order code and take the portable plan.
  let plan := match context.order with
    | .lex => Native.Install.plan limits.nativeMonomials 0 table.width.bytes table.arity
        table.count b table.exponents planned
    | .grlex => Native.Install.plan limits.nativeMonomials 1 table.width.bytes table.arity
        table.count b table.exponents planned
    | .grevlex => Native.Install.plan limits.nativeMonomials 2 table.width.bytes table.arity
        table.count b table.exponents planned
    | order@(.block ..) =>
      Native.Install.planWith (fun x y => order.compareExponents x y == .lt)
        table.width.bytes table.arity table.count b table.exponents planned
  if plan.status != 1 then throw (.representation .index)
  chargeScan limits plan n unit
  for k in [:plan.products.size / 4] do
    queue ← queue.resolve limits active[(Packed.read .u32 plan.products k).toNat]! new
    modify fun s => { s with statistics.productPairs := s.statistics.productPairs + 1 }
  let groups := plan.groups.size / 12
  spend limits (groups * (groups.log2 + 1) * (context.variables + 1))
  for g in [:groups] do
    let position := (Packed.read .u32 plan.groups (3*g)).toNat
    let tested := (Packed.read .u32 plan.groups (3*g+1)).toNat
    let flags := (Packed.read .u32 plan.groups (3*g+2)).toNat
    let product := flags % 2 == 1
    let dominated := flags / 2 % 2 == 1
    -- One charge per divisor tested, up to and including the first that divides.
    spendEach limits (if dominated then tested + 1 else tested) (context.variables + 1)
    if product then continue
    if dominated then
      modify fun s => { s with statistics.gmPairs := s.statistics.gmPairs + 1 }
      continue
    let i := active[position]!
    let a := leads[position]!
    let lcm ← combine limits .lcm a b
    let table := (← get).table
    let degree := table.degree lcm
    let sugar := max (basis[i]!.sugar + degree - table.degree a) (sugarB + degree - degreeB)
    let priority := match limits.scheduling with
      | .degree => degree
      | .sugar => sugar
    queue ← queue.push limits ⟨i, new, lcm, sugar, priority⟩
  let retired := plan.retire < n
  let mut retained : Array Nat := #[]
  if retired then
    for p in [:n] do
      if plan.flags[p]! &&& 4 == 0 then retained := retained.push active[p]!
  -- Conservatively charge a complete copy, even if retained is already unique.
  spend limits (active.size + 1)
  return { queue with active := (if retired then retained else active).push new, frontier := new + 1 }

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

/-- Select one fair priority batch of at most `batchSize` pairs. When `previous`
is the batch's priority and `limits.batchProbe` is nonzero, the batch goes on
past `batchSize` while at most `batchProbe` thousandths of the pairs popped by
this selection were pruned, up to the end of the priority class. Over GF(2),
when `previous` is given and `limits.batchProbe` is nonzero, a batch of another
priority, the first of its class, takes the whole class.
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
            priority != previous && context.field.modulus == 2))) then break
    if let some d := priority then
      if queue.heap.first?.any (fun pair => pair.priority != d) then break
    let (pair, next) ← queue.pop limits
    queue := next
    if let some pair := pair then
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
