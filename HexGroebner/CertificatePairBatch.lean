/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateReduction
public import HexGroebner.CertificateCombinations

@[expose] public section

/-! Compiled S-pair checking with every quotient identity decided in one native
call. The rows of a pair check all address the same basis, and the single-row
provider spends most of its time converting the addressed basis members, so
`checkPairsBatched` collects every row's identity first and decides them
together (`combinationsAttempt`, in `ffi/combination.c`), which converts each
member once. The justification table is an `Array Bool` updated in place,
where the specification's `Nat` bitset would allocate a new number on every
update. `checkPairsBatched_eq` states that it is `checkPairs`, the
kernel-reducible specification. -/

namespace Hex.Groebner.Certificate

/-- The S-polynomial a quotient row must represent, as `checkPair` forms it;
`[]` when an index or a leading term is missing, where `checkPair` rejects. -/
def rowTarget (C : Coefficients) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (i j : Nat) : Polynomial :=
  match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
  | some f, some g, some (some a), some (some b) => sPolynomialHeads C f g (some a) (some b)
  | _, _, _, _ => []

/-- The quotient row of an entry. A row with more entries than basis members,
which `checkPair` rejects before deciding its identity, is replaced by the
empty identity, so that no identity is formed for it. -/
def row (C : Coefficients) (basis : Array Polynomial) (heads : Array (Option (List Nat × Nat))) :
    Pair → Option Row
  | .reduce i j quotients =>
    some (if quotients.length ≤ basis.size then (quotients, rowTarget C basis heads i j) else ([], []))
  | .chain .. | .divide .. => none

/-- The quotient rows of a pair list, in order (`filterMap` runs in constant
stack space when compiled). -/
def rows (C : Coefficients) (basis : Array Polynomial) (heads : Array (Option (List Nat × Nat)))
    (pairs : List Pair) : List Row :=
  pairs.filterMap (row C basis heads)

/-- The acceptance condition of a quotient row whose identity was already
decided, as in `checkPair`. -/
def rowGuard (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (i j : Nat) (quotients : List (Nat × Polynomial))
    (answer : Bool) : Bool :=
  match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
  | some _, some _, some (some a), some (some b) =>
    match lcm a.1 b.1 with
    | none => false
    | some bound =>
      decide (quotients.length ≤ basis.size) &&
        quotients.all (fun entry => C.isCanonical n entry.2 && productBelow order heads bound entry) &&
        answer
  | _, _, _, _ => false

/-- The acceptance condition of a chain entry, as in `checkPair`, against a
justification test `kn`. -/
def chainGuard (heads : Array (Option (List Nat × Nat))) (kn : Nat → Nat → Bool) (i j k : Nat) : Bool :=
  match heads[i]?, heads[j]?, heads[k]? with
  | some (some a), some (some b), some (some c) =>
    match lcm a.1 b.1 with
    | none => false
    | some bound => divides c.1 bound && kn i k && kn k j
  | _, _, _ => false

theorem checkReduce_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j : Nat) (quotients : List (Nat × Polynomial)) :
    checkReduce C n order basis heads table i j quotients =
      if rowGuard C n order basis heads i j quotients
          (combination C n basis quotients (rowTarget C basis heads i j)) then
        some (record basis.size table i j) else none := by
  simp only [checkReduce, checkQuotients]
  split
  · rename_i f g a b hf hg ha hb
    have ht : rowTarget C basis heads i j = sPolynomialHeads C f g (some a) (some b) := by
      simp only [rowTarget, hf, hg, ha, hb]
    rw [ht]
    cases hl : lcm a.1 b.1 with
    | none => simp [rowGuard, hf, hg, ha, hb, hl]
    | some bound =>
      rw [rowGuard, hf, hg, ha, hb]
      simp only [hl]
      rfl
  · rename_i hne
    have hg : rowGuard C n order basis heads i j quotients
        (combination C n basis quotients (rowTarget C basis heads i j)) = false := by
      unfold rowGuard
      split
      · exfalso
        rename_i hf hg ha hb
        exact hne _ _ _ _ hf hg ha hb
      · rfl
    simp [hg]

theorem checkPair_reduce (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j : Nat) (quotients : List (Nat × Polynomial)) :
    checkPair C n order basis heads table (.reduce i j quotients) =
      if rowGuard C n order basis heads i j quotients
          (combination C n basis quotients (rowTarget C basis heads i j)) then
        some (record basis.size table i j) else none :=
  checkReduce_eq C n order basis heads table i j quotients

/-- The acceptance condition of a division entry, as in `checkPair`: its
division reaches zero and the quotient row it gives is accepted. -/
def divideAnswer (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (i j steps : Nat) : Bool :=
  match divideQuotients C order basis heads i j steps with
  | none => false
  | some quotients => rowGuard C n order basis heads i j quotients
      (combination C n basis quotients (rowTarget C basis heads i j))

theorem checkPair_divide (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j steps : Nat) :
    checkPair C n order basis heads table (.divide i j steps) =
      if divideAnswer C n order basis heads i j steps then
        some (record basis.size table i j) else none := by
  simp only [checkPair, divideAnswer]
  split
  · rename_i h
    simp [h]
  · rename_i quotients h
    simp only [h]
    exact checkReduce_eq C n order basis heads table i j quotients

theorem checkPair_chain (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j k : Nat) :
    checkPair C n order basis heads table (.chain i j k) =
      if chainGuard heads (known heads table) i j k then
        some (record basis.size table i j) else none := by
  simp only [checkPair]
  split
  · rename_i a b c ha hb hc
    cases hl : lcm a.1 b.1 <;> simp [chainGuard, ha, hb, hc, hl]
  · rename_i hne
    have hg : chainGuard heads (known heads table) i j k = false := by
      unfold chainGuard
      split
      · exfalso
        rename_i ha hb hc
        exact hne _ _ _ ha hb hc
      · rfl
    simp [hg]

theorem rowGuard_long {C : Coefficients} {n : Nat} {order : TermOrder} {basis : Array Polynomial}
    {heads : Array (Option (List Nat × Nat))} {i j : Nat} {quotients : List (Nat × Polynomial)}
    (h : ¬ quotients.length ≤ basis.size) (answer : Bool) :
    rowGuard C n order basis heads i j quotients answer = false := by
  unfold rowGuard
  split
  · split
    · rfl
    · simp [h]
  · rfl

theorem rowGuard_lt {C : Coefficients} {n : Nat} {order : TermOrder} {basis : Array Polynomial}
    {heads : Array (Option (List Nat × Nat))} {i j : Nat} {quotients : List (Nat × Polynomial)}
    {answer : Bool} (h : rowGuard C n order basis heads i j quotients answer = true) :
    i < basis.size ∧ j < basis.size := by
  unfold rowGuard at h
  split at h
  · rename_i hf hg _ _
    exact ⟨(Array.getElem?_eq_some_iff.mp hf).1, (Array.getElem?_eq_some_iff.mp hg).1⟩
  · simp at h

theorem chainGuard_lt {heads : Array (Option (List Nat × Nat))} {kn : Nat → Nat → Bool} {i j k : Nat}
    (h : chainGuard heads kn i j k = true) : i < heads.size ∧ j < heads.size := by
  unfold chainGuard at h
  split at h
  · rename_i ha hb _
    exact ⟨(Array.getElem?_eq_some_iff.mp ha).1, (Array.getElem?_eq_some_iff.mp hb).1⟩
  · simp at h

/-- The division entries `(i, j, steps)` of a pair list, in order. -/
def divisions (pairs : List Pair) : List (Nat × Nat × Nat) :=
  pairs.filterMap fun
    | .divide i j steps => some (i, j, steps)
    | _ => none

/-- Every division entry's answer, as `divideAnswer`. -/
def divideAnswers (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (entries : List (Nat × Nat × Nat)) : List Bool :=
  entries.map fun e => divideAnswer C n order basis heads e.1 e.2.1 e.2.2

theorem divideAnswer_lt {C : Coefficients} {n : Nat} {order : TermOrder} {basis : Array Polynomial}
    {heads : Array (Option (List Nat × Nat))} {i j steps : Nat}
    (h : divideAnswer C n order basis heads i j steps = true) : i < basis.size ∧ j < basis.size := by
  unfold divideAnswer at h
  split at h
  · simp at h
  · exact rowGuard_lt h

/-- Largest total degree of the LCM of the leading monomials of an entry. -/
def divideDegree (heads : Array (Option (List Nat × Nat))) (entries : List (Nat × Nat × Nat)) : Nat :=
  entries.foldl (fun d e => match heads[e.1]?, heads[e.2.1]? with
    | some (some a), some (some b) => match lcm a.1 b.1 with
      | some l => Nat.max d l.sum
      | none => d
    | _, _ => d) 0

/-- A bound on every exponent the divisions of `entries` form. In a graded
order every formed monomial has total degree at most that of an entry's head
LCM. Otherwise an LCM coordinate is at most the largest basis exponent `top`,
and each step adds at most `top` to a coordinate. -/
def divisionExponent (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) : Nat :=
  match order with
  | .grlex | .grevlex => divideDegree (basis.map (leading order)) entries
  | _ =>
    let top := basis.foldl (fun t f => f.foldl (fun t term => term.1.foldl Nat.max t) t) 0
    entries.foldl (fun t e => Nat.max t ((e.2.2 + 2) * top)) 0

/-- The native range of divisions: `2 ≤ p < 2^32`, between 1 and 32
variables, a graded order, fewer than `2^31` members, fitting canonical members (`combinationFits`) with
monic leading terms, valid entry indices, and every entry's LCM of total degree
below `2^(w-1)` for `w = 64 / n`. In a graded order every monomial a division
forms has total degree at most that of the LCM, so every exponent fits a
`w`-bit field with a spare top bit. -/
def divideSupported (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) : Bool :=
  2 ≤ p && p < 4294967296 && 1 ≤ n && n ≤ 32 &&
    (match order with | .grlex | .grevlex => true | _ => false) &&
    decide (basis.size < 2 ^ 31) && basis.all (combinationFits p n) &&
    (basis.map (leading order)).all (fun head => match head with
      | some term => term.2 == 1
      | none => false) &&
    entries.all (fun e => decide (e.1 < basis.size) && decide (e.2.1 < basis.size)) &&
    decide (divideDegree (basis.map (leading order)) entries < 2 ^ (64 / n - 1))

/-- The largest step count passed to the native divisions without a budget. -/
def divideCeiling : Nat := 2^62

/-- Bytes the native divisions hold per column of their shared index, at
most: the index slots, the accumulator, stamp and packed monomial, the order
key and divisor, the heap and touched-column slots, each at the capacity a
doubling table reaches and while it is copied. -/
def divideColumnBytes : Nat := 256

/-- Bytes per reducer term of the native divisions, at most: its cached column
and, since a step has at least one term, the slot of its shifted member in the
cache of translated reducers. -/
def divideTermBytes : Nat := 144

/-- Bytes of the initial tables of a native division call. -/
def divideTableBytes : Nat := 2 ^ 17

/-- `min (choose (d + n) n) bound`: the monomials of total degree at most `d`
in `n` variables, counted up to `bound`. -/
def monomialsUpTo (n d bound : Nat) : Nat := Id.run do
  let mut c := 1
  for k in [1:n + 1] do
    if c ≥ bound then return bound
    c := c * (d + k) / k
  return min c bound

/-- The most new monomials (`DivideCounts.pushes`) the native divisions of
`entries` can form while their shared column index stays below `2^32 - 1`
monomials. Every column is a monomial of total degree at most `divideDegree`,
so there is no limit when fewer such monomials exist. Otherwise every column is
a term of an entry's S-polynomial, at most the terms of its two members, a new
monomial of a step taken, or a term of the reducer of the step that is refused,
at most the longest member. `none` when the S-polynomials alone may not fit. -/
def divideColumns (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) : Option Nat :=
  if monomialsUpTo n (divideDegree (basis.map (leading order)) entries) (2 ^ 32 - 1) < 2 ^ 32 - 1 then
    some divideCeiling
  else
    let size (i : Nat) := (basis[i]?.map List.length).getD 0
    let longest := basis.foldl (fun t f => Nat.max t f.length) 0
    let targets := entries.foldl (fun t e => t + size e.1 + size e.2.1) longest
    if targets < 2 ^ 32 - 1 then some (2 ^ 32 - 1 - targets) else none

/-- What native divisions do, counted for their charges: division steps, the
terms of their reducers, and the reducer terms whose monomial is new to the
division (each enters the remainder's heap once). -/
structure DivideCounts where
  steps : Nat := 0
  terms : Nat := 0
  pushes : Nat := 0
  deriving BEq, Repr, Inhabited

/-- Caps on native divisions: steps, new monomials, and the work and bytes of
their counts at the given per-step, per-term and per-new-monomial rates. A cap
of at least `2^63` bounds nothing. -/
structure DivideCaps where
  steps : Nat
  pushes : Nat
  work : Nat
  bytes : Nat
  stepWork : Nat
  termWork : Nat
  pushWork : Nat
  termBytes : Nat
  pushBytes : Nat

/-- Rates below `2^48`, which the native divisions accept. -/
def DivideCaps.rated (caps : DivideCaps) : Bool :=
  caps.stepWork < 2 ^ 48 && caps.termWork < 2 ^ 48 && caps.pushWork < 2 ^ 48 &&
    caps.termBytes < 2 ^ 48 && caps.pushBytes < 2 ^ 48

/-- The first cap that `counts` exceed: steps (`0`), new monomials (`1`), work
(`2`) or bytes (`3`). -/
def DivideCaps.exceeded (caps : DivideCaps) (counts : DivideCounts) : Option Nat :=
  let within (count cap : Nat) := decide (2 ^ 63 ≤ cap) || decide (count ≤ cap)
  if !within counts.steps caps.steps then some 0
  else if !within counts.pushes caps.pushes then some 1
  else if !within (counts.steps * caps.stepWork + counts.terms * caps.termWork +
      counts.pushes * caps.pushWork) caps.work then some 2
  else if !within (counts.terms * caps.termBytes + counts.pushes * caps.pushBytes) caps.bytes then some 3
  else none

/-- `divideLoop` without quotients, stopping before a step whose counts
`exceeds` rejects. `seen` holds the monomials the division has formed: both
shifted members of the S-polynomial and every reducer `x^s · gₖ`. Returns the
reason, if it stopped, and the counts taken. -/
def divideStop (C : Coefficients) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (exceeds : DivideCounts → Option Nat) :
    Nat → Polynomial → List (List Nat) → DivideCounts → Option Nat × DivideCounts
  | 0, _, _, used => (none, used)
  | fuel + 1, r, seen, used =>
    match leading order r with
    | none => (none, used)
    | some (m, c) =>
      match divisor heads m with
      | none => (none, used)
      | some k =>
        match heads[k]?, basis[k]? with
        | some (some a), some g =>
          let s := difference m a.1
          let fresh := (g.map fun t => s.zipWith (· + ·) t.1).filter (· ∉ seen)
          let next : DivideCounts :=
            ⟨used.steps + 1, used.terms + g.length, used.pushes + fresh.length⟩
          match exceeds next with
          | some reason => (some reason, used)
          | none =>
            divideStop C order basis heads exceeds fuel (C.subPoly r (C.mulPoly [(s, c)] g))
              (seen ++ fresh) next
        | _, _ => (none, used)

/-- Capped divisions of `entries` after `base`: the cap exceeded first and the
counts until then, or the counts of all of them. -/
def divideStopped (C : Coefficients) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (caps : DivideCaps) :
    List (Nat × Nat × Nat) → DivideCounts → Except (Nat × DivideCounts) DivideCounts
  | [], base => .ok base
  | (i, j, fuel) :: rest, base =>
    match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
    | some f, some g, some (some a), some (some b) =>
      match lcm a.1 b.1 with
      | some l =>
        let seen := ((f.map fun t => (difference l a.1).zipWith (· + ·) t.1) ++
          (g.map fun t => (difference l b.1).zipWith (· + ·) t.1)).eraseDups
        let (stop, used) := divideStop C order basis heads caps.exceeded fuel
          (sPolynomialHeads C f g (some a) (some b)) seen base
        match stop with
        | some reason => .error (reason, used)
        | none => divideStopped C order basis heads caps rest used
      | none => divideStopped C order basis heads caps rest base
    | _, _, _, _ => divideStopped C order basis heads caps rest base

/-- Pure model of the native divisions. Outside the supported range or with a
rate of `2^48` or more, `none`. Otherwise the capped divisions of `entries`
(`divideStopped`): when no cap is exceeded, every entry's answer and the
counts; otherwise the cap exceeded first and the counts taken before the step
that would exceed it. -/
def dividesAttemptPortable (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) (caps : DivideCaps) :
    Option (Except (Nat × DivideCounts) (List Bool × DivideCounts)) :=
  if divideSupported p n order basis entries && caps.rated then
    let heads := basis.map (leading order)
    match divideStopped (.prime p) order basis heads caps entries {} with
    | .ok counts => some (.ok (divideAnswers (.prime p) n order basis heads entries, counts))
    | .error stop => some (.error stop)
  else none

/-- Native divisions (`lean_hex_groebner_divides`, in `ffi/divide.c`). All
arguments are borrowed; no Lean object is retained or mutated. The provider
validates `divideSupported` while unpacking the basis into one-word monomials.
On the range it runs `divideLoop` for every entry: the S-polynomial and each
reducer `x^s · gₖ` are accumulated, modulo `p`, into one table keyed by the
exact packed monomial, whose columns and translated reducers are shared by all
entries; the largest remaining monomial is taken from a heap ordered by the
graded order and reduced by the first member whose leading monomial divides
it. Before each step it checks the counts against the caps, and stops the
batch at the first step that would exceed one. When a division reaches zero,
the S-polynomial is the sum of the quotient terms times their members, every
product is below the LCM, and the quotients are canonical, so `divideAnswer`
holds; when it fails, so does `divideAnswer`. Agreement of the answers, the
counts and the stopping point with this body is the audited native
obligation, exercised by `CombinationConformance` and
`certificate_native_selftest.c`. Scratch storage is freed before return;
allocation failure aborts through the Lean runtime, and so does a call whose
shared column index would exceed `2^32 - 1` monomials, which callers prevent
by capping the new monomials at `divideColumns`. -/
@[extern "lean_hex_groebner_divides"]
def dividesAttempt (p n : @& Nat) (order : @& TermOrder) (basis : @& Array Polynomial)
    (entries : @& List (Nat × Nat × Nat)) (caps : @& DivideCaps) :
    Option (Except (Nat × DivideCounts) (List Bool × DivideCounts)) :=
  dividesAttemptPortable p n order basis entries caps

/-- A native answer is the portable one. -/
theorem dividesAttempt_some {p n : Nat} {order : TermOrder} {basis : Array Polynomial}
    {entries : List (Nat × Nat × Nat)} {caps : DivideCaps} {answers : List Bool}
    {counts : DivideCounts}
    (h : dividesAttempt p n order basis entries caps = some (.ok (answers, counts))) :
    answers = divideAnswers (.prime p) n order basis (basis.map (leading order)) entries := by
  unfold dividesAttempt dividesAttemptPortable at h
  split at h
  · simp only at h
    split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- Caps that bound nothing but the column index, at zero rates. -/
def DivideCaps.free (pushes : Nat) : DivideCaps :=
  ⟨divideCeiling, pushes, divideCeiling, divideCeiling, 0, 0, 0, 0, 0⟩

/-- Every division's answer, natively for prime residues where supported. -/
def divideBatch (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) : List Bool :=
  match C with
  | .prime p =>
    match divideColumns n order basis entries with
    | none => divideAnswers (.prime p) n order basis (basis.map (leading order)) entries
    | some columns =>
      match dividesAttempt p n order basis entries (.free (min columns divideCeiling)) with
      | some (.ok (answers, _)) => answers
      | _ => divideAnswers (.prime p) n order basis (basis.map (leading order)) entries
  | C => divideAnswers C n order basis (basis.map (leading order)) entries

theorem divideBatch_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List (Nat × Nat × Nat)) :
    divideBatch C n order basis entries =
      divideAnswers C n order basis (basis.map (leading order)) entries := by
  unfold divideBatch
  split
  · split
    · rfl
    · split
      · exact dividesAttempt_some ‹_›
      · rfl
  · rfl

/-- Division answers decided for one basis and S-pair list, with their
specification: a producer that has already divided hands them to replay,
which uses them only for the same modulus, arity, order, basis and pairs. -/
structure Divisions where
  p : Nat
  n : Nat
  order : TermOrder
  basis : Array Polynomial
  pairs : List Pair
  answers : List Bool
  eq : answers = divideAnswers (.prime p) n order basis (basis.map (leading order)) (divisions pairs)

/-- `checkPairList` consuming one decided identity per quotient row and one
decided division per division entry. -/
def checkPairListWith (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) :
    Nat → List Pair → List Bool → List Bool → Option Nat
  | table, [], _, _ => some table
  | table, .reduce i j quotients :: pairs, answer :: answers, divided =>
    if rowGuard C n order basis heads i j quotients answer then
      checkPairListWith C n order basis heads (record basis.size table i j) pairs answers divided
    else none
  | _, .reduce .. :: _, [], _ => none
  | table, .chain i j k :: pairs, answers, divided =>
    if chainGuard heads (known heads table) i j k then
      checkPairListWith C n order basis heads (record basis.size table i j) pairs answers divided
    else none
  | table, .divide i j _ :: pairs, answers, answer :: divided =>
    if decide (i < basis.size) && decide (j < basis.size) && answer then
      checkPairListWith C n order basis heads (record basis.size table i j) pairs answers divided
    else none
  | _, .divide .. :: _, _, [] => none

theorem checkPairListWith_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) :
    ∀ (table : Nat) (pairs : List Pair),
      checkPairListWith C n order basis heads table pairs
          ((rows C basis heads pairs).map fun r => combination C n basis r.1 r.2)
          (divideAnswers C n order basis heads (divisions pairs)) =
        checkPairList C n order basis heads table pairs
  | _, [] => rfl
  | table, .reduce i j quotients :: pairs => by
    simp only [rows, divisions, List.filterMap_cons, row, List.map_cons, checkPairListWith,
      checkPairList, checkPair_reduce]
    by_cases hl : quotients.length ≤ basis.size
    · simp only [hl, ↓reduceIte]
      split
      · exact checkPairListWith_eq C n order basis heads _ pairs
      · rfl
    · simp only [hl, ↓reduceIte, rowGuard_long hl, Bool.false_eq_true]
      rfl
  | table, .chain i j k :: pairs => by
    simp only [rows, divisions, List.filterMap_cons, row, checkPairListWith, checkPairList,
      checkPair_chain]
    split
    · exact checkPairListWith_eq C n order basis heads _ pairs
    · rfl
  | table, .divide i j steps :: pairs => by
    simp only [rows, divisions, divideAnswers, List.filterMap_cons, row, List.map_cons,
      checkPairListWith, checkPairList, checkPair_divide]
    by_cases ha : divideAnswer C n order basis heads i j steps = true
    · obtain ⟨hi, hj⟩ := divideAnswer_lt ha
      simp only [ha, hi, hj, decide_true, Bool.and_self, ↓reduceIte]
      exact checkPairListWith_eq C n order basis heads _ pairs
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-! The compiled table. `Agree s array bits` says that the array has `s * s`
entries and holds exactly the bits of `bits`. -/

/-- `known` against an `Array Bool` table. -/
def knownArray (heads : Array (Option (List Nat × Nat))) (table : Array Bool) (i j : Nat) : Bool :=
  i == j || table[i * heads.size + j]?.getD false ||
    match heads[i]?, heads[j]? with
    | some (some a), some (some b) => coprime a.1 b.1
    | _, _ => false

/-- `record` into an `Array Bool` table, in place when unshared. -/
def recordArray (s : Nat) (table : Array Bool) (i j : Nat) : Array Bool :=
  (table.set! (i * s + j) true).set! (j * s + i) true

/-- `checkPairListWith` against an `Array Bool` table. -/
def checkPairListArray (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) :
    Array Bool → List Pair → List Bool → List Bool → Option (Array Bool)
  | table, [], _, _ => some table
  | table, .reduce i j quotients :: pairs, answer :: answers, divided =>
    if rowGuard C n order basis heads i j quotients answer then
      checkPairListArray C n order basis heads (recordArray basis.size table i j) pairs answers divided
    else none
  | _, .reduce .. :: _, [], _ => none
  | table, .chain i j k :: pairs, answers, divided =>
    if chainGuard heads (knownArray heads table) i j k then
      checkPairListArray C n order basis heads (recordArray basis.size table i j) pairs answers divided
    else none
  | table, .divide i j _ :: pairs, answers, answer :: divided =>
    if decide (i < basis.size) && decide (j < basis.size) && answer then
      checkPairListArray C n order basis heads (recordArray basis.size table i j) pairs answers divided
    else none
  | _, .divide .. :: _, _, [] => none

/-- The array has `s * s` entries holding exactly the bits of `bits`. -/
def Agree (s : Nat) (table : Array Bool) (bits : Nat) : Prop :=
  table.size = s * s ∧ ∀ k, table[k]?.getD false = bits.testBit k

/-- Related results: both rejected, or agreeing tables. -/
def Related (s : Nat) : Option (Array Bool) → Option Nat → Prop
  | none, none => True
  | some table, some bits => Agree s table bits
  | _, _ => False

theorem knownArray_eq {s : Nat} {heads : Array (Option (List Nat × Nat))} {table : Array Bool}
    {bits : Nat} (h : Agree s table bits) : knownArray heads table = known heads bits := by
  funext i j
  simp only [knownArray, known, h.2]
  rfl

private theorem slot_lt {s i j : Nat} (hi : i < s) (hj : j < s) : i * s + j < s * s :=
  calc i * s + j < i * s + s := by omega
    _ = (i + 1) * s := (Nat.succ_mul i s).symm
    _ ≤ s * s := Nat.mul_le_mul_right s hi

theorem recordArray_agree {s : Nat} {table : Array Bool} {bits : Nat} (h : Agree s table bits)
    {i j : Nat} (hi : i < s) (hj : j < s) :
    Agree s (recordArray s table i j) (record s bits i j) := by
  have h1 := slot_lt hi hj
  have h2 := slot_lt hj hi
  refine ⟨by simp [recordArray, h.1], fun k => ?_⟩
  simp only [recordArray, record, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, ← h.2 k, h.1]
  by_cases a : j * s + i = k <;> by_cases b : i * s + j = k <;> simp_all

theorem checkPairListArray_related (C : Coefficients) (n : Nat) (order : TermOrder)
    (basis : Array Polynomial) (heads : Array (Option (List Nat × Nat)))
    (hs : heads.size = basis.size) :
    ∀ (table : Array Bool) (bits : Nat) (pairs : List Pair) (answers divided : List Bool),
      Agree basis.size table bits →
      Related basis.size (checkPairListArray C n order basis heads table pairs answers divided)
        (checkPairListWith C n order basis heads bits pairs answers divided)
  | _, _, [], _, _, h => h
  | table, bits, .reduce i j quotients :: pairs, answer :: answers, divided, h => by
    simp only [checkPairListArray, checkPairListWith]
    split
    · rename_i g
      obtain ⟨hi, hj⟩ := rowGuard_lt g
      exact checkPairListArray_related C n order basis heads hs _ _ pairs answers divided
        (recordArray_agree h hi hj)
    · trivial
  | _, _, .reduce .. :: _, [], _, _ => trivial
  | table, bits, .chain i j k :: pairs, answers, divided, h => by
    simp only [checkPairListArray, checkPairListWith, knownArray_eq h]
    split
    · rename_i g
      obtain ⟨hi, hj⟩ := chainGuard_lt g
      exact checkPairListArray_related C n order basis heads hs _ _ pairs answers divided
        (recordArray_agree h (hs ▸ hi) (hs ▸ hj))
    · trivial
  | table, bits, .divide i j _ :: pairs, answers, answer :: divided, h => by
    simp only [checkPairListArray, checkPairListWith]
    split
    · rename_i g
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      exact checkPairListArray_related C n order basis heads hs _ _ pairs answers divided
        (recordArray_agree h g.1.1 g.1.2)
    · trivial
  | _, _, .divide .. :: _, _, [], _ => trivial

/-- `checkPairs` with every quotient identity decided first, in one batch, an
`Array Bool` table, and the answers `divided` of the division entries. -/
def checkPairsFrom (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) (divided : List Bool) : Bool :=
  let heads := basis.map (leading order)
  basis.toList.all (C.isCanonical n) &&
    heads.toList.all (fun head => match head with
      | some term => term.2 == 1
      | none => false) &&
    match checkPairListArray C n order basis heads (Array.replicate (basis.size * basis.size) false) pairs
        (combinations C n basis (rows C basis heads pairs)) divided with
    | none => false
    | some table => (List.range basis.size).all fun i => (List.range basis.size).all fun j =>
        knownArray heads table i j

/-- With the division answers of `divideAnswer`, `checkPairsFrom` is
`checkPairs`. -/
theorem checkPairsFrom_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) {divided : List Bool}
    (hd : divided = divideAnswers C n order basis (basis.map (leading order)) (divisions pairs)) :
    checkPairsFrom C n order basis pairs divided = checkPairs C n order basis pairs := by
  subst hd
  unfold checkPairsFrom checkPairs
  have hr := checkPairListArray_related C n order basis (basis.map (leading order)) (by simp)
    (Array.replicate (basis.size * basis.size) false) 0 pairs
    (combinations C n basis (rows C basis (basis.map (leading order)) pairs))
    (divideAnswers C n order basis (basis.map (leading order)) (divisions pairs))
    ⟨by simp, fun k => by simp only [Array.getElem?_replicate, Nat.zero_testBit]; split <;> rfl⟩
  rw [combinations_eq, checkPairListWith_eq] at hr
  simp only [combinations_eq]
  revert hr
  cases checkPairListArray C n order basis (basis.map (leading order))
      (Array.replicate (basis.size * basis.size) false) pairs
      ((rows C basis (basis.map (leading order)) pairs).map fun r => combination C n basis r.1 r.2)
      (divideAnswers C n order basis (basis.map (leading order)) (divisions pairs)) <;>
    cases checkPairList C n order basis (basis.map (leading order)) 0 pairs <;>
    intro hr <;> simp only [Related] at hr
  · rfl
  · simp only [knownArray_eq hr]
    rfl

/-- `checkPairs` deciding every quotient identity first, in one batch, every
division in another (`divideBatch`), with an `Array Bool` table. -/
def checkPairsBatched (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  checkPairsFrom C n order basis pairs (divideBatch C n order basis (divisions pairs))

theorem checkPairsBatched_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : checkPairsBatched C n order basis pairs = checkPairs C n order basis pairs :=
  checkPairsFrom_eq C n order basis pairs (divideBatch_eq C n order basis (divisions pairs))

end Hex.Groebner.Certificate
