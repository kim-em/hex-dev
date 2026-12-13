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
  | .chain .. => none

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

theorem checkPair_reduce (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j : Nat) (quotients : List (Nat × Polynomial)) :
    checkPair C n order basis heads table (.reduce i j quotients) =
      if rowGuard C n order basis heads i j quotients
          (combination C n basis quotients (rowTarget C basis heads i j)) then
        some (record basis.size table i j) else none := by
  simp only [checkPair, checkQuotients]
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

/-- `checkPairList` consuming one decided identity per quotient row. -/
def checkPairListWith (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) : Nat → List Pair → List Bool → Option Nat
  | table, [], _ => some table
  | table, .reduce i j quotients :: pairs, answer :: answers =>
    if rowGuard C n order basis heads i j quotients answer then
      checkPairListWith C n order basis heads (record basis.size table i j) pairs answers
    else none
  | _, .reduce .. :: _, [] => none
  | table, .chain i j k :: pairs, answers =>
    if chainGuard heads (known heads table) i j k then
      checkPairListWith C n order basis heads (record basis.size table i j) pairs answers
    else none

theorem checkPairListWith_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) :
    ∀ (table : Nat) (pairs : List Pair),
      checkPairListWith C n order basis heads table pairs
          ((rows C basis heads pairs).map fun r => combination C n basis r.1 r.2) =
        checkPairList C n order basis heads table pairs
  | _, [] => rfl
  | table, .reduce i j quotients :: pairs => by
    simp only [rows, List.filterMap_cons, row, List.map_cons, checkPairListWith, checkPairList,
      checkPair_reduce]
    by_cases hl : quotients.length ≤ basis.size
    · simp only [hl, ↓reduceIte]
      split
      · exact checkPairListWith_eq C n order basis heads _ pairs
      · rfl
    · simp only [hl, ↓reduceIte, rowGuard_long hl, Bool.false_eq_true]
      rfl
  | table, .chain i j k :: pairs => by
    simp only [rows, List.filterMap_cons, row, checkPairListWith, checkPairList, checkPair_chain]
    split
    · exact checkPairListWith_eq C n order basis heads _ pairs
    · rfl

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
    (heads : Array (Option (List Nat × Nat))) : Array Bool → List Pair → List Bool → Option (Array Bool)
  | table, [], _ => some table
  | table, .reduce i j quotients :: pairs, answer :: answers =>
    if rowGuard C n order basis heads i j quotients answer then
      checkPairListArray C n order basis heads (recordArray basis.size table i j) pairs answers
    else none
  | _, .reduce .. :: _, [] => none
  | table, .chain i j k :: pairs, answers =>
    if chainGuard heads (knownArray heads table) i j k then
      checkPairListArray C n order basis heads (recordArray basis.size table i j) pairs answers
    else none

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
    ∀ (table : Array Bool) (bits : Nat) (pairs : List Pair) (answers : List Bool),
      Agree basis.size table bits →
      Related basis.size (checkPairListArray C n order basis heads table pairs answers)
        (checkPairListWith C n order basis heads bits pairs answers)
  | _, _, [], _, h => h
  | table, bits, .reduce i j quotients :: pairs, answer :: answers, h => by
    simp only [checkPairListArray, checkPairListWith]
    split
    · rename_i g
      obtain ⟨hi, hj⟩ := rowGuard_lt g
      exact checkPairListArray_related C n order basis heads hs _ _ pairs answers
        (recordArray_agree h hi hj)
    · trivial
  | _, _, .reduce .. :: _, [], _ => trivial
  | table, bits, .chain i j k :: pairs, answers, h => by
    simp only [checkPairListArray, checkPairListWith, knownArray_eq h]
    split
    · rename_i g
      obtain ⟨hi, hj⟩ := chainGuard_lt g
      exact checkPairListArray_related C n order basis heads hs _ _ pairs answers
        (recordArray_agree h (hs ▸ hi) (hs ▸ hj))
    · trivial

/-- `checkPairs` deciding every quotient identity first, in one batch, with an
`Array Bool` table. -/
def checkPairsBatched (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  let heads := basis.map (leading order)
  basis.toList.all (C.isCanonical n) &&
    heads.toList.all (fun head => match head with
      | some term => term.2 == 1
      | none => false) &&
    match checkPairListArray C n order basis heads (Array.replicate (basis.size * basis.size) false) pairs
        (combinations C n basis (rows C basis heads pairs)) with
    | none => false
    | some table => (List.range basis.size).all fun i => (List.range basis.size).all fun j =>
        knownArray heads table i j

theorem checkPairsBatched_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : checkPairsBatched C n order basis pairs = checkPairs C n order basis pairs := by
  unfold checkPairsBatched checkPairs
  have hr := checkPairListArray_related C n order basis (basis.map (leading order)) (by simp)
    (Array.replicate (basis.size * basis.size) false) 0 pairs
    (combinations C n basis (rows C basis (basis.map (leading order)) pairs))
    ⟨by simp, fun k => by simp only [Array.getElem?_replicate, Nat.zero_testBit]; split <;> rfl⟩
  rw [combinations_eq, checkPairListWith_eq] at hr
  simp only [combinations_eq]
  revert hr
  cases checkPairListArray C n order basis (basis.map (leading order))
      (Array.replicate (basis.size * basis.size) false) pairs
      ((rows C basis (basis.map (leading order)) pairs).map fun r => combination C n basis r.1 r.2) <;>
    cases checkPairList C n order basis (basis.map (leading order)) 0 pairs <;>
    intro hr <;> simp only [Related] at hr
  · rfl
  · simp only [knownArray_eq hr]
    rfl

end Hex.Groebner.Certificate
