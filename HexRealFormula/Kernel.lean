/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula.Syntax
public import HexMvPoly.Kernel

@[expose] public section

/-! List-form formulas and checked decoding of serialized trees and DAGs. -/

namespace Hex.RealFormula

namespace Kernel

/-- Serialized syntax; the enclosing record declares its coordinate arity. -/
inductive Body where
  /-- A comparison atom over an unchecked term list. -/
  | atom (p : MvPoly.Kernel.PolyList Int) (cmp : Cmp)
  /-- Truth. -/
  | tt
  /-- Falsity. -/
  | ff
  /-- Negation. -/
  | not (p : Body)
  /-- Conjunction. -/
  | and (p q : Body)
  /-- Disjunction. -/
  | or (p q : Body)
  /-- Biconditional. -/
  | iff (p q : Body)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Every exponent vector has the declared length, including zero terms. -/
def Body.Valid (n : Nat) : Body → Prop
  | .atom p _ => ∀ t ∈ p, t.1.length = n
  | .tt | .ff => True
  | .not p => p.Valid n
  | .and p q | .or p q | .iff p q => p.Valid n ∧ q.Valid n

/-- Validity is decidable, by structural recursion; compiled code uses `decideValidFast`. -/
instance instDecidableValid (n : Nat) (p : Body) : Decidable (p.Valid n) :=
  match p with
  | .atom ts _ => inferInstanceAs (Decidable (∀ t ∈ ts, t.1.length = n))
  | .tt | .ff => isTrue trivial
  | .not p => instDecidableValid n p
  | .and p q | .or p q | .iff p q =>
    letI := instDecidableValid n p
    letI := instDecidableValid n q
    inferInstanceAs (Decidable (p.Valid n ∧ q.Valid n))

/-- Whether `l` has exactly `n` entries, reading at most `n + 1` cells. -/
def hasLength : List α → Nat → Bool
  | [], n => n == 0
  | _ :: _, 0 => false
  | _ :: l, n + 1 => hasLength l n

/-- `hasLength l n` decides whether `l` has length exactly `n`. -/
theorem hasLength_iff : ∀ (l : List α) (n : Nat), hasLength l n = true ↔ l.length = n
  | [], n => by cases n <;> simp [hasLength]
  | _ :: _, 0 => by simp [hasLength]
  | _ :: l, n + 1 => by simp [hasLength, hasLength_iff l n]

/-- Compiled validity: each exponent list is checked against the arity by
`hasLength`, so a malformed list is rejected after at most `n + 1` cells, and
a failing left branch decides without visiting the right. -/
def decideValidFast (n : Nat) : (p : Body) → Decidable (p.Valid n)
  | .atom ts _ =>
    if h : ts.all (fun t => hasLength t.1 n) then
      isTrue fun t ht => (hasLength_iff _ _).1 (List.all_eq_true.1 h t ht)
    else
      isFalse fun hv => h (List.all_eq_true.2 fun t ht => (hasLength_iff _ _).2 (hv t ht))
  | .tt | .ff => isTrue trivial
  | .not p => decideValidFast n p
  | .and p q =>
    match decideValidFast n p with
    | isFalse h => isFalse fun hv => h hv.1
    | isTrue hp => match decideValidFast n q with
      | isFalse h => isFalse fun hv => h hv.2
      | isTrue hq => isTrue ⟨hp, hq⟩
  | .or p q =>
    match decideValidFast n p with
    | isFalse h => isFalse fun hv => h hv.1
    | isTrue hp => match decideValidFast n q with
      | isFalse h => isFalse fun hv => h hv.2
      | isTrue hq => isTrue ⟨hp, hq⟩
  | .iff p q =>
    match decideValidFast n p with
    | isFalse h => isFalse fun hv => h hv.1
    | isTrue hp => match decideValidFast n q with
      | isFalse h => isFalse fun hv => h hv.2
      | isTrue hq => isTrue ⟨hp, hq⟩

/-- Validity is decided by `decideValidFast` in compiled code. -/
@[csimp] theorem instDecidableValid_eq_fast : @instDecidableValid = @decideValidFast := by
  funext n p
  exact Subsingleton.elim _ _

/-- Check lengths before normalization can erase malformed zero terms.
Normalization is the bulk constructor `MvPoly.ofTerms`, whose compiled
implementation sorts once and combines duplicates in one pass. -/
def Body.decode (n : Nat) : Body → Option (RealFormula.QF n)
  | .atom p c => if p.all (fun t => t.1.length == n) then
      some (.atom ⟨MvPoly.ofTerms (p.map fun t => (MvPoly.Kernel.mono n t.1, t.2)), c⟩)
      else none
  | .tt => some .tt | .ff => some .ff
  | .not p => return .not (← p.decode n)
  | .and p q => return .and (← p.decode n) (← q.decode n)
  | .or p q => return .or (← p.decode n) (← q.decode n)
  | .iff p q => return .iff (← p.decode n) (← q.decode n)

/-- Push the exponents onto `a`, stopping with `none` at the first exponent past
the arity `n`. -/
def monoPush (n : Nat) : List Nat → Array Nat → Option (Array Nat)
  | [], a => some a
  | x :: xs, a => if a.size < n then monoPush n xs (a.push x) else none

/-- Starting from an array of at most `n` entries, `monoPush` succeeds exactly when the
exponents fit in the remaining `n - a.size` slots, and then appends them. -/
theorem monoPush_eq (n : Nat) (e : List Nat) (a : Array Nat) (h : a.size ≤ n) :
    monoPush n e a = if e.length ≤ n - a.size then some (a ++ e.toArray) else none := by
  induction e generalizing a with
  | nil => simp [monoPush]
  | cons x xs ih =>
    by_cases hx : a.size < n
    · rw [monoPush, ite_eq_left hx, ih (a.push x) (by simp; omega)]
      simp only [Array.size_push, List.length_cons]
      by_cases hl : xs.length ≤ n - (a.size + 1)
      · rw [ite_eq_left hl, ite_eq_left (by omega)]
        simp
      · rw [ite_eq_right hl, ite_eq_right (by omega)]
    · rw [monoPush, ite_eq_right hx, ite_eq_right (by simp; omega)]

/-- An exponent list of exactly `n` entries, converted to a monomial in one walk.
The array grows with the exponents read, and the walk stops at the first
exponent past the arity: it pushes at most `n` exponents and reads at most
`n + 1` list cells, so a long malformed list is rejected without reading its
tail. -/
def monoOfList? (n : Nat) (e : List Nat) : Option (Mono n) :=
  match monoPush n e #[] with
  | some a => if h : a.size = n then some ⟨a, h⟩ else none
  | none => none

/-- Checked monomials of a term list, each exponent list converted once. -/
def monoTerms? (n : Nat) : MvPoly.Kernel.PolyList Int → Option (List (Mono n × Int))
  | [] => some []
  | (e, c) :: ts => do
    let m ← monoOfList? n e
    let rest ← monoTerms? n ts
    return (m, c) :: rest

/-- `monoOfList?` accepts exactly the exponent lists of the declared length. -/
theorem monoOfList?_eq (n : Nat) (e : List Nat) :
    monoOfList? n e = if e.length = n then some (MvPoly.Kernel.mono n e) else none := by
  by_cases h : e.length = n
  · rw [monoOfList?, monoPush_eq n e #[] (by simp), ite_eq_left (by simp; omega)]
    simp only [Array.empty_append, List.size_toArray, h, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
    apply Vector.ext
    intro i hi
    simp only [MvPoly.Kernel.mono, Hex.Vector.getElem_ofFn']
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < e.length by omega)]
    simp
  · rw [monoOfList?, monoPush_eq n e #[] (by simp), ite_eq_right h]
    simp only [List.size_toArray, List.length_nil, Nat.sub_zero, Array.empty_append]
    by_cases hl : e.length ≤ n
    · rw [ite_eq_left hl]; simp [h]
    · rw [ite_eq_right hl]

/-- `monoTerms?` accepts exactly the term lists whose exponent lists all have the
declared length. -/
theorem monoTerms?_eq (n : Nat) (p : MvPoly.Kernel.PolyList Int) :
    monoTerms? n p = if p.all (fun t => t.1.length == n) then
      some (p.map fun t => (MvPoly.Kernel.mono n t.1, t.2)) else none := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨e, c⟩ := t
    simp only [monoTerms?, monoOfList?_eq, ih, List.all_cons, List.map_cons]
    by_cases he : e.length = n <;> by_cases hts : ts.all (fun t => t.1.length == n) <;>
      simp [he, hts]

/-- Compiled `Body.decode`: each exponent list is checked and converted once. -/
def Body.decodeFast (n : Nat) : Body → Option (RealFormula.QF n)
  | .atom p c => (monoTerms? n p).map fun ts => .atom ⟨MvPoly.ofTerms ts, c⟩
  | .tt => some .tt | .ff => some .ff
  | .not p => return .not (← p.decodeFast n)
  | .and p q => return .and (← p.decodeFast n) (← q.decodeFast n)
  | .or p q => return .or (← p.decodeFast n) (← q.decodeFast n)
  | .iff p q => return .iff (← p.decodeFast n) (← q.decodeFast n)

/-- `Body.decode` compiles to `Body.decodeFast`. -/
@[csimp] theorem Body.decode_eq_fast : @Body.decode = @Body.decodeFast := by
  funext n p
  induction p with
  | atom p c =>
    simp only [decode, decodeFast, monoTerms?_eq]
    split <;> rfl
  | tt | ff => rfl
  | not p ih => simp only [decode, decodeFast, ih]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [decode, decodeFast, ihp, ihq]

/-- A monomial's value at a list point, by repeated-squaring powers, stopping at
the shorter list. Powers use `Mono.powBySq`, as the typed evaluator does. -/
def evalMonoRat : List Rat → List Nat → Rat
  | x :: xs, e :: es => Mono.powBySq x e * evalMonoRat xs es
  | _, _ => 1

/-- A term list's value at a list point. -/
def evalTermsRat (ρ : List Rat) : MvPoly.Kernel.PolyList Int → Rat
  | [] => 0
  | (m, c) :: ts => (c : Rat) * evalMonoRat ρ m + evalTermsRat ρ ts

/-- Exact list arithmetic; use only after validating arity. -/
def Body.evalRat (ρ : List Rat) : Body → Bool
  | .atom p c => c.evalRat (evalTermsRat ρ p)
  | .tt => true | .ff => false
  | .not p => !p.evalRat ρ
  | .and p q => p.evalRat ρ && q.evalRat ρ
  | .or p q => p.evalRat ρ || q.evalRat ρ
  | .iff p q => p.evalRat ρ == q.evalRat ρ

/-- Kernel data has an explicit arity and schema version. -/
structure QF where
  /-- The schema version; only `1` is accepted. -/
  version : Nat := 1
  /-- The number of coordinates. -/
  arity : Nat
  /-- The serialized formula. -/
  body : Body
  deriving DecidableEq, BEq

/-- A validated list tree, evaluated by list arithmetic without `MvPoly` values. -/
structure Validated (n : Nat) where
  /-- The serialized formula. -/
  body : Body
  /-- Every exponent list has length `n`. -/
  valid : body.Valid n
  deriving DecidableEq

/-- Successful validation visits both sides even when a Boolean branch is unused;
a failing left branch stops the compiled check. -/
def QF.validate (p : QF) : Option (Validated p.arity) :=
  if p.version != 1 then none
  else if h : p.body.Valid p.arity then some ⟨p.body, h⟩ else none

/-- Evaluate a validated formula using only list arithmetic. -/
def Validated.evalRat (p : Validated n) (ρ : Fin n → Rat) : Bool :=
  p.body.evalRat (List.ofFn ρ)

/-- `evalTermsRat` at a point built on demand, forced at the first term. -/
def evalTermsOn (ρ : Thunk (List Rat)) : MvPoly.Kernel.PolyList Int → Rat
  | [] => 0
  | (m, c) :: ts => (c : Rat) * evalMonoRat ρ.get m + evalTermsOn ρ ts

/-- Forcing the point on demand does not change the value. -/
theorem evalTermsOn_eq (ρ : Thunk (List Rat)) (p : MvPoly.Kernel.PolyList Int) :
    evalTermsOn ρ p = evalTermsRat ρ.get p := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp [evalTermsOn, evalTermsRat, ih]

/-- `Body.evalRat` at a point built on demand: the list is forced at the first
term reached and shared by every later term. -/
def Body.evalRatOn (ρ : Thunk (List Rat)) : Body → Bool
  | .atom p c => c.evalRat (evalTermsOn ρ p)
  | .tt => true | .ff => false
  | .not p => !p.evalRatOn ρ
  | .and p q => p.evalRatOn ρ && q.evalRatOn ρ
  | .or p q => p.evalRatOn ρ || q.evalRatOn ρ
  | .iff p q => p.evalRatOn ρ == q.evalRatOn ρ

/-- Forcing the point on demand does not change the truth value. -/
theorem Body.evalRatOn_eq (ρ : Thunk (List Rat)) (p : Body) :
    p.evalRatOn ρ = p.evalRat ρ.get := by
  induction p <;> simp [evalRatOn, evalRat, evalTermsOn_eq, *]

/-- Compiled `Validated.evalRat`: the valuation list is built only if a term
is reached, and then once. -/
def Validated.evalRatFast (p : Validated n) (ρ : Fin n → Rat) : Bool :=
  p.body.evalRatOn (Thunk.mk fun _ => List.ofFn ρ)

/-- `Validated.evalRat` compiles to `Validated.evalRatFast`. -/
@[csimp] theorem Validated.evalRat_eq_fast : @Validated.evalRat = @Validated.evalRatFast := by
  funext n p ρ
  rw [Validated.evalRatFast, Body.evalRatOn_eq]
  rfl

/-- References address earlier nodes or explicit supplied input formulas. -/
inductive Node where
  /-- A comparison atom over an unchecked term list. -/
  | atom (p : MvPoly.Kernel.PolyList Int) (cmp : Cmp)
  /-- The supplied input formula with identifier `id`. -/
  | input (id : Nat)
  /-- Truth. -/
  | tt
  /-- Falsity. -/
  | ff
  /-- Negation of the node at index `p`. -/
  | not (p : Nat)
  /-- Conjunction of the nodes at indices `p` and `q`. -/
  | and (p q : Nat)
  /-- Disjunction of the nodes at indices `p` and `q`. -/
  | or (p q : Nat)
  /-- Biconditional of the nodes at indices `p` and `q`. -/
  | iff (p q : Nat)
  deriving Repr

/-- A formula certificate: an array of nodes and a root index. `Dag.decode` accepts it
only when every reference points to an earlier node or a supplied input and the root
is in range, so an accepted certificate is acyclic and topologically ordered. -/
structure Dag where
  /-- The schema version; only `1` is accepted. -/
  version : Nat := 1
  /-- The number of coordinates. -/
  arity : Nat
  /-- The nodes; `Dag.decode` accepts only references to earlier nodes and to
  supplied inputs. -/
  nodes : Array Node
  /-- The index of the node the certificate denotes, checked by `Dag.decode`. -/
  root : Nat
  deriving Repr

/-- All nodes and input identifiers are checked, including unreachable nodes.
Only references to the already decoded prefix are accepted. -/
def Dag.decode (d : Dag) (inputs : Array (RealFormula.QF d.arity)) :
    Option (RealFormula.QF d.arity) := do
  if d.version != 1 then none else do
    let mut decoded : Array (RealFormula.QF d.arity) := #[]
    for node in d.nodes do
      let p ← match node with
        | .atom p c => (Body.atom p c).decode d.arity
        | .input i => inputs[i]?
        | .tt => some .tt | .ff => some .ff
        | .not i => decoded[i]?.map RealFormula.QF.not
        | .and i j => decoded[i]?.bind fun p => decoded[j]?.map (RealFormula.QF.and p)
        | .or i j => decoded[i]?.bind fun p => decoded[j]?.map (RealFormula.QF.or p)
        | .iff i j => decoded[i]?.bind fun p => decoded[j]?.map (RealFormula.QF.iff p)
      decoded := decoded.push p
    decoded[d.root]?

end Kernel

/-- Encode normalized atoms as canonical kernel lists. -/
def QF.kernelBody : QF n → Kernel.Body
  | .atom a => .atom (MvPoly.Kernel.toList a.p) a.cmp
  | .tt => .tt | .ff => .ff
  | .not p => .not p.kernelBody
  | .and p q => .and p.kernelBody q.kernelBody
  | .or p q => .or p.kernelBody q.kernelBody
  | .iff p q => .iff p.kernelBody q.kernelBody

/-- The canonical kernel terms of a fixed-order polynomial: its terms in
reverse, emitted in one pass. -/
def Poly.kernelTerms (p : Poly n) : MvPoly.Kernel.PolyList Int :=
  p.terms.foldl (fun acc t => (t.1.toList, t.2) :: acc) []

/-- The fixed lexicographic order makes the reversed term list canonical, so
`Kernel.toList` returns it without normalizing. -/
theorem Poly.kernelTerms_eq (p : Poly n) : p.kernelTerms = MvPoly.Kernel.toList p := by
  have hrev : MvPoly.Kernel.isCanonical n
      (p.termsList.map fun t => (t.1.toList, t.2)).reverse = true := by
    rw [MvPoly.Kernel.isCanonical_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      simp
    · rw [List.pairwise_reverse, List.pairwise_map]
      exact p.sorted.imp fun {a b} h => by
        have h' : compare a.1.toList b.1.toList = Ordering.lt := by
          rw [List.compare_eq_compareLex]; exact h
        exact Std.compare_eq_lt.mp h'
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact p.nonzero u hu
  unfold Poly.kernelTerms
  rw [← Array.foldl_toList, List.foldl_flip_cons_eq_append, List.append_nil]
  unfold MvPoly.Kernel.toList
  simp only [hrev, ↓reduceIte]
  rfl

/-- Compiled `QF.kernelBody`: atoms emit their terms directly. -/
def QF.kernelBodyFast : QF n → Kernel.Body
  | .atom a => .atom a.p.kernelTerms a.cmp
  | .tt => .tt | .ff => .ff
  | .not p => .not p.kernelBodyFast
  | .and p q => .and p.kernelBodyFast q.kernelBodyFast
  | .or p q => .or p.kernelBodyFast q.kernelBodyFast
  | .iff p q => .iff p.kernelBodyFast q.kernelBodyFast

/-- `QF.kernelBody` compiles to `QF.kernelBodyFast`. -/
@[csimp] theorem QF.kernelBody_eq_fast : @QF.kernelBody = @QF.kernelBodyFast := by
  funext n p
  induction p with
  | atom a => simp only [kernelBody, kernelBodyFast, Poly.kernelTerms_eq]
  | tt | ff => rfl
  | not p ih => simp only [kernelBody, kernelBodyFast, ih]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [kernelBody, kernelBodyFast, ihp, ihq]

/-- Versioned serialization with explicit arity. -/
def QF.toKernel (p : QF n) : Kernel.QF := ⟨1, n, p.kernelBody⟩

/-- Decode only the requested arity and supported schema version. -/
def QF.ofKernel? (p : Kernel.QF) : Option (QF n) :=
  if p.version == 1 && p.arity == n then p.body.decode n else none

/-- Encoder output has the declared arity at every atom. -/
theorem QF.kernelBody_valid (p : QF n) : p.kernelBody.Valid n := by
  induction p with
  | atom a => exact (MvPoly.Kernel.toList_canonical a.p).1
  | tt | ff => trivial
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq => exact ⟨ihp, ihq⟩

/-- Decoding the list encoding recovers the original normalized syntax. -/
theorem QF.decode_kernelBody (p : QF n) : p.kernelBody.decode n = some p := by
  induction p with
  | atom a =>
    have h := (MvPoly.Kernel.toList_canonical a.p).1
    simp [kernelBody, Kernel.Body.decode, List.all_eq_true,
      ← MvPoly.Kernel.denote_eq_ofTerms, MvPoly.Kernel.denote_toList]
    exact fun a b hab => h (a, b) hab
  | tt | ff => rfl
  | not p ih => simp [kernelBody, Kernel.Body.decode, ih]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp [kernelBody, Kernel.Body.decode, ihp, ihq]

/-- Kernel serialization is a checked round trip. -/
theorem QF.ofKernel_toKernel (p : QF n) : ofKernel? p.toKernel = some p := by
  simp [ofKernel?, toKernel, decode_kernelBody]

end Hex.RealFormula
