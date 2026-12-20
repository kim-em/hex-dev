/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateReduction

@[expose] public section

/-! Compiled S-pair replay over digit codes.

`pairs` is `checkPairs` with native providers for `Coefficients.digits` and
`Coefficients.logs` (`ffi/pairs_digits.c`) that parse the basis once for the
whole pair list.
The provider's Lean body, `pairsDigitsAttemptPortable`, is `checkPairs` itself
on a range (`pairsDigitsFits`, `pairsDigitsClosed`) where every exponent fits a
machine word and every code the check forms with the field's `mul` and `neg`
is a code; outside it the body is `none` and `pairs` runs the portable check.
The table provider's body, `pairsLogsAttemptPortable`, is the same on tables
that fit 32-bit indices (`Table.fits`). `pairs_eq` states that the dispatch is
the specification. -/

namespace Hex.Groebner.Certificate

/-- Every exponent is below `2^31`. -/
def pairFits (f : Polynomial) : Bool :=
  f.all fun t => t.1.all (· < 2147483648)

/-- Terms of the basis and of every quotient row. -/
def pairsTerms (basis : Array Polynomial) (pairs : List Pair) : Nat :=
  basis.foldl (fun k f => k + f.length) 0 + pairs.foldl (fun k pair => match pair with
    | .reduce _ _ quotients => quotients.foldl (fun k e => k + e.2.length) k
    | .chain .. | .divide .. => k) 0

/-- Static part of the native range: `2 ≤ p < 2^32`, `p^k < 2^32`, at most 4096
variables, lexicographic or graded order, fewer than 4096 basis members, fewer
than `2^24` exponents in all terms of the basis and the quotient rows, which
bounds the provider's storage, every exponent below `2^31`, and no division
entry. -/
def pairsDigitsFits (p k n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  2 ≤ p && p < 4294967296 && p ^ k < 4294967296 && n ≤ 4096 &&
    (match order with | .block .. => false | _ => true) &&
    basis.size < 4096 && pairsTerms basis pairs * n < 16777216 && basis.toList.all pairFits &&
    pairs.all fun
      | .reduce _ _ quotients => quotients.all (pairFits ·.2)
      | .chain .. => true
      | .divide .. => false

/-- Every code the check forms is below `q`: `mul 1 c` for every basis code `c`
and its negation when nonzero (the S-polynomial terms of monic leading
coefficients), and `mul s t` for every code `s` of a quotient and `t` of the
basis member it addresses. -/
def pairsDigitsClosed (q : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat)
    (basis : Array Polynomial) (pairs : List Pair) : Bool :=
  basis.toList.all (fun f => f.all fun t =>
    let x := mul 1 t.2
    Nat.blt x q && (x == 0 || Nat.blt (neg x) q)) &&
  pairs.all fun
    | .reduce _ _ quotients => quotients.all fun e =>
      match basis[e.1]? with
      | some g => e.2.all fun s => g.all fun t => Nat.blt (mul s.2 t.2) q
      | none => true
    | .chain .. | .divide .. => true

/-- `checkPairs` over digit codes on the native range, `none` outside it. -/
def pairsDigitsAttemptPortable (p k : Nat) (mul : Nat → Nat → Nat) (neg : Nat → Nat) (n : Nat)
    (order : TermOrder) (basis : Array Polynomial) (pairs : List Pair) : Option Bool :=
  if pairsDigitsFits p k n order basis pairs && pairsDigitsClosed (p ^ k) mul neg basis pairs then
    some (checkPairs (.digits p k mul neg) n order basis pairs)
  else none

/-- Native S-pair replay over digit codes (`lean_hex_groebner_pairs_digits`, in
`ffi/pairs_digits.c`). All arguments are borrowed; no Lean object is retained
or mutated. The provider decides exactly the range of
`pairsDigitsAttemptPortable`, forming every product and negation with the
closures themselves, and then evaluates `checkPairs`: canonical basis, monic
leading terms, each pair entry in order against the table of justified pairs,
and finally every pair justified. A quotient row's identity is accumulated
in one hash table keyed by the exact exponent vector, as in
`combinationDigitsAttempt`: the digitwise negations of the S-polynomial's
terms and every nonzero product. Codes below `p^k` under digitwise addition
form the group `(ℤ/p)^k`, and the S-polynomial and the product sum are
canonical, so the row holds exactly when every accumulated code is zero; that
agreement is the audited native obligation, exercised by
`ExtensionConformance`. -/
@[extern "lean_hex_groebner_pairs_digits"]
def pairsDigitsAttempt (p k : @& Nat) (mul : @& (Nat → Nat → Nat)) (neg : @& (Nat → Nat))
    (n : @& Nat) (order : @& TermOrder) (basis : @& Array Polynomial) (pairs : @& List Pair) :
    Option Bool :=
  pairsDigitsAttemptPortable p k mul neg n order basis pairs

/-- A native answer is the portable check. -/
theorem pairsDigitsAttempt_some {p k : Nat} {mul : Nat → Nat → Nat} {neg : Nat → Nat} {n : Nat}
    {order : TermOrder} {basis : Array Polynomial} {pairs : List Pair} {answer : Bool}
    (h : pairsDigitsAttempt p k mul neg n order basis pairs = some answer) :
    answer = checkPairs (.digits p k mul neg) n order basis pairs := by
  simp only [pairsDigitsAttempt, pairsDigitsAttemptPortable] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- `checkPairs` over table digit codes on the native range, which adds
`Table.fits` to that of `pairsDigitsAttemptPortable`, and `none` outside it. -/
def pairsLogsAttemptPortable (p k : Nat) (T : Coefficients.Table) (n : Nat) (order : TermOrder)
    (basis : Array Polynomial) (pairs : List Pair) : Option Bool :=
  if T.fits && pairsDigitsFits p k n order basis pairs &&
      pairsDigitsClosed (p ^ k) T.mul T.neg basis pairs then
    some (checkPairs (.logs p k T) n order basis pairs)
  else none

/-- Native S-pair replay over table digit codes (`lean_hex_groebner_pairs_logs`,
in `ffi/pairs_digits.c`). All arguments are borrowed. It is the provider of
`pairsDigitsAttempt` with every product and negation evaluated as `T.mul` and
`T.neg` by lookups in copies of the tables instead of by closure calls
(`ffi/code_mul.h`), which return `none` exactly where `Table.fits` fails. The
agreement of those lookups with `Table.mul` and `Table.neg`, including their
default values outside the arrays, is part of the audited native obligation,
exercised by `ExtensionConformance`. -/
@[extern "lean_hex_groebner_pairs_logs"]
def pairsLogsAttempt (p k : @& Nat) (T : @& Coefficients.Table) (n : @& Nat)
    (order : @& TermOrder) (basis : @& Array Polynomial) (pairs : @& List Pair) : Option Bool :=
  pairsLogsAttemptPortable p k T n order basis pairs

/-- A native answer is the portable check. -/
theorem pairsLogsAttempt_some {p k : Nat} {T : Coefficients.Table} {n : Nat} {order : TermOrder}
    {basis : Array Polynomial} {pairs : List Pair} {answer : Bool}
    (h : pairsLogsAttempt p k T n order basis pairs = some answer) :
    answer = checkPairs (.logs p k T) n order basis pairs := by
  simp only [pairsLogsAttempt, pairsLogsAttemptPortable] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The S-pair check, natively for digit codes where supported. -/
def pairs (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List Pair) : Bool :=
  match C with
  | .digits p k mul neg =>
    match pairsDigitsAttempt p k mul neg n order basis entries with
    | some answer => answer
    | none => checkPairs (.digits p k mul neg) n order basis entries
  | .logs p k T =>
    match pairsLogsAttempt p k T n order basis entries with
    | some answer => answer
    | none => checkPairs (.logs p k T) n order basis entries
  | C => checkPairs C n order basis entries

/-- The dispatching check denotes its portable specification. -/
theorem pairs_eq (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (entries : List Pair) : pairs C n order basis entries = checkPairs C n order basis entries := by
  cases C with
  | digits p k mul neg =>
    show (match pairsDigitsAttempt p k mul neg n order basis entries with
      | some answer => answer
      | none => _) = _
    split
    · rename_i h; exact pairsDigitsAttempt_some h
    · rfl
  | logs p k T =>
    show (match pairsLogsAttempt p k T n order basis entries with
      | some answer => answer
      | none => _) = _
    split
    · rename_i h; exact pairsLogsAttempt_some h
    · rfl
  | prime | ops => rfl

end Hex.Groebner.Certificate
