/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Elim

@[expose] public section

/-!
The certificate route. An untrusted producer proposes, for every eliminated
quantifier, an output formula. The checker regenerates the exact elimination
and accepts the proposal only if the two are propositionally equivalent by the
sign truth table: after normalizing atoms, each distinct polynomial receives
each of the three signs, the six comparisons are read off the sign, and both
formulas must agree under every assignment. Real trichotomy makes this sound;
dependence between distinct polynomials is never used, so the test can only
under-approximate equivalence. The table has `3^m` rows for `m` distinct
polynomials and is bounded by an explicit replay budget.

Before the table, a proposal's trace rewrites the exact output by checked
exact rules: polynomial normalization with constant folding, scaling a
comparison by a nonzero rational (reversing it if negative), and guard-local
rewrites `p - q = Σ hᵢ*gᵢ` inside a conjunction whose other side contains the
equalities `gᵢ = 0`. The rewritten output, unchanged if the trace is empty, is
accepted without the table when it is the proposal itself.

The reference producer `simplify` removes repeated conjuncts and disjuncts and
folds constants, with an empty trace. The checker does not trust it.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

/-! # The sign truth table -/

/-- Every sign vector of length `k`, with entries `-1`, `0` and `1`. -/
def signVectors : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => (signVectors k).flatMap fun v => [-1 :: v, 0 :: v, 1 :: v]

/-- The sign assigned to `p` by pairing the polynomials `ps` with `v`. -/
def signOf (ps : List ListPoly) (v : List Int) (p : ListPoly) : Int :=
  match (ps.zip v).find? (·.1 == p) with
  | some (_, s) => s
  | none => 0

/-- Propositional equivalence of normalized formulas by the sign truth table,
declining when the table exceeds `maxRows`. -/
noncomputable def signEquiv (φ ψ : Formula) (maxRows : Nat) : Bool :=
  let ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  decide (3 ^ ps.length ≤ maxRows) &&
    (signVectors ps.length).all fun v => signEval (signOf ps v) φ == signEval (signOf ps v) ψ

/-! # The compiled sign table

`signEquiv` searches the polynomial list for every atom of every row and builds
all `3^d` rows before reading the first. The compiled table (`signEquivImpl`)
gives each atom the position of its polynomial once (`Indexed`), reads a row's
signs from an array, enumerates the rows in the same order without storing them,
stopping at the first disagreement, and tests `3^d ≤ maxRows` by division. -/

/-- `decide (3 ^ k ≤ m)`, by at most `k` divisions of `m`. -/
def threePowLe : Nat → Nat → Bool
  | 0, m => decide (1 ≤ m)
  | k + 1, m => if m < 3 then false else threePowLe k (m / 3)

/-- `threePowLe k m` decides `3 ^ k ≤ m`. -/
theorem threePowLe_eq : ∀ (k m : Nat), threePowLe k m = decide (3 ^ k ≤ m)
  | 0, m => by simp [threePowLe]
  | k + 1, m => by
    rw [threePowLe]
    split
    · rename_i h
      have : 3 ≤ 3 ^ (k + 1) := Nat.le_self_pow (by omega) 3
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      omega
    · rw [threePowLe_eq k (m / 3), Nat.pow_succ]
      simp only [decide_eq_decide]
      exact Nat.le_div_iff_mul_le (k := 3) (by decide)

/-- The position of the first `q` with `q == p` in `ps`. -/
def slot (p : ListPoly) : List ListPoly → Option Nat
  | [] => none
  | q :: qs => if q == p then some 0 else (slot p qs).map (· + 1)

/-- `slot p` counted from `i`, tail-recursively (`slotGo_eq`). -/
def slotGo (p : ListPoly) : List ListPoly → Nat → Option Nat
  | [], _ => none
  | q :: qs, i => if q == p then some i else slotGo p qs (i + 1)

/-- `slotGo p ps i` is `i` plus the position of the first `q` with `q == p` in `ps`, or `none`
when there is no such `q`. -/
theorem slotGo_eq (p : ListPoly) :
    ∀ (ps : List ListPoly) (i : Nat), slotGo p ps i = (slot p ps).map (· + i)
  | [], _ => rfl
  | q :: qs, i => by
    simp only [slotGo, slot]
    split
    · simp
    · rw [slotGo_eq p qs (i + 1), Option.map_map]
      congr 1; funext j; simp only [Function.comp_apply]; omega

/-- `slot` by the tail-recursive `slotGo` (`slot_eq_slotImpl`). -/
@[inline] def slotImpl (p : ListPoly) (ps : List ListPoly) : Option Nat := slotGo p ps 0

/-- `slotImpl p ps`, like `slot p ps`, is the position of the first `q` with `q == p` in `ps`, or
`none` when there is no such `q`. -/
@[csimp] theorem slot_eq_slotImpl : @slot = @slotImpl := by
  funext p ps; simp [slotImpl, slotGo_eq]

/-- `signOf ps v p` is the entry of `v` at the position `slot p ps` of `p` in `ps`, or `0` when `p`
does not occur in `ps` or `v` has no entry there. -/
theorem signOf_eq (p : ListPoly) : ∀ (ps : List ListPoly) (v : List Int),
    signOf ps v p = match slot p ps with
      | some i => v.getD i 0
      | none => 0
  | [], v => by simp [signOf, slot]
  | q :: qs, [] => by
    simp only [signOf, slot, List.zip_nil_right, List.find?_nil]
    split <;> rename_i h
    · split at h
      · simp_all
      · cases hs : slot p qs <;> simp_all
    · rfl
  | q :: qs, s :: v => by
    have ih := signOf_eq p qs v
    simp only [signOf] at ih ⊢
    simp only [List.zip_cons_cons, List.find?_cons, slot]
    by_cases hq : (q == p) = true
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at ⊢
      rw [ih]
      cases slot p qs <;> simp

/-- A formula whose atoms hold the position of their polynomial in a list. -/
inductive Indexed where
  | atom (i : Option Nat) (c : Cmp)
  | tt
  | ff
  | not (φ : Indexed)
  | and (φ ψ : Indexed)
  | or (φ ψ : Indexed)
  | iff (φ ψ : Indexed)

namespace Indexed

/-- `φ`, with each atom's polynomial replaced by its position in `ps`. -/
def ofFormula (ps : List ListPoly) : Formula → Indexed
  | .atom p c => .atom (slot p ps) c
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (ofFormula ps φ)
  | .and φ ψ => .and (ofFormula ps φ) (ofFormula ps ψ)
  | .or φ ψ => .or (ofFormula ps φ) (ofFormula ps ψ)
  | .iff φ ψ => .iff (ofFormula ps φ) (ofFormula ps ψ)

/-- Truth when the polynomial at position `i` has the sign `a[i]`, and a
polynomial at no position the sign `0`. -/
def eval (a : Array Int) : Indexed → Bool
  | .atom (some i) c => evalCmp c (a.getD i 0)
  | .atom none c => evalCmp c 0
  | .tt => true
  | .ff => false
  | .not φ => !eval a φ
  | .and φ ψ => eval a φ && eval a ψ
  | .or φ ψ => eval a φ || eval a ψ
  | .iff φ ψ => eval a φ == eval a ψ

/-- Evaluating `ofFormula ps φ` on `v.toArray` evaluates `φ` by comparing the integer at each atom
polynomial's first position in `ps` against zero. A missing polynomial or entry supplies the
integer zero. -/
theorem eval_ofFormula (ps : List ListPoly) (v : List Int) (φ : Formula) :
    (ofFormula ps φ).eval v.toArray = signEval (signOf ps v) φ := by
  induction φ with
  | atom p c =>
    simp only [ofFormula, signEval, signOf_eq]
    cases slot p ps with
    | none => rfl
    | some i => simp [eval, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  | tt | ff => rfl
  | not φ ih => simp only [ofFormula, eval, signEval, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => simp only [ofFormula, eval, signEval, ihφ, ihψ]
  | iff φ ψ ihφ ihψ =>
    simp only [ofFormula, eval, signEval, ihφ, ihψ]
    cases signEval (signOf ps v) φ <;> cases signEval (signOf ps v) ψ <;> rfl

/-- `ofFormula ps φ` is the `Formula.rebuild` of `φ` that replaces each atom's polynomial with its
optional first position in `ps` and preserves its comparison, constants, and connectives. -/
theorem ofFormula_eq_rebuild (ps : List ListPoly) (φ : Formula) :
    ofFormula ps φ = Formula.rebuild (fun p c => .atom (slot p ps) c) .tt .ff .not .and .or
      .iff φ := by
  induction φ <;> simp only [ofFormula, Formula.rebuild, *]

/-- `ofFormula ps`, recursing natively to depth `k` and rebuilding the subformulas below it
with `Formula.rebuildGo` (`ofFormulaCut_eq`). -/
def ofFormulaCut (ps : List ListPoly) : Nat → @& Formula → Indexed
  | 0, φ => Formula.rebuildGo (fun p c => .atom (slot p ps) c) .tt .ff .not .and .or
      .iff .tt [.visit φ] []
  | _ + 1, .atom p c => .atom (slot p ps) c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not φ => .not (ofFormulaCut ps k φ)
  | k + 1, .and φ ψ => .and (ofFormulaCut ps k φ) (ofFormulaCut ps k ψ)
  | k + 1, .or φ ψ => .or (ofFormulaCut ps k φ) (ofFormulaCut ps k ψ)
  | k + 1, .iff φ ψ => .iff (ofFormulaCut ps k φ) (ofFormulaCut ps k ψ)

/-- For every depth `k`, `ofFormulaCut ps k φ` is `ofFormula ps φ`: `φ` with each atom's
polynomial replaced by its optional first position in `ps`. -/
theorem ofFormulaCut_eq (ps : List ListPoly) :
    ∀ (k : Nat) (φ : Formula), ofFormulaCut ps k φ = ofFormula ps φ
  | 0, φ => by rw [ofFormulaCut, Formula.rebuildGo_single, ofFormula_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not φ => by simp only [ofFormulaCut, ofFormula, ofFormulaCut_eq ps k φ]
  | k + 1, .and φ ψ | k + 1, .or φ ψ | k + 1, .iff φ ψ => by
    simp only [ofFormulaCut, ofFormula, ofFormulaCut_eq ps k φ, ofFormulaCut_eq ps k ψ]

/-- `ofFormula` at bounded native stack (`ofFormula_eq_ofFormulaImpl`). -/
@[inline] def ofFormulaImpl (ps : List ListPoly) (φ : Formula) : Indexed := ofFormulaCut ps 64 φ

/-- `ofFormulaImpl ps φ`, like `ofFormula ps φ`, is `φ` with each atom's polynomial replaced by
its optional first position in `ps`. -/
@[csimp] theorem ofFormula_eq_ofFormulaImpl : @ofFormula = @ofFormulaImpl := by
  funext ps φ; exact (ofFormulaCut_eq ps 64 φ).symm

/-- A connective of `evalGo` waiting for the value of its first operand. -/
inductive Frame where
  | not
  | and (ψ : Indexed)
  | or (ψ : Indexed)
  | iffL (ψ : Indexed)
  | iffR (v : Bool)

/-- A bound on the steps `evalGo` takes for one pending connective. -/
noncomputable def Frame.cost : Frame → Nat
  | .not | .iffR _ => 1
  | .and ψ | .or ψ => 4 * sizeOf ψ + 2
  | .iffL ψ => 4 * sizeOf ψ + 3

/-- A bound on the steps `evalGo` takes from its current state. -/
noncomputable def evalCost : Indexed ⊕ Bool → Nat
  | .inl φ => 4 * sizeOf φ + 1
  | .inr _ => 0

/-- `eval a` with the pending connectives on the list `k`, at constant native stack: `.inl φ`
evaluates `φ`, and `.inr v` returns the value `v` to `k` (`evalGo_inl`). Like `&&` and `||`,
a connective skips its second operand when the first decides it. -/
def evalGo (a : Array Int) : Indexed ⊕ Bool → List Frame → Bool
  | .inl (.atom (some i) c), k => evalGo a (.inr (evalCmp c (a.getD i 0))) k
  | .inl (.atom none c), k => evalGo a (.inr (evalCmp c 0)) k
  | .inl .tt, k => evalGo a (.inr true) k
  | .inl .ff, k => evalGo a (.inr false) k
  | .inl (.not φ), k => evalGo a (.inl φ) (.not :: k)
  | .inl (.and φ ψ), k => evalGo a (.inl φ) (.and ψ :: k)
  | .inl (.or φ ψ), k => evalGo a (.inl φ) (.or ψ :: k)
  | .inl (.iff φ ψ), k => evalGo a (.inl φ) (.iffL ψ :: k)
  | .inr v, [] => v
  | .inr v, .not :: k => evalGo a (.inr !v) k
  | .inr v, .and ψ :: k => if v then evalGo a (.inl ψ) k else evalGo a (.inr false) k
  | .inr v, .or ψ :: k => if v then evalGo a (.inr true) k else evalGo a (.inl ψ) k
  | .inr v, .iffL ψ :: k => evalGo a (.inl ψ) (.iffR v :: k)
  | .inr w, .iffR v :: k => evalGo a (.inr (v == w)) k
termination_by s k => evalCost s + (k.map Frame.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [evalCost, Frame.cost]
  all_goals omega

/-- Running `evalGo a` on `.inl φ` with pending connectives `k` is running it on the value
`.inr (eval a φ)` with the same connectives. -/
theorem evalGo_inl (a : Array Int) :
    ∀ (φ : Indexed) (k : List Frame), evalGo a (.inl φ) k = evalGo a (.inr (eval a φ)) k
  | .atom (some _) _, _ | .atom none _, _ | .tt, _ | .ff, _ => by rw [evalGo]; rfl
  | .not φ, k => by rw [evalGo, evalGo_inl a φ, evalGo]; rfl
  | .and φ ψ, k => by
    rw [evalGo, evalGo_inl a φ, evalGo]
    simp only [eval]
    cases eval a φ <;> simp [evalGo_inl a ψ]
  | .or φ ψ, k => by
    rw [evalGo, evalGo_inl a φ, evalGo]
    simp only [eval]
    cases eval a φ <;> simp [evalGo_inl a ψ]
  | .iff φ ψ, k => by
    rw [evalGo, evalGo_inl a φ, evalGo, evalGo_inl a ψ, evalGo]
    rfl

/-- `eval a`, recursing natively to depth `k` and evaluating the subformulas below it with
`evalGo` (`evalCut_eq`). The depth is a `UInt8`, so the shallow path adds only an unboxed
zero test per node and an unboxed decrement on each non-tail call. -/
def evalCut (a : @& Array Int) (k : UInt8) (φ : @& Indexed) : Bool :=
  if k = 0 then evalGo a (.inl φ) [] else
  match φ with
  | .atom (some i) c => evalCmp c (a.getD i 0)
  | .atom none c => evalCmp c 0
  | .tt => true
  | .ff => false
  | .not φ => !evalCut a (k - 1) φ
  | .and φ ψ => evalCut a (k - 1) φ && evalCut a k ψ
  | .or φ ψ => evalCut a (k - 1) φ || evalCut a k ψ
  | .iff φ ψ => evalCut a (k - 1) φ == evalCut a (k - 1) ψ
termination_by structural φ

/-- For every depth `k`, `evalCut a k φ` is `eval a φ`: both evaluate the formula by applying
each atom's comparison to its supplied integer and zero. The integer comes from `a[i]`, with zero
for a missing index or array entry. -/
theorem evalCut_eq (a : Array Int) (φ : Indexed) : ∀ k : UInt8, evalCut a k φ = eval a φ := by
  induction φ with
  | atom i c =>
    intro k; unfold evalCut; split
    · rw [evalGo_inl, evalGo]
    · cases i <;> rfl
  | tt | ff =>
    intro k; unfold evalCut; split
    · rw [evalGo_inl, evalGo]
    · rfl
  | not φ ih =>
    intro k; unfold evalCut; split
    · rw [evalGo_inl, evalGo]
    · simp only [eval, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | iff φ ψ ihφ ihψ =>
    intro k; unfold evalCut; split
    · rw [evalGo_inl, evalGo]
    · simp only [eval, ihφ, ihψ]

/-- `eval` at bounded native stack (`eval_eq_evalImpl`). -/
@[inline] def evalImpl (a : Array Int) (φ : Indexed) : Bool := evalCut a 64 φ

/-- `evalImpl a φ` is `eval a φ`: both evaluate the formula by applying each atom's comparison
to its supplied integer and zero. The integer comes from `a[i]`, with zero for a missing index or
array entry. -/
@[csimp] theorem eval_eq_evalImpl : @eval = @evalImpl := by
  funext a φ; exact (evalCut_eq a φ 64).symm

/-- `eval` by native recursion, run on formulas that `shallow` admits (`evalNative_eq`). -/
def evalNative (a : @& Array Int) : @& Indexed → Bool
  | .atom (some i) c => evalCmp c (a.getD i 0)
  | .atom none c => evalCmp c 0
  | .tt => true
  | .ff => false
  | .not φ => !evalNative a φ
  | .and φ ψ => evalNative a φ && evalNative a ψ
  | .or φ ψ => evalNative a φ || evalNative a ψ
  | .iff φ ψ => evalNative a φ == evalNative a ψ

/-- `evalNative a φ` is `eval a φ`: both evaluate the formula by applying each atom's comparison
to its supplied integer and zero. The integer comes from `a[i]`, with zero for a missing index or
array entry. -/
theorem evalNative_eq : @evalNative = @eval := by
  funext a φ
  induction φ with
  | atom i c => cases i <;> rfl
  | tt | ff => rfl
  | not φ ih => simp only [evalNative, eval, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | iff φ ψ ihφ ihψ => simp only [evalNative, eval, ihφ, ihψ]

/-- What is left of the node budget `n` after a scan of `φ` that stops at depth `k`: `0` when
the budget runs out, or when some path from the root has more than `k` nodes. It inspects at
most `k` nodes along any path, so at most `k + 1` calls are active at once, and at most `n`
node occurrences in all, counting a shared subformula once per occurrence. -/
def fits (k : UInt8) (n : UInt32) (φ : @& Indexed) : UInt32 :=
  if k = 0 || n = 0 then 0 else
  match φ with
  | .atom .. | .tt | .ff => n - 1
  | .not φ => fits (k - 1) (n - 1) φ
  | .and φ ψ | .or φ ψ | .iff φ ψ =>
    let r := fits (k - 1) (n - 1) φ
    if r = 0 then 0 else fits (k - 1) r ψ
termination_by structural φ

/-- A sufficient test that `evalNative` runs `φ` at a native depth of at most 64: a scan of
fewer than 65536 node occurrences finds no path from the root of more than 64 nodes. A formula
of depth at most 64 with 65536 or more node occurrences fails it and takes `eval`. -/
@[inline] def shallow (φ : Indexed) : Bool := φ.fits 64 65536 != 0

end Indexed

/-- `G` holds on every sign vector of length `k + 1` exactly when, for every sign vector `w` of
length `k`, `G (s :: w)` holds for each `s` in `[-1, 0, 1]`. -/
theorem all_signVectors_succ' (k : Nat) (G : List Int → Bool) :
    (signVectors (k + 1)).all G = (signVectors k).all fun w => [-1, 0, 1].all fun s => G (s :: w) := by
  simp only [signVectors, List.all_flatMap]
  rfl

/-- `F` holds on every sign vector of length `j + 1` exactly when, for each `s` in `[-1, 0, 1]`,
`F (v ++ [s])` holds for every sign vector `v` of length `j`. -/
theorem all_signVectors_succ : ∀ (j : Nat) (F : List Int → Bool),
    (signVectors (j + 1)).all F = [-1, 0, 1].all fun s => (signVectors j).all fun v => F (v ++ [s])
  | 0, F => by simp [signVectors]
  | j + 1, F => by
    rw [all_signVectors_succ', all_signVectors_succ j]
    congr 1
    funext s
    rw [all_signVectors_succ']
    simp only [List.cons_append]

namespace SignTable

/-- `k r.2` if `r.1`, and `r` otherwise. -/
@[inline] def andThen (r : Bool × Array Int) (k : Array Int → Bool × Array Int) : Bool × Array Int :=
  match r with
  | (true, a) => k a
  | r => r

/-- If `r.1 = A`, `P r.2` holds, and `k` sends each array satisfying `P` to a result with first
component `B` and second component satisfying `P`, then `andThen r k` has first component `A && B`
and second component satisfying `P`. -/
theorem andThen_spec {P : Array Int → Prop} {r : Bool × Array Int}
    {k : Array Int → Bool × Array Int} {A B : Bool} (h1 : r.1 = A) (h2 : P r.2)
    (hk : ∀ a, P a → (k a).1 = B ∧ P (k a).2) :
    (andThen r k).1 = (A && B) ∧ P (andThen r k).2 := by
  obtain ⟨b, a⟩ := r
  simp only at h1 h2
  subst h1
  cases b
  · exact ⟨rfl, h2⟩
  · simpa [andThen] using hk a h2

/-- Whether `φ` and `ψ` agree on every row: the signs at positions `j` and above are
`a`'s, those below `j` run through every row, position `0` fastest, stopping at the
first disagreement. The array is updated in place when it is unshared, and returned. -/
def rowsFrom (φ ψ : Indexed) : Nat → Array Int → Bool × Array Int
  | 0, a => (φ.eval a == ψ.eval a, a)
  | j + 1, a =>
    andThen (rowsFrom φ ψ j (a.set! j (-1))) fun a =>
      andThen (rowsFrom φ ψ j (a.set! j 0)) fun a => rowsFrom φ ψ j (a.set! j 1)

/-- Setting position `q.length` of `q ++ x :: rest` to `s` gives `q ++ s :: rest`. -/
theorem set_concat (q rest : List Int) (x s : Int) :
    (q ++ x :: rest).set q.length s = q ++ s :: rest := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

/-- If the array `a` is `pre ++ rest` with `pre` of length `j`, then `rowsFrom φ ψ j a` reports
whether `φ` and `ψ` agree on `v ++ rest` for every sign vector `v` of length `j`, and returns an
array `pre' ++ rest` with `pre'` of length `j`. -/
theorem rowsFrom_spec (φ ψ : Indexed) : ∀ (j : Nat) (a : Array Int) (pre rest : List Int),
    a.toList = pre ++ rest → pre.length = j →
      (rowsFrom φ ψ j a).1 =
        (signVectors j).all (fun v => φ.eval (v ++ rest).toArray == ψ.eval (v ++ rest).toArray) ∧
      ∃ pre', (rowsFrom φ ψ j a).2.toList = pre' ++ rest ∧ pre'.length = j
  | 0, a, pre, rest, ha, hj => by
    rw [List.length_eq_zero_iff] at hj
    subst hj
    simp only [List.nil_append] at ha
    refine ⟨?_, [], by simpa [rowsFrom] using ha, rfl⟩
    simp [rowsFrom, signVectors, ← ha]
  | j + 1, a, pre, rest, ha, hj => by
    have hne : pre ≠ [] := List.ne_nil_of_length_eq_add_one hj
    -- `P b`: the signs of `b` from position `j` on are some `y` followed by `rest`.
    let P : Array Int → Prop := fun b => ∃ q y, b.toList = q ++ y :: rest ∧ q.length = j
    have step : ∀ (s : Int) (b : Array Int), P b →
        (rowsFrom φ ψ j (b.set! j s)).1 =
          (signVectors j).all (fun v => φ.eval (v ++ s :: rest).toArray ==
            ψ.eval (v ++ s :: rest).toArray) ∧ P (rowsFrom φ ψ j (b.set! j s)).2 := by
      intro s b ⟨q, y, hb, hq⟩
      have hb' : (b.set! j s).toList = q ++ s :: rest := by
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hb, ← hq, set_concat]
      obtain ⟨h1, q', hq', hl'⟩ := rowsFrom_spec φ ψ j _ q (s :: rest) hb' hq
      exact ⟨h1, q', s, hq', hl'⟩
    have ha' : P a := by
      refine ⟨pre.dropLast, pre.getLast hne, ?_, by simp [hj]⟩
      rw [ha]
      rw (occs := .pos [1]) [← List.dropLast_concat_getLast hne]
      simp
    obtain ⟨h1, h2⟩ := step (-1) a ha'
    obtain ⟨e1, e2⟩ := andThen_spec h1 h2 fun b hb =>
      andThen_spec (step 0 b hb).1 (step 0 b hb).2 fun c hc => step 1 c hc
    refine ⟨?_, ?_⟩
    · rw [rowsFrom, e1, all_signVectors_succ]
      simp [List.append_assoc]
    · obtain ⟨q, y, hq, hl⟩ := e2
      exact ⟨q ++ [y], by rw [rowsFrom, hq]; simp, by simp [hl]⟩

/-- `rowsFrom` with the evaluator `e` (`rowsWith_eval`). -/
@[specialize] def rowsWith (e : Array Int → Indexed → Bool) (φ ψ : Indexed) :
    Nat → Array Int → Bool × Array Int
  | 0, a => (e a φ == e a ψ, a)
  | j + 1, a =>
    andThen (rowsWith e φ ψ j (a.set! j (-1))) fun a =>
      andThen (rowsWith e φ ψ j (a.set! j 0)) fun a => rowsWith e φ ψ j (a.set! j 1)

/-- With the evaluator `Indexed.eval`, `rowsWith` is `rowsFrom`. The two traversals return the same
agreement flag and array. If `a` has at least `j` entries, the flag tests agreement for every
assignment of signs to the first `j` entries with the suffix fixed. -/
theorem rowsWith_eval (φ ψ : Indexed) :
    ∀ (j : Nat) (a : Array Int), rowsWith (fun a φ => φ.eval a) φ ψ j a = rowsFrom φ ψ j a
  | 0, _ => rfl
  | j + 1, a => by simp only [rowsWith, rowsFrom, rowsWith_eval φ ψ j]

/-- `rowsFrom`, evaluating every row by native recursion when both formulas are `shallow`,
and at bounded native stack otherwise (`rowsFrom_eq_rowsImpl`). The test is made once per
table. -/
def rowsImpl (φ ψ : Indexed) (j : Nat) (a : Array Int) : Bool × Array Int :=
  if φ.shallow && ψ.shallow then rowsWith Indexed.evalNative φ ψ j a
  else rowsWith (fun a φ => φ.eval a) φ ψ j a

/-- The two traversals return the same agreement flag and array. If `a` has at least `j` entries,
the flag tests agreement for every assignment of signs to the first `j` entries with the suffix
fixed. -/
@[csimp] theorem rowsFrom_eq_rowsImpl : @rowsFrom = @rowsImpl := by
  funext φ ψ j a
  unfold rowsImpl
  split <;> simp only [Indexed.evalNative_eq, rowsWith_eval]

/-- Whether `φ` and `ψ` agree on every row of `k` signs. -/
def agree (φ ψ : Indexed) (k : Nat) : Bool := (rowsFrom φ ψ k (Array.replicate k 0)).1

/-- `agree φ ψ k` holds exactly when `φ` and `ψ` take the same value on every sign vector of length
`k`. -/
theorem agree_eq (φ ψ : Indexed) (k : Nat) :
    agree φ ψ k = (signVectors k).all fun v => φ.eval v.toArray == ψ.eval v.toArray := by
  have := (rowsFrom_spec φ ψ k (Array.replicate k 0) (List.replicate k 0) [] (by simp)
    (by simp)).1
  simpa [agree] using this

end SignTable

/-- `signEquiv` through the compiled sign table (`signEquiv_eq_signEquivImpl`). -/
def signEquivImpl (φ ψ : Formula) (maxRows : Nat) : Bool :=
  let ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  threePowLe ps.length maxRows &&
    SignTable.agree (Indexed.ofFormula ps φ) (Indexed.ofFormula ps ψ) ps.length

/-- `signEquivImpl φ ψ maxRows`, like `signEquiv φ ψ maxRows`, decides whether `φ` and `ψ` agree
on every row of their sign truth table, and is `false` when the table has more than `maxRows`
rows. -/
@[csimp] theorem signEquiv_eq_signEquivImpl : @signEquiv = @signEquivImpl := by
  funext φ ψ maxRows
  simp only [signEquiv, signEquivImpl, SignTable.agree_eq, threePowLe_eq, Indexed.eval_ofFormula]

/-- Disjuncts of a formula. -/
noncomputable def disjuncts : Formula → List Formula
  | .or p q => disjuncts p ++ disjuncts q
  | p => [p]

/-- Conjuncts of a formula. -/
noncomputable def conjuncts : Formula → List Formula
  | .and p q => conjuncts p ++ conjuncts q
  | p => [p]

/-- `disjuncts φ` prepended to `acc`, visiting each node once. -/
def disjunctsOnto : Formula → List Formula → List Formula
  | .or p q, acc => disjunctsOnto p (disjunctsOnto q acc)
  | p, acc => p :: acc

/-- `conjuncts φ` prepended to `acc`, visiting each node once. -/
def conjunctsOnto : Formula → List Formula → List Formula
  | .and p q, acc => conjunctsOnto p (conjunctsOnto q acc)
  | p, acc => p :: acc

/-- `disjunctsOnto φ acc` flattens the outermost disjunctions of `φ` from left to right, taking a
formula with any other root constructor as one part, followed by `acc`. -/
theorem disjunctsOnto_eq : ∀ (φ : Formula) (acc : List Formula),
    disjunctsOnto φ acc = disjuncts φ ++ acc
  | .or p q, acc => by
    simp only [disjunctsOnto, disjuncts, disjunctsOnto_eq p, disjunctsOnto_eq q,
      List.append_assoc]
  | .atom .., _ | .tt, _ | .ff, _ | .not _, _ | .and .., _ | .iff .., _ => rfl

/-- `conjunctsOnto φ acc` flattens the outermost conjunctions of `φ` from left to right, taking a
formula with any other root constructor as one part, followed by `acc`. -/
theorem conjunctsOnto_eq : ∀ (φ : Formula) (acc : List Formula),
    conjunctsOnto φ acc = conjuncts φ ++ acc
  | .and p q, acc => by
    simp only [conjunctsOnto, conjuncts, conjunctsOnto_eq p, conjunctsOnto_eq q,
      List.append_assoc]
  | .atom .., _ | .tt, _ | .ff, _ | .not _, _ | .or .., _ | .iff .., _ => rfl

/-- The disjuncts of the formulas `todo`, right to left, prepended to `acc`: the pending
formulas are held on a list, so compiled code runs at constant native stack (`orLeaves_cons`). -/
def orLeaves : List Formula → List Formula → List Formula
  | [], acc => acc
  | .or p q :: todo, acc => orLeaves (q :: p :: todo) acc
  | .atom p c :: todo, acc => orLeaves todo (.atom p c :: acc)
  | .tt :: todo, acc => orLeaves todo (.tt :: acc)
  | .ff :: todo, acc => orLeaves todo (.ff :: acc)
  | .not p :: todo, acc => orLeaves todo (.not p :: acc)
  | .and p q :: todo, acc => orLeaves todo (.and p q :: acc)
  | .iff p q :: todo, acc => orLeaves todo (.iff p q :: acc)
termination_by todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; try omega)

/-- The conjuncts of the formulas `todo`, right to left, prepended to `acc`, at constant
native stack (`andLeaves_cons`). -/
def andLeaves : List Formula → List Formula → List Formula
  | [], acc => acc
  | .and p q :: todo, acc => andLeaves (q :: p :: todo) acc
  | .atom p c :: todo, acc => andLeaves todo (.atom p c :: acc)
  | .tt :: todo, acc => andLeaves todo (.tt :: acc)
  | .ff :: todo, acc => andLeaves todo (.ff :: acc)
  | .not p :: todo, acc => andLeaves todo (.not p :: acc)
  | .or p q :: todo, acc => andLeaves todo (.or p q :: acc)
  | .iff p q :: todo, acc => andLeaves todo (.iff p q :: acc)
termination_by todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; try omega)

/-- `orLeaves` on `φ :: todo` is `orLeaves` on `todo` with the disjuncts of `φ` prepended to `acc`.
-/
theorem orLeaves_cons : ∀ (φ : Formula) (todo acc : List Formula),
    orLeaves (φ :: todo) acc = orLeaves todo (disjunctsOnto φ acc)
  | .or p q, todo, acc => by rw [orLeaves, orLeaves_cons q, orLeaves_cons p]; rfl
  | .atom .., _, _ | .tt, _, _ | .ff, _, _ | .not _, _, _ | .and .., _, _ | .iff .., _, _ => by
    rw [orLeaves]; rfl

/-- `andLeaves` on `φ :: todo` is `andLeaves` on `todo` with the conjuncts of `φ` prepended to
`acc`. -/
theorem andLeaves_cons : ∀ (φ : Formula) (todo acc : List Formula),
    andLeaves (φ :: todo) acc = andLeaves todo (conjunctsOnto φ acc)
  | .and p q, todo, acc => by rw [andLeaves, andLeaves_cons q, andLeaves_cons p]; rfl
  | .atom .., _, _ | .tt, _, _ | .ff, _, _ | .not _, _, _ | .or .., _, _ | .iff .., _, _ => by
    rw [andLeaves]; rfl

/-- `disjunctsOnto`, recursing natively to depth `k` and collecting the disjuncts below it with
`orLeaves` (`orCut_eq`). -/
def orCut : Nat → Formula → List Formula → List Formula
  | 0, φ, acc => orLeaves [φ] acc
  | k + 1, .or p q, acc => orCut k p (orCut k q acc)
  | _ + 1, .atom p c, acc => .atom p c :: acc
  | _ + 1, .tt, acc => .tt :: acc
  | _ + 1, .ff, acc => .ff :: acc
  | _ + 1, .not p, acc => .not p :: acc
  | _ + 1, .and p q, acc => .and p q :: acc
  | _ + 1, .iff p q, acc => .iff p q :: acc

/-- `conjunctsOnto`, recursing natively to depth `k` and collecting the conjuncts below it with
`andLeaves` (`andCut_eq`). -/
def andCut : Nat → Formula → List Formula → List Formula
  | 0, φ, acc => andLeaves [φ] acc
  | k + 1, .and p q, acc => andCut k p (andCut k q acc)
  | _ + 1, .atom p c, acc => .atom p c :: acc
  | _ + 1, .tt, acc => .tt :: acc
  | _ + 1, .ff, acc => .ff :: acc
  | _ + 1, .not p, acc => .not p :: acc
  | _ + 1, .or p q, acc => .or p q :: acc
  | _ + 1, .iff p q, acc => .iff p q :: acc

/-- For every depth `k`, `orCut k φ acc` is `disjunctsOnto φ acc`: flatten the outermost
disjunctions of `φ` from left to right, taking a formula with any other root constructor as one
part, followed by `acc`. -/
theorem orCut_eq : ∀ (k : Nat) (φ : Formula) (acc : List Formula),
    orCut k φ acc = disjunctsOnto φ acc
  | 0, φ, acc => by rw [orCut, orLeaves_cons, orLeaves]
  | k + 1, .or p q, acc => by simp only [orCut, disjunctsOnto, orCut_eq k p, orCut_eq k q]
  | _ + 1, .atom .., _ | _ + 1, .tt, _ | _ + 1, .ff, _ | _ + 1, .not _, _ | _ + 1, .and .., _
  | _ + 1, .iff .., _ => rfl

/-- For every depth `k`, `andCut k φ acc` is `conjunctsOnto φ acc`: flatten the outermost
conjunctions of `φ` from left to right, taking a formula with any other root constructor as one
part, followed by `acc`. -/
theorem andCut_eq : ∀ (k : Nat) (φ : Formula) (acc : List Formula),
    andCut k φ acc = conjunctsOnto φ acc
  | 0, φ, acc => by rw [andCut, andLeaves_cons, andLeaves]
  | k + 1, .and p q, acc => by simp only [andCut, conjunctsOnto, andCut_eq k p, andCut_eq k q]
  | _ + 1, .atom .., _ | _ + 1, .tt, _ | _ + 1, .ff, _ | _ + 1, .not _, _ | _ + 1, .or .., _
  | _ + 1, .iff .., _ => rfl

/-- `disjunctsOnto` at bounded native stack (`disjunctsOnto_eq_disjunctsOntoImpl`). -/
@[inline] def disjunctsOntoImpl (φ : Formula) (acc : List Formula) : List Formula := orCut 64 φ acc

/-- `conjunctsOnto` at bounded native stack (`conjunctsOnto_eq_conjunctsOntoImpl`). -/
@[inline] def conjunctsOntoImpl (φ : Formula) (acc : List Formula) : List Formula := andCut 64 φ acc

/-- `disjunctsOntoImpl φ acc`, like `disjunctsOnto φ acc`, flattens the outermost disjunctions
of `φ` from left to right, taking a formula with any other root constructor as one part, followed
by `acc`. -/
@[csimp] theorem disjunctsOnto_eq_disjunctsOntoImpl : @disjunctsOnto = @disjunctsOntoImpl := by
  funext φ acc; exact (orCut_eq 64 φ acc).symm

/-- `conjunctsOntoImpl φ acc`, like `conjunctsOnto φ acc`, flattens the outermost conjunctions
of `φ` from left to right, taking a formula with any other root constructor as one part, followed
by `acc`. -/
@[csimp] theorem conjunctsOnto_eq_conjunctsOntoImpl : @conjunctsOnto = @conjunctsOntoImpl := by
  funext φ acc; exact (andCut_eq 64 φ acc).symm

/-- `disjuncts` in time linear in the formula (`disjuncts_eq_disjunctsImpl`); the
append-based form is quadratic on a left-deep chain. -/
def disjunctsImpl (φ : Formula) : List Formula := disjunctsOnto φ []

/-- `conjuncts` in time linear in the formula (`conjuncts_eq_conjunctsImpl`). -/
def conjunctsImpl (φ : Formula) : List Formula := conjunctsOnto φ []

/-- `disjunctsImpl φ`, like `disjuncts φ`, flattens the outermost disjunctions of `φ` from left
to right, taking a formula with any other root constructor as one part. -/
@[csimp] theorem disjuncts_eq_disjunctsImpl : @disjuncts = @disjunctsImpl := by
  funext φ; simp [disjunctsImpl, disjunctsOnto_eq]

/-- `conjunctsImpl φ`, like `conjuncts φ`, flattens the outermost conjunctions of `φ` from left
to right, taking a formula with any other root constructor as one part. -/
@[csimp] theorem conjuncts_eq_conjunctsImpl : @conjuncts = @conjunctsImpl := by
  funext φ; simp [conjunctsImpl, conjunctsOnto_eq]

/-! # Rewrite traces -/

/-- One checked rewrite of an atom, addressed by a path of child indices
(`0` for the only or left child, `1` for the right child). -/
inductive Step where
  /-- Normalize the atom's polynomial and fold it if constant. -/
  | fold (path : List Nat)
  /-- Replace `p ⋈ 0` by `q ⋈' 0` where `a*p = b*q` with `a, b ≠ 0`; `⋈'` is
  `⋈` reversed when `a*b < 0`. -/
  | scale (path : List Nat) (a b : Int) (q : ListPoly)
  /-- At `path`, a conjunction `G ∧ B`; replace the atom `p ⋈ 0` at `inner`
  within `B` by `q ⋈ 0`, where `p - q = Σ hᵢ*gᵢ` and each `gᵢ = 0` is a
  conjunct of `G`. The pairs are `(gᵢ, hᵢ)`. -/
  | guarded (path inner : List Nat) (gs : List (ListPoly × ListPoly)) (q : ListPoly)
  deriving DecidableEq, Repr

/-- Apply `f` to the subformula at `path`. -/
def modifyAt (f : Formula → Option Formula) : List Nat → Formula → Option Formula
  | [], φ => f φ
  | 0 :: path, .not p => (modifyAt f path p).map .not
  | 0 :: path, .and p q => (modifyAt f path p).map (.and · q)
  | 1 :: path, .and p q => (modifyAt f path q).map (.and p ·)
  | 0 :: path, .or p q => (modifyAt f path p).map (.or · q)
  | 1 :: path, .or p q => (modifyAt f path q).map (.or p ·)
  | 0 :: path, .iff p q => (modifyAt f path p).map (.iff · q)
  | 1 :: path, .iff p q => (modifyAt f path q).map (.iff p ·)
  | _, _ => none

/-- A formula with one child left out, as `modifyAt` descends. -/
inductive Hole where
  | not
  | andL (q : Formula)
  | andR (p : Formula)
  | orL (q : Formula)
  | orR (p : Formula)
  | iffL (q : Formula)
  | iffR (p : Formula)

/-- Put `φ` in the hole. -/
def Hole.fill : Hole → Formula → Formula
  | .not, φ => .not φ
  | .andL q, φ => .and φ q
  | .andR p, φ => .and p φ
  | .orL q, φ => .or φ q
  | .orR p, φ => .or p φ
  | .iffL q, φ => .iff φ q
  | .iffR p, φ => .iff p φ

/-- Fill the holes `hs`, innermost first. -/
def plug : List Hole → Formula → Formula
  | [], φ => φ
  | h :: hs, φ => plug hs (h.fill φ)

/-- `modifyAt f path φ` inside the holes `hs`, descending by tail calls (`modifyGo_eq`). -/
def modifyGo (f : Formula → Option Formula) : List Nat → Formula → List Hole → Option Formula
  | [], φ, hs => (f φ).map (plug hs)
  | 0 :: path, .not p, hs => modifyGo f path p (.not :: hs)
  | 0 :: path, .and p q, hs => modifyGo f path p (.andL q :: hs)
  | 1 :: path, .and p q, hs => modifyGo f path q (.andR p :: hs)
  | 0 :: path, .or p q, hs => modifyGo f path p (.orL q :: hs)
  | 1 :: path, .or p q, hs => modifyGo f path q (.orR p :: hs)
  | 0 :: path, .iff p q, hs => modifyGo f path p (.iffL q :: hs)
  | 1 :: path, .iff p q, hs => modifyGo f path q (.iffR p :: hs)
  | _, _, _ => none

/-- `modifyGo f path φ hs` is `modifyAt f path φ` with its result plugged into the holes `hs`. -/
theorem modifyGo_eq (f : Formula → Option Formula) :
    ∀ (path : List Nat) (φ : Formula) (hs : List Hole),
      modifyGo f path φ hs = (modifyAt f path φ).map (plug hs) := by
  intro path
  induction path with
  | nil => intro φ hs; rfl
  | cons i path ih =>
    intro φ hs
    rcases i with _ | _ | i <;> cases φ <;>
      simp [modifyGo, modifyAt, ih, Option.map_map, Function.comp_def, plug, Hole.fill]

/-- `modifyAt f`, recursing natively along the first `k` steps of the path and descending the
rest with `modifyGo` (`modifyCut_eq`). -/
def modifyCut (f : Formula → Option Formula) : Nat → List Nat → Formula → Option Formula
  | 0, path, φ => modifyGo f path φ []
  | _ + 1, [], φ => f φ
  | k + 1, 0 :: path, .not p => (modifyCut f k path p).map .not
  | k + 1, 0 :: path, .and p q => (modifyCut f k path p).map (.and · q)
  | k + 1, 1 :: path, .and p q => (modifyCut f k path q).map (.and p ·)
  | k + 1, 0 :: path, .or p q => (modifyCut f k path p).map (.or · q)
  | k + 1, 1 :: path, .or p q => (modifyCut f k path q).map (.or p ·)
  | k + 1, 0 :: path, .iff p q => (modifyCut f k path p).map (.iff · q)
  | k + 1, 1 :: path, .iff p q => (modifyCut f k path q).map (.iff p ·)
  | _, _, _ => none

/-- For every depth `k`, `modifyCut f k path φ` is `modifyAt f path φ`: `φ` with the subformula at
`path` replaced by its image under `f`, or `none` when `path` addresses no subformula or `f`
fails. -/
theorem modifyCut_eq (f : Formula → Option Formula) (k : Nat) :
    ∀ (path : List Nat) (φ : Formula), modifyCut f k path φ = modifyAt f path φ := by
  induction k with
  | zero =>
    intro path φ
    rw [modifyCut, modifyGo_eq]
    cases modifyAt f path φ <;> rfl
  | succ k ih =>
    intro path φ
    rcases path with _ | ⟨_ | _ | i, path⟩ <;> cases φ <;> simp [modifyCut, modifyAt, ih]

/-- `modifyAt` at native stack independent of the path length (`modifyAt_eq_modifyAtImpl`). -/
@[inline] def modifyAtImpl (f : Formula → Option Formula) (path : List Nat) (φ : Formula) :
    Option Formula :=
  modifyCut f 64 path φ

/-- `modifyAtImpl f path φ`, like `modifyAt f path φ`, is `φ` with the subformula at `path` replaced
by its image under `f`, or `none` when `path` addresses no subformula or `f` fails. -/
@[csimp] theorem modifyAt_eq_modifyAtImpl : @modifyAt = @modifyAtImpl := by
  funext f path φ; exact (modifyCut_eq f 64 path φ).symm

/-- `Σ hᵢ*gᵢ`, summed by balanced merging, so `r` rows of `T` terms in all cost
`O(T log (r + 1))` term visits rather than one pass over the growing sum per row. -/
def combination (gs : List (ListPoly × ListPoly)) : ListPoly :=
  MvPoly.Kernel.mergeRows gs.length (gs.map fun g => ListPoly.mul g.2 g.1)

/-- Scale an atom: see `Step.scale`. -/
def scaleAtom (a b : Int) (q : ListPoly) : Formula → Option Formula
  | .atom p c =>
    if a ≠ 0 ∧ b ≠ 0 ∧ MvPoly.Kernel.normalize (ListPoly.smul a p) = MvPoly.Kernel.normalize (ListPoly.smul b q) then
      some (.atom q (if 0 < a * b then c else negCmp c))
    else none
  | _ => none

/-- Rewrite an atom under guards: see `Step.guarded`. -/
def guardAtom (gs : List (ListPoly × ListPoly)) (q : ListPoly) : Formula → Option Formula
  | .atom p c =>
    if MvPoly.Kernel.normalize (ListPoly.sub p q) = MvPoly.Kernel.normalize (combination gs) then some (.atom q c)
    else none
  | _ => none

/-- Every guard `gᵢ = 0` is a conjunct of `g`. Compiled code indexes the
equations of `g` once (`guardsIn_eq_guardsInImpl`). -/
noncomputable def guardsIn (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  gs.all fun h => (conjuncts g).any fun c => c == .atom h.1 .eq

/-- Add the polynomial of an equation to `s`. -/
def insertEq (s : Std.HashSet ListPoly) : Formula → Std.HashSet ListPoly
  | .atom p .eq => s.insert p
  | _ => s

/-- After adding the polynomials of the equations among `cs` to `s`, the set contains `p` exactly
when `s` does or `.atom p .eq` is one of `cs`. -/
theorem contains_foldl_insertEq (p : ListPoly) :
    ∀ (cs : List Formula) (s : Std.HashSet ListPoly),
      (cs.foldl insertEq s).contains p = (s.contains p || cs.any fun c => c == .atom p .eq)
  | [], s => by simp
  | c :: cs, s => by
    rw [List.foldl_cons, contains_foldl_insertEq p cs, List.any_cons]
    cases c with
    | atom q cmp =>
      apply Bool.eq_iff_iff.mpr
      by_cases hq : q = p <;> cases cmp <;> simp [insertEq, hq, Std.HashSet.contains_insert]
    | _ => apply Bool.eq_iff_iff.mpr; simp [insertEq]

/-- `guardsIn` for at most two guards: the specification body. -/
def guardsInShort (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  gs.all fun h => (conjuncts g).any fun c => c == .atom h.1 .eq

/-- `guardsIn` with one hash-set lookup per guard. -/
def guardsInImpl (gs : List (ListPoly × ListPoly)) (g : Formula) : Bool :=
  if (gs.drop 2).isEmpty then guardsInShort gs g
  else
    let eqs := (conjuncts g).foldl insertEq ∅
    gs.all fun h => eqs.contains h.1

/-- `guardsInImpl gs g`, like `guardsIn gs g`, holds exactly when every guard equation `gᵢ = 0` of
`gs` occurs among the conjuncts of `g`. -/
@[csimp] theorem guardsIn_eq_guardsInImpl : @guardsIn = @guardsInImpl := by
  funext gs g
  unfold guardsInImpl
  split
  · rfl
  · simp only [guardsIn, contains_foldl_insertEq, Std.HashSet.contains_empty, Bool.false_or]

/-- Apply one step. -/
def Step.apply : Step → Formula → Option Formula
  | .fold path => modifyAt (fun
      | .atom p c => some (mkAtom (MvPoly.Kernel.normalize p) c)
      | _ => none) path
  | .scale path a b q => modifyAt (scaleAtom a b q) path
  | .guarded path inner gs q => modifyAt (fun
      | .and g body =>
        if guardsIn gs g then
          (modifyAt (guardAtom gs q) inner body).map (.and g ·)
        else none
      | _ => none) path

/-- Terms in a step's witness polynomials. -/
def Step.size : Step → Nat
  | .fold _ => 0
  | .scale _ _ _ q => q.length
  | .guarded _ _ gs q => q.length + (gs.map fun g => g.1.length + g.2.length).sum

/-- Within the node and term budgets. -/
def fits (budget : Budget) (φ : Formula) : Bool :=
  decide (Formula.nodeCount φ ≤ budget.maxNodes) && decide (Formula.termCount φ ≤ budget.maxTerms)

/-- Apply a trace in order. Each step's witnesses and each intermediate formula
must fit the budget. -/
noncomputable def applyTrace (budget : Budget) : List Step → Formula → Option Formula
  | [], φ => some φ
  | s :: ss, φ =>
    if s.size ≤ budget.maxTerms then
      match s.apply φ with
      | some ψ => if fits budget ψ then applyTrace budget ss ψ else none
      | none => none
    else none

/-! # Compiled trace replay

`applyTrace` recounts the whole formula after every step. The compiled replay
(`applyTraceImpl`) runs the first step as `applyTrace` does, counting its
result once in `O(f + T)` for `f` nodes and `T` polynomial terms, and then
adjusts the counts by the subformula each later step replaces. Each later
step's counting costs its path length plus the replaced and replacing
subformulas; the step's own work (`Step.size`, polynomial arithmetic and
normalization, guard lookup) is as before. -/

/-- An edit's result, with the node and term counts of the subformula it
replaced (`oN`, `oT`) and of its replacement (`nN`, `nT`), in one cell. -/
inductive Edit where
  | fail
  | done (ψ : Formula) (oN oT nN nT : Nat)

/-- Rebuild the context `k` around an edit's result. -/
@[inline] def Edit.wrap (k : Formula → Formula) : Edit → Edit
  | .fail => .fail
  | .done ψ oN oT nN nT => .done (k ψ) oN oT nN nT

/-- `f`, with the counts of its input and output. -/
def withCounts (f : Formula → Option Formula) (φ : Formula) : Edit :=
  match f φ with
  | some ψ => .done ψ (Formula.nodeCount φ) (Formula.termCount φ) (Formula.nodeCount ψ)
      (Formula.termCount ψ)
  | none => .fail

/-- `modifyAt`, for an edit that reports counts. -/
def modifyC (f : Formula → Edit) : List Nat → Formula → Edit
  | [], φ => f φ
  | 0 :: path, .not p => (modifyC f path p).wrap (.not ·)
  | 0 :: path, .and p q => (modifyC f path p).wrap (.and · q)
  | 1 :: path, .and p q => (modifyC f path q).wrap (.and p ·)
  | 0 :: path, .or p q => (modifyC f path p).wrap (.or · q)
  | 1 :: path, .or p q => (modifyC f path q).wrap (.or p ·)
  | 0 :: path, .iff p q => (modifyC f path p).wrap (.iff · q)
  | 1 :: path, .iff p q => (modifyC f path q).wrap (.iff p ·)
  | _, _ => .fail

/-- Wrapping an edit in `k` and then `k'` is wrapping it in their composite. -/
theorem Edit.wrap_wrap (k k' : Formula → Formula) (e : Edit) :
    (e.wrap k).wrap k' = e.wrap (fun ψ => k' (k ψ)) := by
  cases e <;> rfl

/-- Wrapping a failed edit fails; `simp` uses it as a definitional step, which leaves no constant in
the proof term. -/
theorem Edit.wrap_fail (k : Formula → Formula) : Edit.fail.wrap k = .fail := rfl

/-- `modifyC f path φ` inside the holes `hs`, descending by tail calls (`modifyCGo_eq`). -/
def modifyCGo (f : Formula → Edit) : List Nat → Formula → List Hole → Edit
  | [], φ, hs => (f φ).wrap (plug hs)
  | 0 :: path, .not p, hs => modifyCGo f path p (.not :: hs)
  | 0 :: path, .and p q, hs => modifyCGo f path p (.andL q :: hs)
  | 1 :: path, .and p q, hs => modifyCGo f path q (.andR p :: hs)
  | 0 :: path, .or p q, hs => modifyCGo f path p (.orL q :: hs)
  | 1 :: path, .or p q, hs => modifyCGo f path q (.orR p :: hs)
  | 0 :: path, .iff p q, hs => modifyCGo f path p (.iffL q :: hs)
  | 1 :: path, .iff p q, hs => modifyCGo f path q (.iffR p :: hs)
  | _, _, _ => .fail

/-- `modifyCGo f path φ hs` is `modifyC f path φ` with its result plugged into the holes `hs`. -/
theorem modifyCGo_eq (f : Formula → Edit) :
    ∀ (path : List Nat) (φ : Formula) (hs : List Hole),
      modifyCGo f path φ hs = (modifyC f path φ).wrap (plug hs) := by
  intro path
  induction path with
  | nil => intro φ hs; rfl
  | cons i path ih =>
    intro φ hs
    rcases i with _ | _ | i <;> cases φ <;>
      simp [modifyCGo, modifyC, ih, Edit.wrap_wrap, Edit.wrap_fail, plug, Hole.fill]

/-- `modifyC f`, recursing natively along the first `k` steps of the path and descending the
rest with `modifyCGo` (`modifyCCut_eq`). -/
def modifyCCut (f : Formula → Edit) : Nat → List Nat → Formula → Edit
  | 0, path, φ => modifyCGo f path φ []
  | _ + 1, [], φ => f φ
  | k + 1, 0 :: path, .not p => (modifyCCut f k path p).wrap (.not ·)
  | k + 1, 0 :: path, .and p q => (modifyCCut f k path p).wrap (.and · q)
  | k + 1, 1 :: path, .and p q => (modifyCCut f k path q).wrap (.and p ·)
  | k + 1, 0 :: path, .or p q => (modifyCCut f k path p).wrap (.or · q)
  | k + 1, 1 :: path, .or p q => (modifyCCut f k path q).wrap (.or p ·)
  | k + 1, 0 :: path, .iff p q => (modifyCCut f k path p).wrap (.iff · q)
  | k + 1, 1 :: path, .iff p q => (modifyCCut f k path q).wrap (.iff p ·)
  | _, _, _ => .fail

/-- For every depth `k`, `modifyCCut f k path φ` is `modifyC f path φ`: the edit `f` of the
subformula at `path`, with its result put back into `φ` and its counts kept, or a failed edit
when `path` addresses no subformula or `f` fails. -/
theorem modifyCCut_eq (f : Formula → Edit) (k : Nat) :
    ∀ (path : List Nat) (φ : Formula), modifyCCut f k path φ = modifyC f path φ := by
  induction k with
  | zero =>
    intro path φ
    rw [modifyCCut, modifyCGo_eq]
    cases modifyC f path φ <;> rfl
  | succ k ih =>
    intro path φ
    rcases path with _ | ⟨_ | _ | i, path⟩ <;> cases φ <;> simp [modifyCCut, modifyC, ih]

/-- `modifyC` at native stack independent of the path length (`modifyC_eq_modifyCImpl`). -/
@[inline] def modifyCImpl (f : Formula → Edit) (path : List Nat) (φ : Formula) : Edit :=
  modifyCCut f 64 path φ

/-- `modifyCImpl f path φ`, like `modifyC f path φ`, is the edit `f` of the subformula at `path`,
with its result put back into `φ` and its counts kept, or a failed edit when `path` addresses
no subformula or `f` fails. -/
@[csimp] theorem modifyC_eq_modifyCImpl : @modifyC = @modifyCImpl := by
  funext f path φ; exact (modifyCCut_eq f 64 path φ).symm

/-- An edit of `φ` that agrees with `g` and whose result has the counts of `φ`,
less those of the replaced subformula, plus those of its replacement. -/
def Edit.Good (φ : Formula) (g : Formula → Option Formula) : Edit → Prop
  | .fail => g φ = none
  | .done ψ oN oT nN nT => g φ = some ψ ∧
      Formula.nodeCount ψ + oN = Formula.nodeCount φ + nN ∧
      Formula.termCount ψ + oT = Formula.termCount φ + nT

/-- When `f φ` succeeds, `withCounts f φ` returns the replacement with node and term counts that
account for the change from `φ` to it, and when `f φ` fails it returns a failed edit. -/
theorem withCounts_good (f : Formula → Option Formula) (φ : Formula) :
    (withCounts f φ).Good φ f := by
  unfold withCounts
  cases h : f φ with
  | none => exact h
  | some ψ => exact ⟨h, by omega, by omega⟩

private theorem modifyAt_not (g : Formula → Option Formula) (path : List Nat) (p : Formula) :
    modifyAt g (0 :: path) (.not p) = (modifyAt g path p).map .not := rfl
private theorem modifyAt_and₀ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (0 :: path) (.and p q) = (modifyAt g path p).map (.and · q) := rfl
private theorem modifyAt_and₁ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (1 :: path) (.and p q) = (modifyAt g path q).map (.and p ·) := rfl
private theorem modifyAt_or₀ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (0 :: path) (.or p q) = (modifyAt g path p).map (.or · q) := rfl
private theorem modifyAt_or₁ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (1 :: path) (.or p q) = (modifyAt g path q).map (.or p ·) := rfl
private theorem modifyAt_iff₀ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (0 :: path) (.iff p q) = (modifyAt g path p).map (.iff · q) := rfl
private theorem modifyAt_iff₁ (g : Formula → Option Formula) (path : List Nat) (p q : Formula) :
    modifyAt g (1 :: path) (.iff p q) = (modifyAt g path q).map (.iff p ·) := rfl

/-- If `f` agrees with `g` on failure and on the replacement formula, and its counts account for
each successful replacement, then editing at `path` agrees with `modifyAt g path` and its counts
account for the change in the whole formula. -/
theorem modifyC_good {f : Formula → Edit} {g : Formula → Option Formula}
    (hf : ∀ φ, (f φ).Good φ g) :
    ∀ (path : List Nat) (φ : Formula), (modifyC f path φ).Good φ (modifyAt g path)
  | [], φ => hf φ
  | 0 :: path, .not p => by
    have ih := modifyC_good hf path p
    simp only [modifyC]
    cases h : modifyC f path p with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_not]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_not], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 0 :: path, .and p q => by
    have ih := modifyC_good hf path p
    simp only [modifyC]
    cases h : modifyC f path p with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_and₀]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_and₀], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 1 :: path, .and p q => by
    have ih := modifyC_good hf path q
    simp only [modifyC]
    cases h : modifyC f path q with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_and₁]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_and₁], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 0 :: path, .or p q => by
    have ih := modifyC_good hf path p
    simp only [modifyC]
    cases h : modifyC f path p with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_or₀]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_or₀], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 1 :: path, .or p q => by
    have ih := modifyC_good hf path q
    simp only [modifyC]
    cases h : modifyC f path q with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_or₁]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_or₁], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 0 :: path, .iff p q => by
    have ih := modifyC_good hf path p
    simp only [modifyC]
    cases h : modifyC f path p with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_iff₀]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_iff₀], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 1 :: path, .iff p q => by
    have ih := modifyC_good hf path q
    simp only [modifyC]
    cases h : modifyC f path q with
    | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, ih, modifyAt_iff₁]
    | done ψ oN oT nN nT =>
      rw [h] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simp [h1, modifyAt_iff₁], ?_, ?_⟩ <;>
        simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
  | 0 :: _, .atom .. | 0 :: _, .tt | 0 :: _, .ff | 1 :: _, .atom .. | 1 :: _, .tt | 1 :: _, .ff
  | 1 :: _, .not _ => rfl
  | (_ + 2) :: _, φ => by cases φ <;> rfl

/-- `Step.apply`, reporting the counts of the subformula it replaces. -/
def Step.applyC : Step → Formula → Edit
  | .fold path => modifyC (withCounts fun
      | .atom p c => some (mkAtom (MvPoly.Kernel.normalize p) c)
      | _ => none) path
  | .scale path a b q => modifyC (withCounts (scaleAtom a b q)) path
  | .guarded path inner gs q => modifyC (fun
      | .and g body =>
        if guardsIn gs g then (modifyC (withCounts (guardAtom gs q)) inner body).wrap (.and g ·)
        else .fail
      | _ => .fail) path

/-- `s.applyC φ` has the same success or failure as `s.apply φ`, and on success it returns the
same formula and its old and new node and term counts account for the change in the whole
formula. -/
theorem Step.applyC_good (s : Step) (φ : Formula) : (s.applyC φ).Good φ s.apply := by
  cases s with
  | fold path => exact modifyC_good (withCounts_good _) path φ
  | scale path a b q => exact modifyC_good (withCounts_good _) path φ
  | guarded path inner gs q =>
    refine modifyC_good (fun χ => ?_) path φ
    cases χ with
    | and g body =>
      simp only
      split
      · have ih := modifyC_good (withCounts_good (guardAtom gs q)) inner body
        cases h : modifyC (withCounts (guardAtom gs q)) inner body with
        | fail => rw [h] at ih; simp only [Edit.Good] at ih; simp [Edit.wrap, Edit.Good, *]
        | done ψ oN oT nN nT =>
          rw [h] at ih
          obtain ⟨h1, h2, h3⟩ := ih
          refine ⟨by simp [*], ?_, ?_⟩ <;>
            simp only [Formula.nodeCount, Formula.termCount] at * <;> omega
      · simp [Edit.Good, *]
    | _ => simp [Edit.Good]

/-- `applyTrace` from the node and term counts `k`, `t` of `φ`. -/
def applyTraceFrom (budget : Budget) : Nat → Nat → List Step → Formula → Option Formula
  | _, _, [], φ => some φ
  | k, t, s :: ss, φ =>
    if s.size ≤ budget.maxTerms then
      match s.applyC φ with
      | .done ψ oN oT nN nT =>
        let k := k + nN - oN
        if k ≤ budget.maxNodes then
          let t := t + nT - oT
          if t ≤ budget.maxTerms then applyTraceFrom budget k t ss ψ else none
        else none
      | .fail => none
    else none

/-- Started from the exact node and term counts of `φ`, `applyTraceFrom` makes the same successive
edits as `applyTrace`. Both fail at the same inapplicable step or failed step-size, node, or term
budget check. -/
theorem applyTraceFrom_eq (budget : Budget) :
    ∀ (ss : List Step) (φ : Formula),
      applyTraceFrom budget (Formula.nodeCount φ) (Formula.termCount φ) ss φ =
        applyTrace budget ss φ
  | [], φ => rfl
  | s :: ss, φ => by
    simp only [applyTraceFrom, applyTrace]
    split
    · have hg := s.applyC_good φ
      cases h : s.applyC φ with
      | fail => rw [h] at hg; simp only [Edit.Good] at hg; simp [hg]
      | done ψ oN oT nN nT =>
        rw [h] at hg
        obtain ⟨h1, h2, h3⟩ := hg
        have e1 : Formula.nodeCount φ + nN - oN = Formula.nodeCount ψ := by omega
        have e2 : Formula.termCount φ + nT - oT = Formula.termCount ψ := by omega
        simp only [h1, e1, e2, fits, applyTraceFrom_eq budget ss ψ]
        by_cases a : Formula.nodeCount ψ ≤ budget.maxNodes <;>
          by_cases b : Formula.termCount ψ ≤ budget.maxTerms <;> simp [a, b]
    · rfl

/-- `applyTrace`, counting the first step's result once and adjusting the
counts after that (`applyTrace_eq_applyTraceImpl`). -/
def applyTraceImpl (budget : Budget) : List Step → Formula → Option Formula
  | [], φ => some φ
  | s :: ss, φ =>
    if s.size ≤ budget.maxTerms then
      match s.apply φ with
      | some ψ =>
        let k := Formula.nodeCount ψ
        if k ≤ budget.maxNodes then
          let t := Formula.termCount ψ
          if t ≤ budget.maxTerms then applyTraceFrom budget k t ss ψ else none
        else none
      | none => none
    else none

/-- `applyTraceImpl budget ss φ`, like `applyTrace budget ss φ`, applies the steps `ss` to `φ` in
order, and fails when a step does not apply, has witnesses of more than `budget.maxTerms` terms,
or produces a formula outside the node and term budgets. -/
@[csimp] theorem applyTrace_eq_applyTraceImpl : @applyTrace = @applyTraceImpl := by
  funext budget ss φ
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [applyTrace, applyTraceImpl]
    split
    · split
      · rename_i ψ _
        have e := applyTraceFrom_eq budget ss ψ
        by_cases h1 : Formula.nodeCount ψ ≤ budget.maxNodes <;>
          by_cases h2 : Formula.termCount ψ ≤ budget.maxTerms <;> simp [fits, h1, h2, e]
      · rfl
    · rfl

/-- A proposed elimination output with the trace rewriting the exact output
towards it. -/
structure Proposal where
  /-- The proposed quantifier-free elimination result. -/
  output : Formula
  /-- The ordered list of proposed rewrites of the exact elimination result. -/
  trace : List Step := []
  deriving DecidableEq, Repr

/-! # Checkers -/

/-- `decide (l.length ≤ k)`, reading at most `k + 1` cells. -/
def lengthLe {α : Type} : List α → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: l, k + 1 => lengthLe l k

/-- `lengthLe l k` decides `l.length ≤ k`. -/
theorem lengthLe_eq {α : Type} : ∀ (l : List α) (k : Nat), lengthLe l k = decide (l.length ≤ k)
  | [], _ => by simp [lengthLe]
  | _ :: _, 0 => by simp [lengthLe]
  | _ :: l, k + 1 => by simp [lengthLe, lengthLe_eq l k]

/-- The checks on a proposal that do not depend on the eliminated formula. -/
def Proposal.admissible (n : Nat) (budget : Budget) (p : Proposal) : Bool :=
  decide (p.output.Valid n) && fits budget p.output && lengthLe p.trace budget.maxSteps

namespace Kernel

/-- Accept the proposal `p` as the elimination of the last coordinate of `φ`
(arity `n + 1`) under `q` when its output is valid at arity `n` and fits the
node and term budgets, its trace fits `maxSteps`, and elimination and trace
replay succeed. The output must equal the replay result syntactically or agree
with it on all rows of the normalized sign table, within `maxRows`. -/
noncomputable def checkElim (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Bool :=
  match elimQuant q n φ budget with
  | .success χ =>
    match applyTrace budget p.trace χ with
    | some χ =>
      let ψ := p.output
      decide (ψ.Valid n) && fits budget ψ && decide (p.trace.length ≤ budget.maxSteps) &&
        (ψ == χ ||
          signEquiv (Formula.normalizeAtoms χ) (Formula.normalizeAtoms ψ) maxRows)
    | none => false
  | .declined _ => false

/-- `checkElim`, rejecting an overlong trace or an invalid or oversized output
before eliminating (`checkElim_eq_checkElimImpl`). -/
def checkElimImpl (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Bool :=
  p.admissible n budget &&
    match elimQuant q n φ budget with
    | .success χ =>
      match applyTrace budget p.trace χ with
      | some χ =>
        Formula.eqv p.output χ ||
          signEquiv (Formula.normalizeAtoms χ) (Formula.normalizeAtoms p.output) maxRows
      | none => false
    | .declined _ => false

/-- Both checkers accept exactly when the proposed output is valid at arity `n` and fits the size
budget, elimination and replay of a trace within the step limit succeed, and the replay result
either equals `p.output` syntactically or agrees with `p.output` on every row of a sign table
within `maxRows`, after normalizing both formulas' atom polynomials. -/
@[csimp] theorem checkElim_eq_checkElimImpl : @checkElim = @checkElimImpl := by
  funext q n φ p budget maxRows
  unfold checkElim checkElimImpl Proposal.admissible
  rw [lengthLe_eq]
  simp only [Formula.eqv_eq_beq]
  split
  · split
    · rfl
    · simp
  · simp

/-- Check a certificate for the prefix `qs` over the free arity `n`: one
proposed output per quantifier, in prefix order (the outermost quantifier's
output first). On acceptance, returns the outermost proposal's output. With an
empty prefix and certificate, returns the input matrix if it is valid at arity
`n`. -/
def checkPrefix (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Formula :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then some φ else none
  | q :: qs, p :: rest =>
    match checkPrefix (n + 1) qs φ rest budget maxRows with
    | some χ => if checkElim q n χ p budget maxRows then some p.output else none
    | none => none
  | _, _ => none

/-- One step of `checkPrefix`: a quantifier, the free arity below it and its proposal. -/
abbrev PrefixStep := Quantifier × Nat × Proposal

/-- The steps of the prefix `qs` over the free arity `n` with the certificate `cert`, innermost
first, before `acc`: the arity reached, whether the prefix and the certificate have the same
length, and the steps. -/
def prefixSteps (n : Nat) : List Quantifier → List Proposal → List PrefixStep →
    Nat × Bool × List PrefixStep
  | [], [], acc => (n, true, acc)
  | q :: qs, p :: rest, acc => prefixSteps (n + 1) qs rest ((q, n, p) :: acc)
  | _, _, acc => (n, false, acc)

/-- `prefixSteps` from the accumulator `acc` is `prefixSteps` from the empty accumulator, with `acc`
appended to the steps. -/
theorem prefixSteps_acc (n : Nat) (qs : List Quantifier) (cert : List Proposal)
    (acc : List PrefixStep) :
    prefixSteps n qs cert acc =
      ((prefixSteps n qs cert []).1, (prefixSteps n qs cert []).2.1,
        (prefixSteps n qs cert []).2.2 ++ acc) := by
  induction qs generalizing n cert acc with
  | nil => cases cert <;> rfl
  | cons q qs ih =>
    cases cert with
    | nil => rfl
    | cons p rest =>
      simp only [prefixSteps]
      rw [ih, ih (acc := [_])]
      simp

/-- One step of `checkPrefix` on the output of the steps inside it. -/
def prefixStep (budget : Budget) (maxRows : Nat) : Option Formula → PrefixStep → Option Formula
  | some χ, (q, n, p) => if checkElim q n χ p budget maxRows then some p.output else none
  | none, _ => none

/-- `checkPrefix` as a left fold over its steps, innermost first, which compiled code runs at
constant native stack (`checkPrefix_eq_checkPrefixImpl`). -/
def checkPrefixImpl (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Formula :=
  match prefixSteps n qs cert [] with
  | (m, true, ss) =>
    ss.foldl (prefixStep budget maxRows) (if decide (φ.Valid m) then some φ else none)
  | (_, false, _) => none

/-- Both checkers return `φ` for an empty prefix and certificate when `φ` is valid at arity `n`.
For a nonempty prefix, they return the output of the outermost proposal after validating the
matrix at arity `n + qs.length` and accepting one proposal per quantifier from the inside out.
Rejection returns `none`. -/
@[csimp] theorem checkPrefix_eq_checkPrefixImpl : @checkPrefix = @checkPrefixImpl := by
  funext n qs φ cert budget maxRows
  induction qs generalizing n cert with
  | nil => cases cert <;> rfl
  | cons q qs ih =>
    cases cert with
    | nil => rfl
    | cons p rest =>
      rw [checkPrefix, ih]
      simp only [checkPrefixImpl, prefixSteps]
      rw [prefixSteps_acc (acc := [(q, n, p)])]
      rcases prefixSteps (n + 1) qs rest [] with ⟨m, _ | _, ss⟩
      · rfl
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases List.foldl (prefixStep budget maxRows) _ ss <;> rfl

/-- Why `checkElim q n χ p` rejects the proposal `p`, assuming it does. -/
def rejection (q : Quantifier) (n : Nat) (χ : Formula) (p : Proposal) (budget : Budget)
    (maxRows : Nat) : Reason :=
  if !p.admissible n budget then .certificateRejected else
  match elimQuant q n χ budget with
  | .declined r => r
  | .success χ' =>
    match applyTrace budget p.trace χ' with
    | none => .certificateRejected
    | some χ' =>
      let ψ := p.output
      let ps := dedup (Formula.polys (Formula.normalizeAtoms χ') ++
        Formula.polys (Formula.normalizeAtoms ψ))
      if !threePowLe ps.length maxRows then .replayBudget else .certificateRejected

/-- `checkPrefix`, innermost first, stopping at the first failing step with its
coordinate and reason. -/
def checkSteps (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) : Except (Nat × Reason) Formula :=
  match qs, cert with
  | [], [] => if decide (φ.Valid n) then .ok φ else .error (n, .malformed)
  | q :: qs, p :: rest =>
    match checkSteps (n + 1) qs φ rest budget maxRows with
    | .error e => .error e
    | .ok χ =>
      if checkElim q n χ p budget maxRows then .ok p.output
      else .error (n, rejection q n χ p budget maxRows)
  | _, _ => .error (n, .certificateRejected)

/-- One step of `checkSteps` on the result of the steps inside it. -/
def checkStep (budget : Budget) (maxRows : Nat) :
    Except (Nat × Reason) Formula → PrefixStep → Except (Nat × Reason) Formula
  | .ok χ, (q, n, p) =>
    if checkElim q n χ p budget maxRows then .ok p.output
    else .error (n, rejection q n χ p budget maxRows)
  | .error e, _ => .error e

/-- `checkSteps` as a left fold over its steps, innermost first, which compiled code runs at
constant native stack (`checkSteps_eq_checkStepsImpl`). -/
def checkStepsImpl (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) : Except (Nat × Reason) Formula :=
  match prefixSteps n qs cert [] with
  | (m, true, ss) =>
    ss.foldl (checkStep budget maxRows)
      (if decide (φ.Valid m) then .ok φ else .error (m, .malformed))
  | (m, false, _) => .error (m, .certificateRejected)

/-- Both checkers return `φ` for an empty prefix and certificate when `φ` is valid at arity `n`.
For a nonempty prefix, they return the output of the outermost proposal after validating the
matrix at arity `n + qs.length` and accepting one proposal per quantifier from the inside out.
A length mismatch returns the arity reached after the matching outer prefix and
`.certificateRejected`. An invalid matrix returns the expected matrix arity and `.malformed`. A
failed proposal returns the coordinate being eliminated and its rejection reason, stopping at the
first failure from the inside out. -/
@[csimp] theorem checkSteps_eq_checkStepsImpl : @checkSteps = @checkStepsImpl := by
  funext n qs φ cert budget maxRows
  induction qs generalizing n cert with
  | nil => cases cert <;> rfl
  | cons q qs ih =>
    cases cert with
    | nil => rfl
    | cons p rest =>
      rw [checkSteps, ih]
      simp only [checkStepsImpl, prefixSteps]
      rw [prefixSteps_acc (acc := [(q, n, p)])]
      rcases prefixSteps (n + 1) qs rest [] with ⟨m, _ | _, ss⟩
      · rfl
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases List.foldl (checkStep budget maxRows) _ ss <;> rfl

/-- Why `checkPrefix` rejects a certificate. Returns `none` for an accepted
certificate. A length mismatch reports the arity reached after the matching
outer prefix, with `certificateRejected`. If the lengths match, an invalid
matrix reports the expected matrix arity, with `malformed`. Otherwise the first failing step,
checked innermost first, reports its coordinate and either the eliminator's
decline reason or the proposal's rejection reason. For an admissible proposal
(`Proposal.admissible`), the diagnostic reruns the elimination and, if it
succeeds, attempts the trace replay again. A diagnostic only; nothing is proved
about it. -/
def failure (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option (Nat × Reason) :=
  match checkSteps n qs φ cert budget maxRows with
  | .ok _ => none
  | .error e => some e

/-- Decide a sentence from a certificate. -/
def decideCert (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget := {}) (maxRows : Nat := 100000) : Option Bool :=
  (checkPrefix 0 qs φ cert budget maxRows).map evalClosed

end Kernel

namespace SignTable

/-- `andThen`, in a monad. -/
@[inline] def andThenM {m : Type → Type} [Monad m] (r : m (Bool × Array Int))
    (k : Array Int → m (Bool × Array Int)) : m (Bool × Array Int) := do
  match ← r with
  | (true, a) => k a
  | r => pure r

/-- `rowsFrom`, running `tick` before each row. -/
def rowsFromM {m : Type → Type} [Monad m] (tick : m Unit) (φ ψ : Indexed) :
    Nat → Array Int → m (Bool × Array Int)
  | 0, a => do
    tick
    pure (φ.eval a == ψ.eval a, a)
  | j + 1, a =>
    andThenM (rowsFromM tick φ ψ j (a.set! j (-1))) fun a =>
      andThenM (rowsFromM tick φ ψ j (a.set! j 0)) fun a => rowsFromM tick φ ψ j (a.set! j 1)

/-- In `Id` with `tick := pure ()`, `rowsFromM` is `rowsFrom`. The two traversals return the same
agreement flag and array. If `a` has at least `j` entries, the flag tests agreement for every
assignment of signs to the first `j` entries with the suffix fixed. -/
theorem rowsFromM_id (φ ψ : Indexed) :
    ∀ (j : Nat) (a : Array Int), Id.run (rowsFromM (pure ()) φ ψ j a) = rowsFrom φ ψ j a
  | 0, a => rfl
  | j + 1, a => by
    have hn : ∀ (r : Id (Bool × Array Int)) (k : Array Int → Id (Bool × Array Int)),
        Id.run (andThenM r k) = andThen (Id.run r) fun a => Id.run (k a) := by
      intro r k
      obtain ⟨b, a⟩ := r
      cases b <;> rfl
    simp only [rowsFromM, rowsFrom, hn, rowsFromM_id φ ψ j]

/-- `rowsFromM` with the evaluator `e` (`rowsWithM_eval`). -/
@[specialize] def rowsWithM {m : Type → Type} [Monad m] (tick : m Unit)
    (e : Array Int → Indexed → Bool) (φ ψ : Indexed) : Nat → Array Int → m (Bool × Array Int)
  | 0, a => do
    tick
    pure (e a φ == e a ψ, a)
  | j + 1, a =>
    andThenM (rowsWithM tick e φ ψ j (a.set! j (-1))) fun a =>
      andThenM (rowsWithM tick e φ ψ j (a.set! j 0)) fun a => rowsWithM tick e φ ψ j (a.set! j 1)

/-- With the evaluator `Indexed.eval`, `rowsWithM tick` is `rowsFromM tick`. The two traversals
return the same agreement flag and array. If `a` has at least `j` entries, the flag tests agreement
for every assignment of signs to the first `j` entries with the suffix fixed. Both run `tick` before
each row they visit. -/
theorem rowsWithM_eval {m : Type → Type} [Monad m] (tick : m Unit) (φ ψ : Indexed) :
    ∀ (j : Nat) (a : Array Int),
      rowsWithM tick (fun a φ => φ.eval a) φ ψ j a = rowsFromM tick φ ψ j a
  | 0, _ => rfl
  | j + 1, a => by simp only [rowsWithM, rowsFromM, rowsWithM_eval tick φ ψ j]

/-- `rowsFromM`, choosing the evaluator once per table as `rowsImpl` does
(`rowsFromM_eq_rowsMImpl`). -/
def rowsMImpl {m : Type → Type} [Monad m] (tick : m Unit) (φ ψ : Indexed) (j : Nat)
    (a : Array Int) : m (Bool × Array Int) :=
  if φ.shallow && ψ.shallow then rowsWithM tick Indexed.evalNative φ ψ j a
  else rowsWithM tick (fun a φ => φ.eval a) φ ψ j a

/-- The two traversals return the same agreement flag and array. If `a` has at least `j` entries,
the flag tests agreement for every assignment of signs to the first `j` entries with the suffix
fixed. Both run `tick` before each row they visit. -/
@[csimp] theorem rowsFromM_eq_rowsMImpl : @rowsFromM = @rowsMImpl := by
  funext m _ tick φ ψ j a
  unfold rowsMImpl
  split <;> simp only [Indexed.evalNative_eq, rowsWithM_eval]

end SignTable

/-- `signEquiv`, running `tick` before each row of the sign table, which it
enumerates as `signEquivImpl` does. -/
def signEquivM {m : Type → Type} [Monad m] (tick : m Unit) (φ ψ : Formula) (maxRows : Nat) :
    m Bool :=
  let ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  if threePowLe ps.length maxRows then
    return (← SignTable.rowsFromM tick (Indexed.ofFormula ps φ) (Indexed.ofFormula ps ψ) ps.length
      (Array.replicate ps.length 0)).1
  else pure false

/-- In `Id` with the trivial `tick`, `signEquivM`, like `signEquiv`, decides whether `φ` and `ψ`
agree on every row of their sign truth table, and is `false` when the table has more than
`maxRows` rows. -/
theorem signEquivM_id (φ ψ : Formula) (maxRows : Nat) :
    Id.run (signEquivM (pure ()) φ ψ maxRows) = signEquiv φ ψ maxRows := by
  rw [signEquiv_eq_signEquivImpl]
  unfold signEquivM signEquivImpl SignTable.agree
  dsimp only
  split
  · rename_i h
    simp only [h, Bool.true_and, Id.run_bind, SignTable.rowsFromM_id]
    rfl
  · rename_i h
    simp only [Bool.not_eq_true] at h
    simp [h]

/-- `Kernel.checkElim`, running `tick` before each test point of the
re-elimination and each row of the sign table. A proposal that fails
`Proposal.admissible` is rejected at once, without eliminating or ticking. -/
def checkElimM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (n : Nat)
    (φ : Formula) (p : Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) : m Bool := do
  if p.admissible n budget then
    match ← elimQuantM tick q n φ budget with
    | .success χ =>
      match applyTrace budget p.trace χ with
      | some χ =>
        if Formula.eqv p.output χ then pure true
        else signEquivM tick (Formula.normalizeAtoms χ) (Formula.normalizeAtoms p.output) maxRows
      | none => pure false
    | .declined _ => pure false
  else pure false

/-- In `Id` with `tick := pure ()`, both checkers accept exactly when the proposed output is valid
at arity `n` and fits the size budget, elimination and replay of a trace within the step limit
succeed, and the replay result either equals `p.output` syntactically or agrees with `p.output` on
every row of a sign table within `maxRows`, after normalizing both formulas' atom polynomials. -/
theorem checkElimM_id (q : Quantifier) (n : Nat) (φ : Formula) (p : Proposal) (budget : Budget)
    (maxRows : Nat) :
    Id.run (checkElimM (pure ()) q n φ p budget maxRows) =
      Kernel.checkElim q n φ p budget maxRows := by
  rw [Kernel.checkElim_eq_checkElimImpl]
  unfold checkElimM Kernel.checkElimImpl
  split <;> rename_i h
  · simp only [h, Bool.true_and, Id.run_bind, elimQuantM_id]
    split
    · split
      · split <;> rename_i h'
        · simp [h']
        · simp only [h', Bool.false_or]
          exact signEquivM_id _ _ _
      · rfl
    · rfl
  · simp only [Bool.not_eq_true] at h
    simp [h]

/-- The steps `ss` of `Kernel.checkPrefix`, innermost first, from the output `r` of the steps
inside them, as `Kernel.prefixStep`, running `tick` before each step's check. -/
def prefixStepsM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) (maxRows : Nat) :
    Option Formula → List Kernel.PrefixStep → m (Option Formula)
  | none, _ => pure none
  | r, [] => pure r
  | some χ, (q, n, p) :: ss => do
    tick
    let ok ← checkElimM tick q n χ p budget maxRows
    prefixStepsM tick budget maxRows (if ok then some p.output else none) ss

/-- `prefixStepsM` in `Id` with the trivial `tick` is the left fold of `Kernel.prefixStep` over `ss`
from `r`. -/
theorem prefixStepsM_id (budget : Budget) (maxRows : Nat) :
    ∀ (r : Option Formula) (ss : List Kernel.PrefixStep),
      Id.run (prefixStepsM (pure ()) budget maxRows r ss) =
        ss.foldl (Kernel.prefixStep budget maxRows) r
  | none, [] => rfl
  | none, _ :: ss => by
    rw [prefixStepsM, List.foldl_cons, Kernel.prefixStep]
    induction ss with
    | nil => rfl
    | cons _ ss ih => rw [List.foldl_cons, Kernel.prefixStep]; exact ih
  | some _, [] => rfl
  | some χ, (q, n, p) :: ss => by
    simp only [prefixStepsM, Id.run_bind, pure_bind, checkElimM_id, List.foldl_cons,
      Kernel.prefixStep]
    exact prefixStepsM_id budget maxRows _ ss

/-- `Kernel.checkPrefix`, running `tick` before each step's check. The steps run innermost
first from a list (`Kernel.prefixSteps`), at constant native stack in the compiled `Id` and `EIO`
specializations. -/
def checkPrefixM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (cert : List Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option Formula) :=
  match Kernel.prefixSteps n qs cert [] with
  | (k, true, ss) =>
    prefixStepsM tick budget maxRows (if decide (φ.Valid k) then some φ else none) ss
  | (_, false, _) => pure none

/-- In `Id` with `tick := pure ()`, both checkers return `φ` for an empty prefix and certificate
when `φ` is valid at arity `n`. For a nonempty prefix, they return the output of the outermost
proposal after validating the matrix at arity `n + qs.length` and accepting one proposal per
quantifier from the inside out. Rejection returns `none`. -/
theorem checkPrefixM_id (n : Nat) (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) :
    Id.run (checkPrefixM (pure ()) n qs φ cert budget maxRows) =
      Kernel.checkPrefix n qs φ cert budget maxRows := by
  rw [Kernel.checkPrefix_eq_checkPrefixImpl, checkPrefixM, Kernel.checkPrefixImpl]
  rcases Kernel.prefixSteps n qs cert [] with ⟨k, _ | _, ss⟩
  · rfl
  · exact prefixStepsM_id budget maxRows _ ss

/-- `Kernel.decideCert`, running `tick` before each step's check. -/
def decideCertM {m : Type → Type} [Monad m] (tick : m Unit) (qs : List Quantifier)
    (φ : Formula) (cert : List Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option Bool) := do
  return (← checkPrefixM tick 0 qs φ cert budget maxRows).map Kernel.evalClosed

/-- In `Id` with `tick := pure ()`, both procedures return the Boolean value of the formula
accepted at free arity zero, which is the matrix for an empty prefix and the output of the
outermost proposal otherwise. Both return `none` on rejection. -/
theorem decideCertM_id (qs : List Quantifier) (φ : Formula) (cert : List Proposal)
    (budget : Budget) (maxRows : Nat) :
    Id.run (decideCertM (pure ()) qs φ cert budget maxRows) =
      Kernel.decideCert qs φ cert budget maxRows := by
  simp only [decideCertM, Kernel.decideCert, Id.run_bind, checkPrefixM_id]
  rfl

/-! # The reference producer -/

/-- Pending work of `simplifyGo`: a formula to simplify, or the `n` simplified disjuncts or
conjuncts on top of the result list to combine, or a negation to apply. -/
inductive SimplifyFrame where
  | visit (φ : Formula)
  | or (n : Nat)
  | and (n : Nat)
  | not

section
/-- `Formula` is inhabited by `.tt`. -/
local instance : Inhabited Formula := ⟨.tt⟩

/-- `simplify` over the pending work `todo` onto the results `rs`, at constant native stack. -/
partial def simplifyGo : List SimplifyFrame → List Formula → Formula
  | [], [] => .tt
  | [], r :: _ => r
  | .visit φ :: todo, rs =>
    match φ with
    | .or .. =>
      let ds := disjuncts φ
      simplifyGo (ds.map .visit ++ .or ds.length :: todo) rs
    | .and .. =>
      let cs := conjuncts φ
      simplifyGo (cs.map .visit ++ .and cs.length :: todo) rs
    | .not p => simplifyGo (.visit p :: .not :: todo) rs
    | p => simplifyGo todo (p :: rs)
  | .or n :: todo, rs =>
    simplifyGo todo (mkOrList (Formula.dedup (rs.take n).reverse) :: rs.drop n)
  | .and n :: todo, rs =>
    simplifyGo todo ((Formula.dedup (rs.take n).reverse).foldr mkAnd .tt :: rs.drop n)
  | .not :: todo, [] => simplifyGo todo []
  | .not :: todo, r :: rs => simplifyGo todo (mkNot r :: rs)

end

/-- Remove repeated conjuncts and disjuncts, keeping each one's last occurrence, and fold
constants. The surviving children keep their order. -/
def simplify (φ : Formula) : Formula := simplifyGo [.visit φ] []

/-- The steps of `produceM`: the quantifiers `ss` with their free arities, innermost first,
above the certificate `cert` produced for the quantifiers inside them. -/
def produceSteps {m : Type → Type} [Monad m] (tick : m Unit) (φ : Formula) (budget : Budget)
    (maxRows : Nat) : List Proposal → List (Quantifier × Nat) → m (Option (List Proposal))
  | cert, [] => pure (some cert)
  | cert, (q, n) :: ss => do
    let inner := (cert.head?.map (·.output)).getD φ
    tick
    match ← elimQuantM tick q n inner budget with
    | .success χ =>
      let ψ := simplify χ
      tick
      let ψ := if ← checkElimM tick q n inner { output := ψ } budget maxRows then ψ else χ
      produceSteps tick φ budget maxRows ({ output := ψ } :: cert) ss
    | .declined _ => pure none

/-- Produce a certificate for the prefix `qs` in prefix order, running `tick`
before each elimination and each replay check: eliminate innermost first, try
the simplified output with an empty trace, and keep the exact output when the
check rejects the simplification. Returns `none` when an elimination declines. The quantifiers
run innermost first from a list (`produceSteps`), at constant native stack in
the compiled `Id` and `EIO` specializations. -/
def produceM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option (List Proposal)) :=
  produceSteps tick φ budget maxRows [] (qs.zipIdx n).reverse

/-- Produce one proposal per quantifier of `qs`, in prefix order. Each step
eliminates innermost first, tries the simplified output with an empty trace,
and keeps the exact output when the check rejects the simplification. Returns
`none` when an elimination declines. An empty prefix returns `some []` without
validating the matrix. -/
def produce (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (maxRows : Nat := 100000) : Option (List Proposal) :=
  Id.run (produceM (pure ()) n qs φ budget maxRows)

end Hex.VirtualSubst
