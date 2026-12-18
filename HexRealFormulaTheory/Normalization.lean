/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.Semantics

@[expose] public section

/-! Scoped frontend syntax and prenex conversion with fresh appended binders. -/

namespace Hex.RealFormula

/-- The two connectives across which a fresh binder can be moved. -/
inductive Connective where
  | and | or
  deriving DecidableEq, BEq, Repr

def Connective.apply (c : Connective) (p q : QF n) : QF n :=
  match c with | .and => .and p q | .or => .or p q

def Connective.toProp (c : Connective) (p q : Prop) : Prop :=
  match c with | .and => p ∧ q | .or => p ∨ q

def Connective.dual : Connective → Connective
  | .and => .or | .or => .and

def Quantifier.dual : Quantifier → Quantifier
  | .existsReal => .forallReal | .forallReal => .existsReal

def Quantifier.toProp (q : Quantifier) (p : ℝ → Prop) : Prop :=
  match q with | .existsReal => ∃ x, p x | .forallReal => ∀ x, p x

/-- Include a matrix in a larger arity whose extra coordinates are appended binders.
Equal arities are returned unchanged, so no traversal is spent on them. -/
def QF.widen (h : m ≤ n) (p : QF m) : QF n :=
  if e : m = n then e ▸ p else p.rename (Fin.castLE h)

/-- Include a prefix formula in a larger free arity, fixing its own binders. -/
def Prenex.widen (h : m ≤ n) (p : Prenex m) : Prenex n :=
  if e : m = n then e ▸ p else p.rename (Fin.castLE h)

/-- Move the right prefix out. The left matrix is widened once, at the right
matrix, past every binder moved over it. -/
def Prenex.joinMatrix (c : Connective) (p : QF m) (h : m ≤ n) : Prenex n → Prenex n
  | .matrix q => .matrix (c.apply (p.widen h) q)
  | .quant q rest => .quant q (rest.joinMatrix c p (Nat.le_succ_of_le h))

/-- Move the left prefix first, preserving binder order inside each operand.
The right operand, of free arity `m`, is widened once, after the left prefix;
widening fixes every binder already belonging to it. -/
def Prenex.joinLE (c : Connective) (p : Prenex n) (q : Prenex m) (h : m ≤ n) : Prenex n :=
  match p with
  | .matrix p => (q.widen h).joinMatrix c p (Nat.le_refl _)
  | .quant k rest => .quant k (rest.joinLE c q (Nat.le_succ_of_le h))

/-- Combine two prefix formulas over the same free coordinates. Each matrix is
renamed at most once, at its final arity, and equal arities skip renaming. The
left prefix is walked once; a widened right prefix is walked twice, by
`Prenex.rename` and by `joinMatrix`. Renaming rebuilds exponent vectors at the
target arity and normalizes the renamed polynomials. -/
def Prenex.join (c : Connective) (p q : Prenex n) : Prenex n := p.joinLE c q (Nat.le_refl n)

/-- Frontend syntax with local binding before prenex conversion. -/
inductive Scoped : Nat → Type where
  | matrix (p : QF n) : Scoped n
  | not (p : Scoped n) : Scoped n
  | and (p q : Scoped n) : Scoped n
  | or (p q : Scoped n) : Scoped n
  | iff (p q : Scoped n) : Scoped n
  | quant (q : Quantifier) (p : Scoped (n + 1)) : Scoped n
  deriving DecidableEq

def Scoped.imp (p q : Scoped n) : Scoped n := .or (.not p) q

def Scoped.toProp (p : Scoped n) (ρ : Fin n → ℝ) : Prop :=
  match p with
  | .matrix p => p.toProp ρ
  | .not p => ¬p.toProp ρ
  | .and p q => p.toProp ρ ∧ q.toProp ρ
  | .or p q => p.toProp ρ ∨ q.toProp ρ
  | .iff p q => (p.toProp ρ ↔ q.toProp ρ)
  | .quant q p => q.toProp fun x => p.toProp (append ρ x)

/-- Normalize polarity on the scoped tree before moving any quantifier.
Negated quantifiers are dualized. Implication is already expanded. A
biconditional of two quantifier-free operands stays one matrix node, with
`¬(p ↔ q)` normalized to `p ↔ ¬q`; one with a quantified operand expands to
`(¬p ∨ q) ∧ (¬q ∨ p)`, since no quantifier moves across `↔`. -/
def Scoped.toPrenexWith (neg : Bool) (p : Scoped n) : Prenex n :=
  match p with
  | .matrix p => .matrix (p.nnfWith neg)
  | .not p => p.toPrenexWith (!neg)
  | .and p q => Prenex.join (if neg then .or else .and)
      (p.toPrenexWith neg) (q.toPrenexWith neg)
  | .or p q => Prenex.join (if neg then .and else .or)
      (p.toPrenexWith neg) (q.toPrenexWith neg)
  | .iff p q =>
    let pf := p.toPrenexWith false
    let q' := q.toPrenexWith neg
    match pf, q' with
    | .matrix a, .matrix b => .matrix (.iff a b)
    | _, _ =>
      let pt := p.toPrenexWith true
      let p' := if neg then pt else pf
      let np := if neg then pf else pt
      let nq := q.toPrenexWith (!neg)
      Prenex.join (if neg then .or else .and)
        (Prenex.join (if neg then .and else .or) np q')
        (Prenex.join (if neg then .and else .or) nq p')
  | .quant q p => .quant (if neg then q.dual else q) (p.toPrenexWith neg)

def Scoped.toPrenex (p : Scoped n) : Prenex n := p.toPrenexWith false

theorem Connective.apply_correct (c : Connective) (p q : QF n) (ρ : Fin n → ℝ) :
    (c.apply p q).toProp ρ ↔ c.toProp (p.toProp ρ) (q.toProp ρ) := by
  cases c <;> rfl

theorem Connective.congr (c : Connective) {p q r s : Prop}
    (hp : p ↔ r) (hq : q ↔ s) : c.toProp p q ↔ c.toProp r s := by
  cases c
  · exact and_congr hp hq
  · exact or_congr hp hq

theorem Quantifier.congr (q : Quantifier) {p r : ℝ → Prop}
    (h : ∀ x, p x ↔ r x) : q.toProp p ↔ q.toProp r := by
  cases q
  · exact exists_congr h
  · exact forall_congr' h

theorem Quantifier.move_left (q : Quantifier) (c : Connective) (p : ℝ → Prop) (r : Prop) :
    q.toProp (fun x => c.toProp (p x) r) ↔ c.toProp (q.toProp p) r := by
  by_cases hr : r <;> cases q <;> cases c <;>
    simp [Quantifier.toProp, Connective.toProp, hr]

theorem Quantifier.move_right (q : Quantifier) (c : Connective) (p : Prop) (r : ℝ → Prop) :
    q.toProp (fun x => c.toProp p (r x)) ↔ c.toProp p (q.toProp r) := by
  by_cases hp : p <;> cases q <;> cases c <;>
    simp [Quantifier.toProp, Connective.toProp, hp]

theorem Prenex.quant_correct (q : Quantifier) (p : Prenex (n + 1)) (ρ : Fin n → ℝ) :
    (quant q p).toProp ρ ↔ q.toProp (fun x => p.toProp (append ρ x)) := by
  cases q <;> rfl

theorem QF.widen_correct (h : m ≤ n) (p : QF m) (ρ : Fin n → ℝ) :
    (p.widen h).toProp ρ ↔ p.toProp (ρ ∘ Fin.castLE h) := by
  unfold widen
  split
  · rename_i e
    subst e
    rfl
  · exact rename_correct _ p ρ

theorem Prenex.widen_correct (h : m ≤ n) (p : Prenex m) (ρ : Fin n → ℝ) :
    (p.widen h).toProp ρ ↔ p.toProp (ρ ∘ Fin.castLE h) := by
  unfold widen
  split
  · rename_i e
    subst e
    rfl
  · exact rename_correct _ p ρ

theorem append_castLE (ρ : Fin n → ℝ) (x : ℝ) (h : m ≤ n) (h' : m ≤ n + 1) :
    append ρ x ∘ Fin.castLE h' = ρ ∘ Fin.castLE h := by
  funext i
  have hi : i.val < n := Nat.lt_of_lt_of_le i.isLt h
  simp [append, hi]
  rfl

theorem Prenex.joinMatrix_correct (c : Connective) (p : QF m) (h : m ≤ n) (q : Prenex n)
    (ρ : Fin n → ℝ) :
    (q.joinMatrix c p h).toProp ρ ↔ c.toProp (p.toProp (ρ ∘ Fin.castLE h)) (q.toProp ρ) := by
  induction q with
  | matrix q => exact (c.apply_correct _ q ρ).trans (c.congr (p.widen_correct h ρ) Iff.rfl)
  | quant q rest ih =>
    simp only [joinMatrix, quant_correct]
    rw [Quantifier.congr q (fun x => ih (Nat.le_succ_of_le h) (append ρ x))]
    simp_rw [append_castLE _ _ h]
    exact q.move_right c _ _

theorem Prenex.joinLE_correct (c : Connective) (p : Prenex n) (q : Prenex m) (h : m ≤ n)
    (ρ : Fin n → ℝ) :
    (p.joinLE c q h).toProp ρ ↔ c.toProp (p.toProp ρ) (q.toProp (ρ ∘ Fin.castLE h)) := by
  induction p with
  | matrix p =>
    simp only [joinLE]
    rw [joinMatrix_correct, widen_correct]
    have e : ρ ∘ Fin.castLE (Nat.le_refl _) = ρ := by funext i; rfl
    rw [e]
    rfl
  | quant k p ih =>
    simp only [joinLE, quant_correct]
    rw [Quantifier.congr k (fun x => ih (Nat.le_succ_of_le h) (append ρ x))]
    simp_rw [append_castLE _ _ h]
    exact k.move_left c _ _

theorem Prenex.join_correct (c : Connective) (p q : Prenex n) (ρ : Fin n → ℝ) :
    (p.join c q).toProp ρ ↔ c.toProp (p.toProp ρ) (q.toProp ρ) := by
  rw [join, joinLE_correct]
  have e : ρ ∘ Fin.castLE (Nat.le_refl n) = ρ := by funext i; rfl
  rw [e]

theorem Scoped.toPrenexWith_correct (p : Scoped n) (neg : Bool) (ρ : Fin n → ℝ) :
    (p.toPrenexWith neg).toProp ρ ↔ if neg then ¬p.toProp ρ else p.toProp ρ := by
  induction p generalizing neg with
  | matrix p => exact p.nnfWith_correct neg ρ
  | not p ih => cases neg <;> simp [toPrenexWith, toProp, ih]
  | and p q ihp ihq | or p q ihp ihq =>
    cases neg <;> simp [toPrenexWith, Prenex.join_correct, toProp,
      Connective.toProp, ihp, ihq, imp_iff_not_or]
  | iff p q ihp ihq =>
    simp only [toPrenexWith]
    split
    · rename_i a b ha hb
      have ha' := ihp false ρ
      have hb' := ihq neg ρ
      rw [ha] at ha'
      rw [hb] at hb'
      change (a.toProp ρ ↔ b.toProp ρ) ↔ _
      simp only [Prenex.toProp, Bool.false_eq_true, ↓reduceIte] at ha' hb'
      rw [ha', hb']
      cases neg
      · simp only [toProp, Bool.false_eq_true, ↓reduceIte]
      · simp only [toProp, ↓reduceIte]; tauto
    · have h1 := ihp true ρ
      have h2 := ihp false ρ
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      cases neg <;> simp only [Prenex.join_correct, toProp, Connective.toProp, ihq] <;>
        simp <;> tauto
  | quant q p ih =>
    cases neg <;> cases q <;>
      simp [toPrenexWith, toProp, Prenex.toProp, Quantifier.toProp, Quantifier.dual, ih]

/-- Prenex normalization preserves interpretation for every free valuation. -/
theorem Scoped.toPrenex_correct (p : Scoped n) (ρ : Fin n → ℝ) :
    p.toPrenex.toProp ρ ↔ p.toProp ρ := by
  simpa [toPrenex] using p.toPrenexWith_correct false ρ

end Hex.RealFormula
