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
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or

/-- The quantifier-free formula joining `p` and `q` by the connective `c`. -/
def Connective.apply (c : Connective) (p q : QF n) : QF n :=
  match c with | .and => .and p q | .or => .or p q

/-- The propositional connective `c` applied to `p` and `q`: `p ∧ q` or `p ∨ q`. -/
def Connective.toProp (c : Connective) (p q : Prop) : Prop :=
  match c with | .and => p ∧ q | .or => p ∨ q

/-- The quantifier dual, exchanging `∃` and `∀`, so that `¬∃ x, P x` is `∀ x, ¬P x` and
`¬∀ x, P x` is `∃ x, ¬P x`. -/
def Quantifier.dual : Quantifier → Quantifier
  | .existsReal => .forallReal | .forallReal => .existsReal

/-- The real quantifier `q` applied to a predicate: `∃ x : ℝ, p x` or `∀ x : ℝ, p x`. -/
def Quantifier.toProp (q : Quantifier) (p : ℝ → Prop) : Prop :=
  match q with | .existsReal => ∃ x, p x | .forallReal => ∀ x, p x

/-- Dualizing a quantifier twice gives it back. -/
@[simp] theorem Quantifier.dual_dual (q : Quantifier) : q.dual.dual = q := by
  cases q <;> rfl

/-- Quantifier duality: the dual quantifier over `¬p` is the negation of `q` over `p`, so
`∀ x, ¬p x ↔ ¬∃ x, p x` and `∃ x, ¬p x ↔ ¬∀ x, p x`. -/
theorem Quantifier.toProp_dual (q : Quantifier) (p : ℝ → Prop) :
    q.dual.toProp (fun x => ¬p x) ↔ ¬q.toProp p := by
  cases q <;> simp [dual, toProp]

/-- Frontend syntax with local binding before prenex conversion. -/
inductive Scoped : Nat → Type where
  /-- A quantifier-free subformula over the `n` current coordinates. -/
  | matrix (p : QF n) : Scoped n
  /-- Negation. -/
  | not (p : Scoped n) : Scoped n
  /-- Conjunction. -/
  | and (p q : Scoped n) : Scoped n
  /-- Disjunction. -/
  | or (p q : Scoped n) : Scoped n
  /-- Biconditional, kept as one node so that a consumer can eliminate each operand once. -/
  | iff (p q : Scoped n) : Scoped n
  /-- A real quantifier whose bound variable is the new last coordinate `n` of its body. -/
  | quant (q : Quantifier) (p : Scoped (n + 1)) : Scoped n
  deriving DecidableEq

/-- Implication `p → q`, expanded to `¬p ∨ q` so that the antecedent gets negative
polarity before prenex conversion. -/
def Scoped.imp (p q : Scoped n) : Scoped n := .or (.not p) q

/-- Real semantics of a scoped formula at a valuation of its `n` free coordinates. A
quantifier ranges over the value appended as the last coordinate, as in `Prenex.toProp`. -/
def Scoped.toProp (p : Scoped n) (ρ : Fin n → ℝ) : Prop :=
  match p with
  | .matrix p => p.toProp ρ
  | .not p => ¬p.toProp ρ
  | .and p q => p.toProp ρ ∧ q.toProp ρ
  | .or p q => p.toProp ρ ∨ q.toProp ρ
  | .iff p q => (p.toProp ρ ↔ q.toProp ρ)
  | .quant q p => q.toProp fun x => p.toProp (append ρ x)

/-- Whether a scoped formula has no binder. -/
def Scoped.isQF : Scoped n → Bool
  | .matrix _ => true
  | .not p => p.isQF
  | .and p q | .or p q | .iff p q => p.isQF && q.isQF
  | .quant .. => false

/-- The shape of a scoped formula, recording at each node whether its subtree has
no binder, so that a biconditional reads `Scoped.isQF` of its operands without
walking them. A unary node has a `leaf` on the right. -/
inductive Scoped.Shape where
  /-- The shape of a matrix leaf, which has no binder. -/
  | leaf
  /-- An inner node: whether its subtree has no binder, and the shapes of its children. -/
  | node (qf : Bool) (l r : Shape)

/-- Read the root flag. For `p.shape`, it is `p.isQF`. -/
def Scoped.Shape.qf : Shape → Bool
  | .leaf => true
  | .node b _ _ => b

/-- The shape of the left (or only) child; `leaf` for a leaf. -/
def Scoped.Shape.left : Shape → Shape
  | .leaf => .leaf
  | .node _ l _ => l

/-- The shape of the right child; `leaf` for a leaf or a unary node. -/
def Scoped.Shape.right : Shape → Shape
  | .leaf => .leaf
  | .node _ _ r => r

/-- The shape of `p`, in one walk. -/
def Scoped.shape : Scoped n → Shape
  | .matrix _ => .leaf
  | .not p => let t := p.shape; .node t.qf t .leaf
  | .and p q | .or p q | .iff p q => let s := p.shape; let t := q.shape; .node (s.qf && t.qf) s t
  | .quant _ p => .node false p.shape .leaf

/-- The prefix of the prenex form of `p` under polarity `neg`, followed by `acc`,
where `t` is `p.shape`. Binders appear in order of occurrence, outermost first,
and negated quantifiers are dualized. A biconditional with a quantified operand
contributes the prefixes of its four expanded operands (see `Scoped.matrixWith`). -/
def Scoped.prefixWith (neg : Bool) (p : Scoped n) (t : Shape) (acc : List Quantifier) :
    List Quantifier :=
  match p with
  | .matrix _ => acc
  | .not p => p.prefixWith (!neg) t.left acc
  | .and p q | .or p q => p.prefixWith neg t.left (q.prefixWith neg t.right acc)
  | .iff p q =>
    if t.left.qf && t.right.qf then acc
    else p.prefixWith (!neg) t.left (q.prefixWith neg t.right
      (q.prefixWith (!neg) t.right (p.prefixWith neg t.left acc)))
  | .quant q p => (if neg then q.dual else q) :: p.prefixWith neg t.left acc

/-- The amount by which local coordinate `i` moves up, read from pairs `(lo, d)`
listed deepest first: the first pair with `lo ≤ i` gives `d`. Free coordinates,
below every `lo`, do not move. -/
def Scoped.offset : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (lo, d) :: rs, i => if lo ≤ i then d else offset rs i

/-- Send the new local coordinate `a` to final coordinate `c`. When it moves by the
offset of the coordinate below it, the pairs are unchanged, so a run of binders
with consecutive final coordinates shares one pair. -/
def Scoped.place (rs : List (Nat × Nat)) (a c : Nat) : List (Nat × Nat) :=
  if offset rs a = c - a then rs else (a, c - a) :: rs

/-- The final coordinate of a local coordinate: add the recorded offset to the local
coordinate and take the result modulo `N`. Under the prenex invariant the sum is already below
`N`. -/
def Scoped.coord (rs : List (Nat × Nat)) (h : a ≤ N) (i : Fin a) : Fin N :=
  ⟨(i.val + offset rs i.val) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le i.isLt h))⟩

/-- A matrix leaf renamed into the final arity `N` along `coord rs`. When `a = N` and
`rs = []` the leaf is returned without renaming, and when `a > N` the result is `.ff`. -/
def Scoped.renameLeaf (N : Nat) (rs : List (Nat × Nat)) (p : QF a) : QF N :=
  if h : a = N ∧ rs = [] then h.1 ▸ p
  else if h : a ≤ N then p.rename (coord rs h) else .ff

/-- The prenex matrix of `p` under polarity `neg`, in the final arity `N`, with
the final coordinate of the next binder after it, where `t` is `p.shape`. The
local coordinates of `p`
go to final coordinates through `rs`, and its binders take the final
coordinates `c, c + 1, …` in the order of `Scoped.prefixWith`. Each visited matrix
leaf is put in negation normal form and passed to `renameLeaf`.

A binder-free biconditional stays a biconditional, with a negation pushed into its right
operand. A biconditional with a quantified operand uses `(¬p ∨ q) ∧ (¬q ∨ p)` at positive
polarity and `(p ∧ ¬q) ∨ (q ∧ ¬p)` at negative polarity. -/
def Scoped.matrixWith (N : Nat) (neg : Bool) (p : Scoped n) (t : Shape)
    (rs : List (Nat × Nat)) (c : Nat) : Nat × QF N :=
  match p with
  | .matrix p => (c, renameLeaf N rs (p.nnfWith neg))
  | .not p => p.matrixWith N (!neg) t.left rs c
  | .and p q =>
    let l := p.matrixWith N neg t.left rs c
    let r := q.matrixWith N neg t.right rs l.1
    (r.1, (if neg then Connective.or else .and).apply l.2 r.2)
  | .or p q =>
    let l := p.matrixWith N neg t.left rs c
    let r := q.matrixWith N neg t.right rs l.1
    (r.1, (if neg then Connective.and else .or).apply l.2 r.2)
  | .iff p q =>
    if t.left.qf && t.right.qf then
      let l := p.matrixWith N false t.left rs c
      let r := q.matrixWith N neg t.right rs l.1
      (r.1, .iff l.2 r.2)
    else
      let inner : Connective := if neg then .and else .or
      let a := p.matrixWith N (!neg) t.left rs c
      let b := q.matrixWith N neg t.right rs a.1
      let d := q.matrixWith N (!neg) t.right rs b.1
      let e := p.matrixWith N neg t.left rs d.1
      (e.1, (if neg then Connective.or else .and).apply (inner.apply a.2 b.2) (inner.apply d.2 e.2))
  | .quant _ p => p.matrixWith N neg t.left (place rs n c) (c + 1)

/-- The arity below a prefix. -/
def Prenex.arity : Nat → List Quantifier → Nat
  | n, [] => n
  | n, _ :: qs => arity (n + 1) qs

/-- The prenex formula with prefix `qs`, outermost first, and matrix `p`. -/
def Prenex.quantify : (qs : List Quantifier) → QF (arity n qs) → Prenex n
  | [], p => .matrix p
  | q :: qs, p => .quant q (quantify qs p)

/-- Prenex normal form under polarity `neg`, with binders in order of occurrence,
outermost first. Polarity is pushed to the leaves, and negated quantifiers are dualized;
implication is already expanded.

One walk records which subtrees have no binder (`Scoped.shape`), a second computes
the prefix, hence the final arity `N`, and a third assigns each binder its final
coordinate. Each visited matrix leaf is mapped directly into the final arity, with the
unchanged-arity fast path in `renameLeaf`. A biconditional with a quantified operand visits
each operand twice.

For a renamed leaf with `T` terms at local arity `a` and final arity `N`, compiled renaming
makes a constant number of Boolean walks and does `O(T·(1 + N))` vector work. The coordinate
map takes `O(a·(1 + r))` work when read, where `r` is the number of consecutive-coordinate runs
in the enclosing binders. The compiled path tabulates it on demand when `T ≥ 2`, and the
one-term path reads it during its scatter. Kernel reduction compares each of `a` source
coordinates against each of `N` targets for each term, evaluating the map at each comparison,
and rebuilds each polynomial by insertion with up to quadratically many monomial comparisons
per polynomial. -/
def Scoped.prenexWith (neg : Bool) (p : Scoped n) : Prenex n :=
  let t := p.shape
  let qs := p.prefixWith neg t []
  .quantify qs (p.matrixWith (Prenex.arity n qs) neg t [] n).2

/-- Prenex normal form, under polarity `neg`. Negations and the leading quantifiers
are taken off structurally, and a subtree with no binder becomes one matrix at its
own arity. Repeated weak-head reduction exposes the leading quantifiers one at a time, then a
`.matrix` at arity `n + k` when the body below `k` binders is quantifier-free.
The real-coefficient frontends read that matrix syntactically. Any other subtree is
converted by `Scoped.prenexWith`; the result is the same in every case. -/
def Scoped.toPrenexWith (neg : Bool) : Scoped n → Prenex n
  | .matrix p => .matrix (p.nnfWith neg)
  | .not p => p.toPrenexWith (!neg)
  | .quant q p => .quant (if neg then q.dual else q) (p.toPrenexWith neg)
  | p => if p.isQF then .matrix (p.matrixWith n neg p.shape [] n).2 else p.prenexWith neg

/-- Prenex normal form, with binders in order of occurrence, outermost first
(`Scoped.toPrenexWith`, `Scoped.prenexWith`). -/
def Scoped.toPrenex (p : Scoped n) : Prenex n := p.toPrenexWith false

/-- `Connective.apply` is interpreted by `Connective.toProp` of the operands'
interpretations. -/
theorem Connective.apply_correct (c : Connective) (p q : QF n) (ρ : Fin n → ℝ) :
    (c.apply p q).toProp ρ ↔ c.toProp (p.toProp ρ) (q.toProp ρ) := by
  cases c <;> rfl

/-- A connective respects equivalence of its operands. -/
theorem Connective.congr (c : Connective) {p q r s : Prop}
    (hp : p ↔ r) (hq : q ↔ s) : c.toProp p q ↔ c.toProp r s := by
  cases c
  · exact and_congr hp hq
  · exact or_congr hp hq

/-- A quantifier respects pointwise equivalence of its body. -/
theorem Quantifier.congr (q : Quantifier) {p r : ℝ → Prop}
    (h : ∀ x, p x ↔ r x) : q.toProp p ↔ q.toProp r := by
  cases q
  · exact exists_congr h
  · exact forall_congr' h

/-- Prenex rule for a left operand: when `r` does not depend on the bound variable,
`Q x, (p x ∘ r) ↔ (Q x, p x) ∘ r` for either quantifier `Q` and connective `∘`.
The `∀`/`∧` and `∃`/`∨` cases use that `ℝ` is nonempty. -/
theorem Quantifier.move_left (q : Quantifier) (c : Connective) (p : ℝ → Prop) (r : Prop) :
    q.toProp (fun x => c.toProp (p x) r) ↔ c.toProp (q.toProp p) r := by
  by_cases hr : r <;> cases q <;> cases c <;>
    simp [Quantifier.toProp, Connective.toProp, hr]

/-- Prenex rule for a right operand: when `p` does not depend on the bound variable,
`Q x, (p ∘ r x) ↔ p ∘ (Q x, r x)` for either quantifier `Q` and connective `∘`.
The `∀`/`∧` and `∃`/`∨` cases use that `ℝ` is nonempty. -/
theorem Quantifier.move_right (q : Quantifier) (c : Connective) (p : Prop) (r : ℝ → Prop) :
    q.toProp (fun x => c.toProp p (r x)) ↔ c.toProp p (q.toProp r) := by
  by_cases hp : p <;> cases q <;> cases c <;>
    simp [Quantifier.toProp, Connective.toProp, hp]

/-- `Prenex.quant q p` is `q` applied to `p` at the valuation extended by the bound value. -/
theorem Prenex.quant_correct (q : Quantifier) (p : Prenex (n + 1)) (ρ : Fin n → ℝ) :
    (quant q p).toProp ρ ↔ q.toProp (fun x => p.toProp (append ρ x)) := by
  cases q <;> rfl

/-! Correctness. A binder at final coordinate `c` is read through `setAt`, and
a predicate over final valuations depends only on the coordinates its `Frame`
names. -/

/-- A final valuation read at a natural coordinate, `0` past the final arity. -/
private def Scoped.valAt (v : Fin N → ℝ) (k : Nat) : ℝ := if h : k < N then v ⟨k, h⟩ else 0

/-- A final valuation with coordinate `c` set to `x`. -/
private def Scoped.setAt (v : Fin N → ℝ) (c : Nat) (x : ℝ) : Fin N → ℝ :=
  fun j => if j.val = c then x else v j

/-- Setting coordinate `c` does not change the value read at any other coordinate `k`. -/
private theorem Scoped.valAt_setAt_ne {v : Fin N → ℝ} {c k : Nat} (h : k ≠ c) (x : ℝ) :
    valAt (setAt v c x) k = valAt v k := by
  simp [valAt, setAt, h]

/-- Setting an in-range coordinate `c` to `x` and reading it back gives `x`. -/
private theorem Scoped.valAt_setAt_self {v : Fin N → ℝ} {c : Nat} (h : c < N) (x : ℝ) :
    valAt (setAt v c x) c = x := by
  simp [valAt, setAt, h]

/-- The prefix `qs` over final coordinates `c, c + 1, …`, outermost first. -/
private def Scoped.holds : List Quantifier → Nat → ((Fin N → ℝ) → Prop) → (Fin N → ℝ) → Prop
  | [], _, φ, v => φ v
  | q :: qs, c, φ, v => q.toProp fun x => holds qs (c + 1) φ (setAt v c x)

/-- `φ` depends only on the coordinates satisfying `S`. -/
private def Scoped.Frame (φ : (Fin N → ℝ) → Prop) (S : Nat → Prop) : Prop :=
  ∀ v w, (∀ j : Fin N, S j.val → v j = w j) → (φ v ↔ φ w)

/-- A frame can be enlarged: if `φ` depends only on `S`, it depends only on any `T ⊇ S`. -/
private theorem Scoped.Frame.mono {φ : (Fin N → ℝ) → Prop} {S T : Nat → Prop} (h : Frame φ S)
    (hST : ∀ j, S j → T j) : Frame φ T :=
  fun v w hvw => h v w fun j hj => hvw j (hST _ hj)

/-- Setting a coordinate outside the frame of `φ` does not change `φ`. -/
private theorem Scoped.Frame.setAt {φ : (Fin N → ℝ) → Prop} {S : Nat → Prop} (h : Frame φ S)
    {j : Nat} (hj : ¬S j) (v : Fin N → ℝ) (x : ℝ) : φ (setAt v j x) ↔ φ v :=
  h _ _ fun k hk => by
    have : k.val ≠ j := fun e => hj (e ▸ hk)
    simp [Scoped.setAt, this]

/-- `Scoped.holds qs c` respects pointwise equivalence of the matrix predicate. -/
private theorem Scoped.holds_congr (qs : List Quantifier) (c : Nat) {φ ψ : (Fin N → ℝ) → Prop}
    (h : ∀ v, φ v ↔ ψ v) (v : Fin N → ℝ) : holds qs c φ v ↔ holds qs c ψ v := by
  rw [show φ = ψ from funext fun v => propext (h v)]

/-- A prefix `l ++ r` from coordinate `c` is `l` from `c` over `r` from `c + l.length`. -/
private theorem Scoped.holds_append (l r : List Quantifier) (c : Nat) (φ : (Fin N → ℝ) → Prop)
    (v : Fin N → ℝ) : holds (l ++ r) c φ v ↔ holds l c (holds r (c + l.length) φ) v := by
  induction l generalizing c v with
  | nil => rfl
  | cons q l ih =>
    rw [List.cons_append]
    refine q.congr fun x => ?_
    rw [ih, List.length_cons, show c + 1 + l.length = c + (l.length + 1) by omega]

/-- Quantifying coordinates `c, …, c + qs.length - 1` removes them from the frame: the
prefix over `φ` depends only on the coordinates of the frame of `φ` outside that range. -/
private theorem Scoped.holds_frame (qs : List Quantifier) (c : Nat) {φ : (Fin N → ℝ) → Prop}
    {S : Nat → Prop} (h : Frame φ S) :
    Frame (holds qs c φ) fun j => S j ∧ ¬(c ≤ j ∧ j < c + qs.length) := by
  induction qs generalizing c with
  | nil => exact h.mono fun j hj => ⟨hj, by simp⟩
  | cons q qs ih =>
    intro v w hvw
    refine q.congr fun x => ih (c + 1) _ _ fun j hj => ?_
    simp only [Scoped.setAt]
    split
    · rfl
    · exact hvw j ⟨hj.1, by simp only [List.length_cons] at hj ⊢; omega⟩

/-- A factor independent of the prefix coordinates moves out on the left. -/
private theorem Scoped.holds_left (k : Connective) (qs : List Quantifier) (c : Nat)
    {X : (Fin N → ℝ) → Prop} (Y : (Fin N → ℝ) → Prop)
    (hX : ∀ v j x, c ≤ j → j < c + qs.length → (X (setAt v j x) ↔ X v)) (v : Fin N → ℝ) :
    holds qs c (fun v => k.toProp (X v) (Y v)) v ↔ k.toProp (X v) (holds qs c Y v) := by
  induction qs generalizing c v with
  | nil => rfl
  | cons q qs ih =>
    change q.toProp (fun x => _) ↔ _
    rw [q.congr fun x => ih (c + 1) (fun v j x hj hj' => hX v j x (by omega)
      (by simp only [List.length_cons]; omega)) (setAt v c x)]
    rw [q.congr fun x => k.congr (hX v c x (Nat.le_refl c) (by simp)) Iff.rfl]
    exact q.move_right k _ _

/-- A factor independent of the prefix coordinates moves out on the right. -/
private theorem Scoped.holds_right (k : Connective) (qs : List Quantifier) (c : Nat)
    (X : (Fin N → ℝ) → Prop) {Y : (Fin N → ℝ) → Prop}
    (hY : ∀ v j x, c ≤ j → j < c + qs.length → (Y (setAt v j x) ↔ Y v)) (v : Fin N → ℝ) :
    holds qs c (fun v => k.toProp (X v) (Y v)) v ↔ k.toProp (holds qs c X v) (Y v) := by
  induction qs generalizing c v with
  | nil => rfl
  | cons q qs ih =>
    change q.toProp (fun x => _) ↔ _
    rw [q.congr fun x => ih (c + 1) (fun v j x hj hj' => hY v j x (by omega)
      (by simp only [List.length_cons]; omega)) (setAt v c x)]
    rw [q.congr fun x => k.congr Iff.rfl (hY v c x (Nat.le_refl c) (by simp))]
    exact q.move_left k _ _

/-- The final coordinate of local coordinate `i`. -/
private def Scoped.pos (rs : List (Nat × Nat)) (i : Nat) : Nat := i + offset rs i

/-- The local valuation that reads final coordinates through `rs`. -/
private def Scoped.pull (rs : List (Nat × Nat)) (v : Fin N → ℝ) (i : Fin a) : ℝ := valAt v (pos rs i)

/-- `φ` places the scoped meaning `P` with prefix `qs` at final coordinates from
`c`: it reads only the local coordinates and its binders, and the prefix over it
means `P` of the local valuation. -/
private def Scoped.Placed (rs : List (Nat × Nat)) (c : Nat) (qs : List Quantifier) (φ : (Fin N → ℝ) → Prop)
    (P : (Fin a → ℝ) → Prop) : Prop :=
  Frame φ (fun j => (∃ i : Fin a, pos rs i = j) ∨ (c ≤ j ∧ j < c + qs.length)) ∧
    ∀ v, holds qs c φ v ↔ P (pull rs v)

/-- `Placed` respects pointwise equivalence of the final predicate and of the scoped
meaning. -/
private theorem Scoped.Placed.congr {rs : List (Nat × Nat)} {c : Nat} {qs : List Quantifier}
    {φ ψ : (Fin N → ℝ) → Prop} {P Q : (Fin a → ℝ) → Prop} (h : Placed rs c qs φ P)
    (hφ : ∀ v, ψ v ↔ φ v) (hP : ∀ ρ, P ρ ↔ Q ρ) : Placed rs c qs ψ Q := by
  obtain rfl : ψ = φ := funext fun v => propext (hφ v)
  obtain rfl : P = Q := funext fun ρ => propext (hP ρ)
  exact h

/-- Moving the binders of both operands across a connective: if every local coordinate is
below `c`, `φ` places `P` with prefix `l` from `c`, and `ψ` places `Q` with prefix `r` from
`c + l.length`, then `k φ ψ` places `k P Q` with prefix `l ++ r`. -/
private theorem Scoped.Placed.join (k : Connective) {rs : List (Nat × Nat)} {c c' : Nat}
    {l r : List Quantifier} {φ ψ : (Fin N → ℝ) → Prop} {P Q : (Fin a → ℝ) → Prop}
    (hrs : ∀ i : Fin a, pos rs i < c) (hc : c' = c + l.length) (hl : Placed rs c l φ P)
    (hr : Placed rs c' r ψ Q) :
    Placed rs c (l ++ r) (fun v => k.toProp (φ v) (ψ v)) fun ρ => k.toProp (P ρ) (Q ρ) := by
  subst hc
  have hpos : ∀ j : Nat, (∃ i : Fin a, pos rs i = j) → j < c := by
    rintro j ⟨i, rfl⟩; exact hrs i
  refine ⟨fun v w hvw => k.congr (hl.1 v w fun j hj => hvw j ?_)
    (hr.1 v w fun j hj => hvw j ?_), fun v => ?_⟩
  · simp only [List.length_append]
    rcases hj with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by omega)
  · simp only [List.length_append]
    rcases hj with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by omega)
  rw [holds_append, holds_congr l c (fun v => holds_left k r (c + l.length) ψ
    (fun v j x hj _ => hl.1.setAt (fun h => by
      rcases h with h | h
      · have := hpos j h; omega
      · omega) v x) v)]
  rw [holds_right k l c φ (fun v j x hj hj' => (holds_frame r (c + l.length) hr.1).setAt
    (fun h => by
      rcases h with ⟨h | h, h'⟩
      · have := hpos j h; omega
      · exact h' ⟨by omega, by omega⟩) v x) v]
  exact k.congr (hl.2 v) (hr.2 v)

/-- The arity below a prefix is the free arity plus the prefix length. -/
theorem Prenex.arity_eq (n : Nat) (qs : List Quantifier) : arity n qs = n + qs.length := by
  induction qs generalizing n with
  | nil => rfl
  | cons q qs ih => simp only [arity, ih, List.length_cons]; omega

/-- `quantify qs p` at `ρ` is the prefix `qs`, binding final coordinates from `n`, over the
matrix `p`, read at any final valuation `v` that agrees with `ρ` on the free coordinates. -/
private theorem Prenex.quantify_correct (qs : List Quantifier) (p : QF (arity n qs)) (ρ : Fin n → ℝ)
    (v : Fin (arity n qs) → ℝ) (hv : ∀ i : Fin n, Scoped.valAt v i = ρ i) :
    (quantify qs p).toProp ρ ↔ Scoped.holds qs n p.toProp v := by
  induction qs generalizing n with
  | nil =>
    have e : v = ρ := funext fun i => by
      have h := hv i
      rw [Scoped.valAt, dite_eq_left (show (i : Nat) < arity n [] from i.isLt)] at h
      exact h
    subst e; rfl
  | cons q qs ih =>
    rw [quantify, quant_correct]
    refine q.congr fun x => ih p (append ρ x) (Scoped.setAt v n x) fun i => ?_
    have hn : n < arity (n + 1) qs := by rw [arity_eq]; omega
    rcases Nat.lt_or_ge i.val n with hi | hi
    · have h1 := hv ⟨i, hi⟩
      have hi' : i.val < arity (n + 1) qs := by omega
      rw [Scoped.valAt, dite_eq_left (show i.val < arity n (q :: qs) from hi')] at h1
      rw [Scoped.valAt, dite_eq_left hi']
      simp only [Scoped.setAt, Nat.ne_of_lt hi, ite_false, append, hi, dite_eq_left]
      exact h1
    · have e : i.val = n := by omega
      simp [Scoped.valAt, Scoped.setAt, append, e, hn]

/-- The root flag of `p.shape` is `p.isQF`, so `Shape.qf` answers `isQF` without a walk. -/
theorem Scoped.shape_qf (p : Scoped n) : p.shape.qf = p.isQF := by
  induction p <;> simp_all [shape, Shape.qf, isQF]

/-- `prefixWith` with accumulator `acc` is the prefix computed from `[]` followed by `acc`. -/
theorem Scoped.prefixWith_append (p : Scoped n) (neg : Bool) (acc : List Quantifier) :
    p.prefixWith neg p.shape acc = p.prefixWith neg p.shape [] ++ acc := by
  induction p generalizing neg acc with
  | matrix => rfl
  | not p ih => exact ih _ _
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf]; rw [ihp, ihp _ (q.prefixWith neg q.shape []), ihq]; simp
  | iff p q ihp ihq =>
    simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf]
    split
    · rfl
    · rw [ihp neg acc, ihq (!neg) (p.prefixWith neg p.shape [] ++ acc),
        ihq (!neg) (p.prefixWith neg p.shape []),
        ihq neg (q.prefixWith (!neg) q.shape [] ++ (p.prefixWith neg p.shape [] ++ acc)),
        ihq neg (q.prefixWith (!neg) q.shape [] ++ p.prefixWith neg p.shape []),
        ihp (!neg) (q.prefixWith neg q.shape [] ++ (q.prefixWith (!neg) q.shape [] ++ (p.prefixWith neg p.shape [] ++ acc))),
        ihp (!neg) (q.prefixWith neg q.shape [] ++ (q.prefixWith (!neg) q.shape [] ++ p.prefixWith neg p.shape []))]
      simp
  | quant q p ih => simp only [prefixWith, shape, Shape.left]; rw [ih]; rfl

/-- A formula with no binder contributes no quantifier to the prefix. -/
theorem Scoped.prefixWith_isQF {p : Scoped n} (h : p.isQF) (neg : Bool) (acc : List Quantifier) :
    p.prefixWith neg p.shape acc = acc := by
  induction p generalizing neg acc with
  | matrix => rfl
  | not p ih => exact ih h _ _
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [isQF, Bool.and_eq_true] at h
    simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf]; rw [ihq h.2, ihp h.1]
  | iff p q ihp ihq =>
    have h' : (p.isQF && q.isQF) = true := h
    simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf, h', ↓reduceIte]
  | quant q p ih => simp [isQF] at h

/-- The prefix of a biconditional with a quantified operand is the concatenation of the
prefixes of its four expanded operands, in the order of `(¬p ∨ q) ∧ (¬q ∨ p)`: `p` under
`!neg`, `q` under `neg`, `q` under `!neg`, then `p` under `neg`. -/
theorem Scoped.prefixWith_iff (p q : Scoped n) (neg : Bool) (h : (p.isQF && q.isQF) = false) :
    (p.iff q).prefixWith neg (p.iff q).shape [] = p.prefixWith (!neg) p.shape [] ++
      (q.prefixWith neg q.shape [] ++ (q.prefixWith (!neg) q.shape [] ++ p.prefixWith neg p.shape [])) := by
  simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf, h, Bool.false_eq_true, ↓reduceIte]
  rw [prefixWith_append p (!neg) (q.prefixWith neg q.shape (q.prefixWith (!neg) q.shape (p.prefixWith neg p.shape []))),
    prefixWith_append q neg (q.prefixWith (!neg) q.shape (p.prefixWith neg p.shape [])),
    prefixWith_append q (!neg) (p.prefixWith neg p.shape [])]

/-- The next final coordinate returned by `matrixWith` from `c` is `c` plus the prefix
length, so the binders of `p` take the final coordinates `c, …, c + length - 1`. -/
theorem Scoped.matrixWith_fst (p : Scoped n) (N : Nat) (neg : Bool) (rs : List (Nat × Nat))
    (c : Nat) : (p.matrixWith N neg p.shape rs c).1 = c + (p.prefixWith neg p.shape []).length := by
  induction p generalizing neg rs c with
  | matrix => rfl
  | not p ih => exact ih _ _ _
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [matrixWith, shape, Shape.left, Shape.right, shape_qf, prefixWith]
    rw [ihq, ihp, prefixWith_append p neg (q.prefixWith neg q.shape [])]; simp; omega
  | iff p q ihp ihq =>
    by_cases h : (p.isQF && q.isQF) = true
    · simp only [matrixWith, shape, Shape.left, Shape.right, shape_qf, h, ↓reduceIte, prefixWith]
      have h' := (Bool.and_eq_true ..).mp h
      rw [ihq, ihp, prefixWith_isQF h'.1, prefixWith_isQF h'.2]; rfl
    · simp only [Bool.not_eq_true] at h
      rw [prefixWith_iff p q neg h]
      simp only [matrixWith, shape, Shape.left, Shape.right, shape_qf, h, Bool.false_eq_true, ↓reduceIte]
      rw [ihp, ihq, ihq, ihp]; simp; omega
  | quant q p ih => simp only [matrixWith, shape, Shape.left, prefixWith]; rw [ih]; simp; omega

/-- `place rs a c` does not change the offset of any local coordinate below `a`. -/
private theorem Scoped.offset_place {rs : List (Nat × Nat)} {a c i : Nat} (h : i < a) :
    offset (place rs a c) i = offset rs i := by
  unfold place
  split
  · rfl
  · simp [offset, Nat.not_le.mpr h]

/-- After `place rs a c` with `a ≤ c`, local coordinate `a` has final coordinate `c`. -/
private theorem Scoped.pos_place (rs : List (Nat × Nat)) {a c : Nat} (h : a ≤ c) : pos (place rs a c) a = c := by
  unfold pos place
  split
  · omega
  · simp [offset]; omega

/-- If every local coordinate of `p` has final coordinate below `c ≤ N`, the leaf in arity
`N` holds at the final valuation `v` exactly when `p` holds at the local valuation
`pull rs v`. -/
private theorem Scoped.renameLeaf_correct (N : Nat) (rs : List (Nat × Nat)) (p : QF a) {c : Nat}
    (hrs : ∀ i : Fin a, pos rs i < c) (hc : c ≤ N) (v : Fin N → ℝ) :
    (renameLeaf N rs p).toProp v ↔ p.toProp (pull rs v) := by
  have ha : a ≤ N := by
    rcases Nat.eq_zero_or_pos a with h | h
    · omega
    · have := hrs ⟨a - 1, by omega⟩; simp only [pos] at this; omega
  unfold renameLeaf
  by_cases h : a = N ∧ rs = []
  · rw [dite_eq_left h]
    obtain ⟨rfl, rfl⟩ := h
    have e : pull [] v = v := funext fun i => by simp [pull, pos, offset, valAt]
    rw [e]
  · rw [dite_eq_right h, dite_eq_left ha, QF.rename_correct]
    have e : v ∘ coord rs ha = pull rs v := funext fun i => by
      have hi := hrs i
      have hlt : pos rs i < N := by omega
      simp only [Function.comp, coord, pull, valAt]
      rw [dite_eq_left hlt]
      exact congrArg v (Fin.ext (Nat.mod_eq_of_lt hlt))
    rw [e]

/-- The invariant of prenex conversion. If every local coordinate of `p` has final
coordinate below `c`, and its binders fit below `N`, then the matrix computed by
`matrixWith` places the meaning of `p`, negated when `neg`, with prefix
`p.prefixWith neg p.shape []` from final coordinate `c`. -/
private theorem Scoped.matrixWith_correct (p : Scoped a) (N : Nat) (neg : Bool)
    (rs : List (Nat × Nat)) (c : Nat) (hrs : ∀ i : Fin a, pos rs i < c)
    (hN : c + (p.prefixWith neg p.shape []).length ≤ N) :
    Placed rs c (p.prefixWith neg p.shape []) (p.matrixWith N neg p.shape rs c).2.toProp
      fun ρ => if neg then ¬p.toProp ρ else p.toProp ρ := by
  induction p generalizing neg rs c with
  | matrix p =>
    have h := fun v => renameLeaf_correct N rs (p.nnfWith neg) hrs (by simpa [prefixWith] using hN) v
    refine ⟨fun v w hvw => ?_, fun v => (h v).trans (p.nnfWith_correct neg _)⟩
    change (renameLeaf N rs (p.nnfWith neg)).toProp v ↔ (renameLeaf N rs (p.nnfWith neg)).toProp w
    rw [h, h]
    have e : pull rs v = (pull rs w : Fin _ → ℝ) := funext fun i => by
      simp only [pull, valAt]
      split
      · rename_i hi; exact hvw ⟨_, hi⟩ (Or.inl ⟨i, rfl⟩)
      · rfl
    rw [e]
  | not p ih =>
    have := ih (!neg) rs c hrs hN
    refine ⟨this.1, fun v => (this.2 v).trans ?_⟩
    cases neg <;> simp [toProp]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf, matrixWith] at hN ⊢
    rw [prefixWith_append p neg (q.prefixWith neg q.shape [])] at hN ⊢
    simp only [List.length_append] at hN
    have hl := ihp neg rs c hrs (by omega)
    have hr := ihq neg rs (p.matrixWith N neg p.shape rs c).1
      (fun i => by have := hrs i; rw [matrixWith_fst]; omega) (by rw [matrixWith_fst]; omega)
    refine (Placed.join _ hrs (matrixWith_fst p N neg rs c) hl hr).congr
      (fun v => Connective.apply_correct ..) (fun ρ => ?_)
    cases neg
    · simp only [toProp, Connective.toProp, Bool.false_eq_true, ↓reduceIte]
    · simp only [toProp, Connective.toProp, ↓reduceIte]; tauto
  | iff p q ihp ihq =>
    by_cases hqf : (p.isQF && q.isQF) = true
    · have hp := prefixWith_isQF (Bool.and_eq_true .. |>.mp hqf).1
      have hq := prefixWith_isQF (Bool.and_eq_true .. |>.mp hqf).2
      simp only [prefixWith, shape, Shape.left, Shape.right, shape_qf, matrixWith, hqf, ↓reduceIte] at hN ⊢
      have hl := ihp false rs c hrs (by rw [hp]; simpa using hN)
      have hr := ihq neg rs (p.matrixWith N false p.shape rs c).1
        (fun i => by have := hrs i; rw [matrixWith_fst]; omega)
        (by rw [matrixWith_fst, hp, hq]; simpa using hN)
      have hc1 : (p.matrixWith N false p.shape rs c).1 = c := by rw [matrixWith_fst, hp]; rfl
      rw [hp] at hl
      rw [hc1, hq] at hr
      rw [hc1]
      refine ⟨fun v w hvw => iff_congr (hl.1 v w hvw) (hr.1 v w hvw),
        fun v => (iff_congr (hl.2 v) (hr.2 v)).trans ?_⟩
      cases neg
      · simp only [toProp, Bool.false_eq_true, ↓reduceIte]
      · simp only [toProp, ↓reduceIte]; tauto
    · simp only [Bool.not_eq_true] at hqf
      rw [prefixWith_iff p q neg hqf] at hN ⊢
      simp only [matrixWith, shape, Shape.left, Shape.right, shape_qf, hqf, Bool.false_eq_true, ↓reduceIte]
      simp only [List.length_append] at hN
      have hA := ihp (!neg) rs c hrs (by omega)
      have hcA := matrixWith_fst p N (!neg) rs c
      have hB := ihq neg rs (p.matrixWith N (!neg) p.shape rs c).1
        (fun i => by have := hrs i; omega) (by omega)
      have hcB := matrixWith_fst q N neg rs (p.matrixWith N (!neg) p.shape rs c).1
      have hD := ihq (!neg) rs (q.matrixWith N neg q.shape rs (p.matrixWith N (!neg) p.shape rs c).1).1
        (fun i => by have := hrs i; omega) (by omega)
      have hcD := matrixWith_fst q N (!neg) rs
        (q.matrixWith N neg q.shape rs (p.matrixWith N (!neg) p.shape rs c).1).1
      have hE := ihp neg rs (q.matrixWith N (!neg) q.shape rs
        (q.matrixWith N neg q.shape rs (p.matrixWith N (!neg) p.shape rs c).1).1).1
        (fun i => by have := hrs i; omega) (by omega)
      have h1 := Placed.join (if neg then .and else .or) hrs hcA hA hB
      have h2 := Placed.join (if neg then .and else .or)
        (fun i => by have := hrs i; omega) hcD hD hE
      have h := Placed.join (if neg then .or else .and) hrs
        (by rw [hcB, hcA]; simp; omega) h1 h2
      rw [List.append_assoc] at h
      refine h.congr (fun v => ?_) (fun ρ => ?_)
      · simp only [Connective.apply_correct]
      · cases neg <;> simp [toProp, Connective.toProp] <;> tauto
  | @quant n q p ih =>
    have hnc : n ≤ c := by
      rcases Nat.eq_zero_or_pos n with h | h
      · omega
      · have := hrs ⟨n - 1, by omega⟩; simp only [pos] at this; omega
    have hrs' : ∀ i : Fin (n + 1), pos (place rs n c) i < c + 1 := by
      intro i
      rcases Nat.lt_or_ge i.val n with h | h
      · have := hrs ⟨i, h⟩
        simp only [pos] at this ⊢
        rw [offset_place h]; omega
      · have e : i.val = n := by omega
        rw [e, pos_place rs hnc]; omega
    simp only [prefixWith, shape, Shape.left, matrixWith, List.length_cons] at hN ⊢
    have h := ih neg (place rs n c) (c + 1) hrs' (by omega)
    refine ⟨h.1.mono fun j hj => ?_, fun v => ?_⟩
    · rcases hj with ⟨i, rfl⟩ | hj
      · rcases Nat.lt_or_ge i.val n with hi | hi
        · refine Or.inl ⟨⟨i, hi⟩, ?_⟩
          simp only [pos]; rw [offset_place hi]
        · have e : i.val = n := by omega
          refine Or.inr ?_
          rw [e, pos_place rs hnc]; simp
      · exact Or.inr (by simp only [List.length_cons]; omega)
    · have hp : ∀ x, (pull (place rs n c) (setAt v c x) : Fin (n + 1) → ℝ) =
          append (pull rs v) x := by
        intro x
        funext i
        rcases Nat.lt_or_ge i.val n with hi | hi
        · have hlt := hrs ⟨i, hi⟩
          have e : pos (place rs n c) i = pos rs i := by simp only [pos]; rw [offset_place hi]
          simp only [pull, append, hi, dite_true]
          rw [e, valAt_setAt_ne (by simp only at hlt; omega)]
        · have e : pos (place rs n c) i = c := by
            rw [show i.val = n by omega, pos_place rs hnc]
          simp only [pull, append, show ¬i.val < n by omega, dite_false]
          rw [e, valAt_setAt_self (by omega)]
      change (if neg then q.dual else q).toProp (fun x => _) ↔ _
      rw [Quantifier.congr _ fun x => (h.2 (setAt v c x)).trans (by rw [hp])]
      cases neg <;> cases q <;> simp [toProp, Quantifier.toProp, Quantifier.dual]

/-- `p.prenexWith neg` is equivalent at every free valuation to `p`, or to `¬p` when `neg`. -/
theorem Scoped.prenexWith_correct (neg : Bool) (p : Scoped n) (ρ : Fin n → ℝ) :
    (p.prenexWith neg).toProp ρ ↔ if neg then ¬p.toProp ρ else p.toProp ρ := by
  let v : Fin (Prenex.arity n (p.prefixWith neg p.shape [])) → ℝ := fun j =>
    if h : j.val < n then ρ ⟨j, h⟩ else 0
  have hrs : ∀ i : Fin n, pos [] i < n := fun i => by simp [pos, offset]
  have h := p.matrixWith_correct (Prenex.arity n (p.prefixWith neg p.shape [])) neg [] n hrs
    (by rw [Prenex.arity_eq])
  rw [prenexWith, Prenex.quantify_correct _ _ ρ v fun i => by
    have := i.isLt; simp [v, valAt, Prenex.arity_eq]; intro; omega,
    h.2 v]
  have e : pull [] v = ρ := funext fun i => by
    have := i.isLt; simp [pull, pos, offset, valAt, v, Prenex.arity_eq]; intro; omega
  simp [e]

/-- On a formula with no binder, `prenexWith` produces one matrix at the original arity. -/
theorem Scoped.prenexWith_isQF {p : Scoped n} (h : p.isQF) (neg : Bool) :
    p.prenexWith neg = .matrix (p.matrixWith n neg p.shape [] n).2 := by
  show Prenex.quantify (p.prefixWith neg p.shape [])
    (p.matrixWith (Prenex.arity n (p.prefixWith neg p.shape [])) neg p.shape [] n).2 = _
  rw [prefixWith_isQF h]
  rfl

/-- The fallback case of `toPrenexWith`, for a node that is not a matrix, a negation
or a quantifier, is correct whichever way its `isQF` test goes: the result is
equivalent to `p`, or to `¬p` when `neg`. -/
private theorem Scoped.fallback_correct (neg : Bool) (p : Scoped n) (ρ : Fin n → ℝ) :
    (if p.isQF then Prenex.matrix (p.matrixWith n neg p.shape [] n).2 else p.prenexWith neg).toProp ρ
      ↔ if neg then ¬p.toProp ρ else p.toProp ρ := by
  split
  · rename_i h; rw [← prenexWith_isQF h]; exact prenexWith_correct neg p ρ
  · exact prenexWith_correct neg p ρ

/-- `p.toPrenexWith neg` is equivalent at every free valuation to `p`, or to `¬p` when
`neg`. -/
theorem Scoped.toPrenexWith_correct (neg : Bool) (p : Scoped n) (ρ : Fin n → ℝ) :
    (p.toPrenexWith neg).toProp ρ ↔ if neg then ¬p.toProp ρ else p.toProp ρ := by
  induction p generalizing neg with
  | matrix p =>
    have := p.nnfWith_correct neg ρ
    simpa [toPrenexWith, Prenex.toProp, Scoped.toProp] using this
  | not p ih =>
    have := ih (!neg) ρ
    cases neg <;> simpa [toPrenexWith, Scoped.toProp] using this
  | quant q p ih =>
    rw [toPrenexWith, Prenex.quant_correct]
    rw [Quantifier.congr _ fun x => ih neg (append ρ x)]
    cases neg <;> cases q <;> simp [Scoped.toProp, Quantifier.toProp, Quantifier.dual]
  | and p q => exact fallback_correct neg _ ρ
  | or p q => exact fallback_correct neg _ ρ
  | iff p q => exact fallback_correct neg _ ρ

/-- Prenex normalization preserves interpretation for every free valuation. -/
theorem Scoped.toPrenex_correct (p : Scoped n) (ρ : Fin n → ℝ) :
    p.toPrenex.toProp ρ ↔ p.toProp ρ := by
  simpa [toPrenex] using p.toPrenexWith_correct false ρ

end Hex.RealFormula
