/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Lazard
public import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition
public import TauCeti.ModelTheory.Order

/-!
# First-order formulas of ordered rings

A prenex formula `Prenex n` denotes a formula of the first-order language of ordered rings
`Language.ring.sum Language.order` with free variables `Fin n` (`Prenex.formula`), realized over
`ℝ` exactly when the formula holds (`realize_formula`). A quantifier-free `QF n` denotes a
quantifier-free formula (`isQF_qf`).

The coordinates of a `Prenex n` are its `n` parameters followed by its bound variables, outermost
binder first. Below `k` binders the coordinates `Fin (n + k)` split as `Fin n ⊕ Fin k`, the
free and bound variables of `BoundedFormula (Fin n) k`. An atom compares an integer polynomial
with zero; its term is any term of the language with that polynomial
(`Term.toMvPolynomial_surjective`), and its formula is Tau Ceti's `Term.signFormula` or its
negation.

`checkQE_formula`: a certificate accepted by `checkQE` gives a quantifier-free formula equivalent
to the prenex formula at every assignment of its free variables;
`exists_isQF_realize_iff_of_checkQE` states it in the shape of Tau Ceti's
`exists_isQF_realize_iff`, with no parameters from `ℝ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Hex Hex.RealFormula

namespace HexCADTheory

/-- The first-order language of ordered rings. -/
local notation "ℒ" => Language.ring.sum Language.order

/-- `ℝ` as a structure of the language of rings, interpreting its symbols by the ring operations
of `ℝ`, with the compatibility equations linking the two. -/
scoped instance realCompatibleRing : Ring.CompatibleRing ℝ := Ring.compatibleRingOfRing ℝ

/-- `ℝ` as a structure of the language of orders. -/
scoped instance realOrderStructure : Language.order.Structure ℝ := orderStructure ℝ

variable {n k : ℕ}

/-- A term of `ℒ` for a polynomial of the `n + k` coordinates below `k` binders. -/
noncomputable def term (p : Poly (n + k)) : Term ℒ (Fin n ⊕ Fin k) :=
  (Term.toMvPolynomial_surjective (L := Language.order)
    ((HexMvPolyTheory.toMvPolynomial p).rename finSumFinEquiv.symm)).choose

/-- `Sum.elim v xs`, read through `finSumFinEquiv`, is the appended assignment `Fin.append v xs`. -/
private theorem sumElim_comp_symm (v : Fin n → ℝ) (xs : Fin k → ℝ) :
    Sum.elim v xs ∘ finSumFinEquiv.symm = Fin.append v xs := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- The term of a polynomial realizes to the polynomial's value at the appended assignment. -/
theorem realize_term (p : Poly (n + k)) (v : Fin n → ℝ) (xs : Fin k → ℝ) :
    (term p).realize (Sum.elim v xs) = p.eval (Fin.append v xs) := by
  rw [Term.realize_eq_aeval_toMvPolynomial, term,
    (Term.toMvPolynomial_surjective (L := Language.order) _).choose_spec, MvPolynomial.aeval_rename,
    sumElim_comp_symm, Poly.eval, ← HexMvPolyTheory.eval₂_toMvPolynomial,
    MvPolynomial.aeval_def]
  rfl

/-- The formula of an atom: its polynomial compared with zero. -/
noncomputable def atom (a : Atom (n + k)) : BoundedFormula ℒ (Fin n) k :=
  match a.cmp with
  | .eq => (term a.p).signFormula .zero
  | .ne => ((term a.p).signFormula .zero).not
  | .lt => (term a.p).signFormula .neg
  | .ge => ((term a.p).signFormula .neg).not
  | .gt => (term a.p).signFormula .pos
  | .le => ((term a.p).signFormula .pos).not

/-- The formula of a Boolean combination of atoms below `k` binders, with `tt` and `ff` sent to `⊤`
and `⊥`. -/
noncomputable def qf : QF (n + k) → BoundedFormula ℒ (Fin n) k
  | .atom a => atom a
  | .tt => ⊤
  | .ff => ⊥
  | .not p => (qf p).not
  | .and p q => qf p ⊓ qf q
  | .or p q => qf p ⊔ qf q
  | .iff p q => (qf p).iff (qf q)

/-- The formula of a prenex formula below `k` binders. -/
noncomputable def prenex : (k : ℕ) → Prenex (n + k) → BoundedFormula ℒ (Fin n) k
  | _, .matrix p => qf p
  | k, .quant .existsReal p => (prenex (k + 1) p).ex
  | k, .quant .forallReal p => (prenex (k + 1) p).all

/-- The formula of `ℒ` with free variables `Fin n` denoted by a prenex formula. -/
noncomputable def _root_.Hex.RealFormula.Prenex.formula (p : Prenex n) : Formula ℒ (Fin n) :=
  prenex 0 p

/-- The quantifier-free formula of `ℒ` with free variables `Fin n` denoted by a `QF n`. -/
noncomputable def _root_.Hex.RealFormula.QF.formula (p : QF n) : Formula ℒ (Fin n) := qf (k := 0) p

/-- The formula of an atom is quantifier-free. -/
theorem isQF_atom (a : Atom (n + k)) : (atom a).IsQF := by
  unfold atom
  split <;> first
    | exact Term.isQF_signFormula _ _
    | exact (Term.isQF_signFormula _ _).not

/-- The formula `qf p` of a Boolean combination of atoms is quantifier-free. -/
theorem isQF_qf : ∀ p : QF (n + k), (qf p).IsQF
  | .atom a => isQF_atom a
  | .tt => BoundedFormula.IsQF.top
  | .ff => BoundedFormula.isQF_bot
  | .not p => (isQF_qf p).not
  | .and p q => (isQF_qf p).inf (isQF_qf q)
  | .or p q => (isQF_qf p).sup (isQF_qf q)
  | .iff p q => ((isQF_qf p).imp (isQF_qf q)).inf ((isQF_qf q).imp (isQF_qf p))

/-- The formula of a `QF n` is quantifier-free. -/
theorem _root_.Hex.RealFormula.QF.isQF_formula (p : QF n) : p.formula.IsQF := isQF_qf (k := 0) p

/-- The formula of an atom holds exactly when the atom does, at the appended assignment. -/
theorem realize_atom (a : Atom (n + k)) (v : Fin n → ℝ) (xs : Fin k → ℝ) :
    (atom a).Realize v xs ↔ a.toProp (Fin.append v xs) := by
  obtain ⟨p, c⟩ := a
  have h := realize_term p v xs
  cases c <;>
    simp [atom, Atom.toProp, Cmp.toProp, h, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff, not_lt]

/-- The formula `qf p` holds at the free values `v` and bound values `xs` exactly when
`p.toProp (Fin.append v xs)` does. -/
theorem realize_qf : ∀ (p : QF (n + k)) (v : Fin n → ℝ) (xs : Fin k → ℝ),
    (qf p).Realize v xs ↔ p.toProp (Fin.append v xs)
  | .atom a, v, xs => realize_atom a v xs
  | .tt, _, _ => by simp [qf, QF.toProp]
  | .ff, _, _ => by simp [qf, QF.toProp]
  | .not p, v, xs => by simp [qf, QF.toProp, realize_qf p v xs]
  | .and p q, v, xs => by simp [qf, QF.toProp, realize_qf p v xs, realize_qf q v xs]
  | .or p q, v, xs => by simp [qf, QF.toProp, realize_qf p v xs, realize_qf q v xs]
  | .iff p q, v, xs => by simp [qf, QF.toProp, realize_qf p v xs, realize_qf q v xs]

/-- Appending a value after `k` bound values is appending it after all `n + k` coordinates. -/
theorem append_snoc (v : Fin n → ℝ) (xs : Fin k → ℝ) (x : ℝ) :
    Fin.append v (Fin.snoc xs x : Fin (k + 1) → ℝ) = append (Fin.append v xs) x := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have h : (Fin.castAdd (k + 1) j).val < n + k := by simp; omega
    rw [Fin.append_left, append, dite_eq_left h,
      show (⟨(Fin.castAdd (k + 1) j).val, h⟩ : Fin (n + k)) = Fin.castAdd k j from rfl,
      Fin.append_left]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · have h : ¬ (Fin.natAdd n (Fin.last k)).val < n + k := by simp
      rw [Fin.append_right, Fin.snoc_last, append, dite_eq_right h]
    · have h : (Fin.natAdd n (Fin.castSucc j)).val < n + k := by simp
      rw [Fin.append_right, Fin.snoc_castSucc, append, dite_eq_left h,
        show (⟨(Fin.natAdd n (Fin.castSucc j)).val, h⟩ : Fin (n + k)) = Fin.natAdd n j from rfl,
        Fin.append_right]

/-- The formula of a prenex formula below `k` binders holds exactly when the prenex formula does, at
the appended assignment. -/
theorem realize_prenex : ∀ (k : ℕ) (p : Prenex (n + k)) (v : Fin n → ℝ) (xs : Fin k → ℝ),
    (prenex k p).Realize v xs ↔ p.toProp (Fin.append v xs)
  | _, .matrix p, v, xs => by rw [prenex]; exact realize_qf p v xs
  | k, .quant .existsReal p, v, xs => by
    simp only [prenex, BoundedFormula.realize_ex, Prenex.toProp, realize_prenex (k + 1) p,
      append_snoc]
  | k, .quant .forallReal p, v, xs => by
    simp only [prenex, BoundedFormula.realize_all, Prenex.toProp, realize_prenex (k + 1) p,
      append_snoc]

/-- Appending no bound values leaves the assignment unchanged. -/
private theorem append_elim0 (v : Fin n → ℝ) (xs : Fin 0 → ℝ) : Fin.append v xs = v := by
  funext i
  exact Fin.append_left v xs i

/-- **Semantics bridge.** The formula of a prenex formula holds exactly when it does. -/
theorem _root_.Hex.RealFormula.Prenex.realize_formula (p : Prenex n) (v : Fin n → ℝ) :
    p.formula.Realize v ↔ p.toProp v := by
  rw [Prenex.formula, Formula.Realize]
  exact (realize_prenex 0 p v _).trans (by rw [append_elim0])

/-- The formula of a `QF n` holds exactly when the `QF n` does. -/
theorem _root_.Hex.RealFormula.QF.realize_formula (p : QF n) (v : Fin n → ℝ) :
    p.formula.Realize v ↔ p.toProp v := by
  rw [QF.formula, Formula.Realize]
  exact (realize_qf (k := 0) p v _).trans (by rw [append_elim0])

open Hex.CAD.Cert in
/-- **Quantifier elimination, first-order form.** A certificate accepted by `checkQE` for the
prefix view of `φ` and the answer `ψ` shows that `ψ.formula` is quantifier-free and is realized
over `ℝ` exactly where `φ.formula` is, at every assignment of the free variables. -/
theorem checkQE_formula {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert =
      true) :
    ψ.formula.IsQF ∧ ∀ v : Fin n → ℝ, φ.formula.Realize v ↔ ψ.formula.Realize v :=
  ⟨ψ.isQF_formula, fun v ↦ by
    rw [Prenex.realize_formula, QF.realize_formula]
    exact checkQE_sound_prenex h v⟩

open Hex.CAD.Cert in
/-- A checked certificate supplies the quantifier-free witness `ψ.formula.relabel Sum.inr` of Tau
Ceti's `exists_isQF_realize_iff` for `φ.formula.relabel Sum.inr`; the witness uses no
parameters from `ℝ`. -/
theorem exists_isQF_realize_iff_of_checkQE {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator}
    {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert =
      true) :
    ∃ χ : Formula ℒ (ℝ ⊕ Fin n), χ.IsQF ∧
      ∀ v : Fin n → ℝ, (φ.formula.relabel Sum.inr).Realize (Sum.elim id v) ↔
        χ.Realize (Sum.elim id v) := by
  obtain ⟨hqf, hiff⟩ := checkQE_formula h
  refine ⟨ψ.formula.relabel Sum.inr, ?_, fun v ↦ ?_⟩
  · exact hqf.relabel _
  · simp only [Formula.realize_relabel, Sum.elim_comp_inr, hiff v]

/-! Trust-surface check. -/

/--
info: 'HexCADTheory.checkQE_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkQE_formula

end HexCADTheory
