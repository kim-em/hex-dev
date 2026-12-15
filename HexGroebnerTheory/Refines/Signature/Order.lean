/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Compare
public import HexGroebnerTheory.Refines.Table
public import HexGroebnerTheory.Signature.Cover
public import HexGroebner.Signature.Basic
import all HexGroebner.Signature.Basic
import all HexGroebner.Monomial

@[expose] public section

/-! The executable signature comparisons are the Schreyer and ratio orders.

A stored signature `Sig` holds an index and the arena identifier of its
Schreyer monomial. It represents a module term `s` of
`HexGroebnerTheory.Signature` when the indices agree and the identifier's
exponent function is `s.schreyer` (`Represents`). For a coherent arena:

* `compareSig` is the Schreyer order (`compareSig_eq`);
* `compareRatio` and `State.ratio`, given identifiers of the two leading
  monomials, compare `lm(y)·sig x` with `lm(x)·sig y`, the ratio order of
  `Label.RatioLt` (`compareRatio_eq`, `compareRatio_lt`);
* `compareSigValues` compares a signature whose Schreyer monomial is an
  exponent vector, such as `values T #[q, sc] #[]`, with a stored one
  (`compareSigValues_eq`, `values_pair`).

The comparisons on exponent vectors (`compareValues`, `compareWith`) are the
named order (`compareValues_eq`, `compareWith_eq`). -/

namespace HexGroebnerTheory.Refines.Signature
open Hex Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature

/-- An ordering with the same strict and equality results as `compare x y` is `compare x y`. -/
theorem ordering_eq {α : Type*} [LinearOrder α] {o : Ordering} {x y : α}
    (hlt : o = .lt ↔ x < y) (heq : o = .eq ↔ x = y) : o = compare x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]; exact hlt.mpr h
  · rw [compare_eq_iff_eq.mpr rfl]; exact heq.mpr rfl
  · rw [compare_gt_iff_gt.mpr h]
    cases o
    · exact absurd (hlt.mp rfl) (not_lt_of_gt h)
    · exact absurd (heq.mp rfl) (ne_of_gt h)
    · rfl

section Term

variable {σ K : Type*} [Field K] {m : MonomialOrder σ} {r : ℕ} {f : Fin r → MvPolynomial σ K}

/-- The Schreyer order compares the Schreyer monomials, then the indices. -/
theorem compare_term (s s' : Term m f) :
    compare s s' = (compare (m.toSyn s.schreyer) (m.toSyn s'.schreyer)).then
      (compare s.index.val s'.index.val) := by
  symm
  apply ordering_eq
  · rw [Ordering.then_eq_lt, compare_lt_iff_lt, compare_eq_iff_eq, compare_lt_iff_lt,
      Term.lt_iff]
    simp only [Term.schreyer, Fin.lt_def]
  · rw [Ordering.then_eq_eq, compare_eq_iff_eq, compare_eq_iff_eq]
    constructor
    · rintro ⟨h, hi⟩
      have hi : s.index = s'.index := Fin.ext hi
      have h := m.toSyn.injective h
      simp only [Term.schreyer, hi] at h
      exact Term.ext hi (add_right_cancel h)
    · rintro rfl; exact ⟨rfl, rfl⟩

end Term

variable {context : Context} {T : MonomialTable}

/-- The named order on exponent vectors is the order of their exponent functions. -/
theorem cmp_eq (a b : Mono context.variables) :
    context.order.cmp context.variables a b =
      compare ((order context).toSyn (HexMvPolyTheory.monoEquiv a))
        ((order context).toSyn (HexMvPolyTheory.monoEquiv b)) := by
  apply ordering_eq
  · exact HexGroebnerTheory.compare_lt _ _ _
  · rw [Std.LawfulEqCmp.compare_eq_iff_eq]
    exact ⟨fun h => h ▸ rfl,
      fun h => HexMvPolyTheory.monoEquiv.injective ((order context).toSyn.injective h)⟩

/-- Packed comparison of identifiers is the order of their exponent functions. -/
theorem tableCompare_eq (hT : Coherent T context.variables) (a b : Nat) :
    T.compare context.order a b =
      compare ((order context).toSyn (mono T context.variables a))
        ((order context).toSyn (mono T context.variables b)) := by
  rw [compare_eq hT]; exact cmp_eq _ _

/-- Exponent function of a `u64` exponent vector, read at arity `n`. -/
noncomputable def monoOf (n : Nat) (v : Array UInt64) : Fin n →₀ ℕ :=
  HexMvPolyTheory.monoEquiv (ofValues n v)

private theorem getElem!_map (v : Array UInt64) (i : Nat) :
    (v.map (·.toNat))[i]! = v[i]!.toNat := by
  simp only [getElem!_def, Array.getElem?_map]
  cases v[i]? <;> rfl

private theorem kernel_mono (n : Nat) (v : Array UInt64) :
    MvPoly.Kernel.mono n (v.map (·.toNat)).toList = ofValues n v := by
  ext i
  simp only [MvPoly.Kernel.mono, ofValues, Hex.Vector.getElem_ofFn']
  rw [← getElem!_map, getElem!_def, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

/-- `compareValues` is the named order on vectors of the arity. -/
theorem compareValues_eq {v w : Array UInt64} (hv : v.size = context.variables)
    (hw : w.size = context.variables) :
    compareValues context.order v w =
      compare ((order context).toSyn (monoOf context.variables v))
        ((order context).toSyn (monoOf context.variables w)) := by
  have he : compareValues context.order v w =
      context.order.compareExponents (v.map (·.toNat)) (w.map (·.toNat)) := by
    unfold compareValues TermOrder.compareExponents
    have hg (u : Array UInt64) :
        (fun (i : Nat) => (u.map (·.toNat))[i]!) = fun (i : Nat) => (u[i]! : UInt64).toNat :=
      funext (getElem!_map u)
    cases context.order <;> simp only [Array.size_map, hg]
  rw [he, compareExponents_eq _ (by simpa using hv) (by simpa using hw), kernel_mono, kernel_mono,
    cmp_eq]
  rfl

/-- The exponent vector of an identifier, as `compareWith` reads it. -/
theorem monoOf_arena (hT : Coherent T context.variables) (b : Nat) :
    monoOf context.variables ((Array.range T.arity).map fun i => T.exponent b i) =
      mono T context.variables b := by
  ext i
  have hi : i.val < T.arity := by rw [hT.arity]; exact i.isLt
  simp [monoOf, mono, ofValues, vec, getElem!_def, Array.getElem?_map, Array.getElem?_range, hi]

/-- `compareWith` is the order of the exponent functions. -/
theorem compareWith_eq (hT : Coherent T context.variables) {v : Array UInt64}
    (hv : v.size = context.variables) (b : Nat) :
    compareWith T context.order v b =
      compare ((order context).toSyn (monoOf context.variables v))
        ((order context).toSyn (mono T context.variables b)) := by
  unfold compareWith
  rw [compareValues_eq hv (by simp [hT.arity]), monoOf_arena hT]

private theorem foldl_push (g : Nat → UInt64) (s k : Nat) (init : Array UInt64) :
    (List.range' s k).foldl (fun out i => out.push (g i)) init =
      init ++ ((List.range' s k).map g).toArray := by
  induction k generalizing s init with
  | zero => simp
  | succ k ih => simp [List.range'_succ, ih]

/-- `values` computes, for each coordinate, the sum of the `plus` exponents followed by
truncated subtraction of the `minus` exponents, reduced modulo `2^64`. The difference is
exact when it is nonnegative and fits in `UInt64`, as for `values_pair`. -/
theorem values_eq (T : MonomialTable) (plus minus : Array Nat) :
    values T plus minus = (Array.range T.arity).map fun i =>
      (minus.foldl (fun e a => e - (T.exponent a i).toNat)
        (plus.foldl (fun e a => e + (T.exponent a i).toNat) 0)).toUInt64 := by
  unfold values
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    Array.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rw [foldl_push, Array.emptyWithCapacity_eq, Array.empty_append]
  apply Array.ext'
  simp [Array.toList_range, List.range_eq_range']
  rfl

/-- `values T #[a, b] #[]` is the product of two arena monomials. -/
theorem values_pair (hT : Coherent T context.variables) (a b : Nat) :
    (values T #[a, b] #[]).size = context.variables ∧
      monoOf context.variables (values T #[a, b] #[]) =
        mono T context.variables a + mono T context.variables b := by
  have hv := values_eq T #[a, b] #[]
  have hlt (c i : Nat) : (T.exponent c i).toNat < 2 ^ 32 :=
    (Table.exponent_lt T c i).trans_le (by cases T.width <;> decide)
  refine ⟨by rw [hv]; simp [hT.arity], ?_⟩
  ext i
  have hi : i.val < T.arity := by rw [hT.arity]; exact i.isLt
  have h64 : (T.exponent a i).toNat + (T.exponent b i).toNat < 2 ^ 64 := by
    have := hlt a i; have := hlt b i; omega
  simp only [monoOf, ofValues, HexMvPolyTheory.monoEquiv_apply, Finsupp.coe_add, Pi.add_apply,
    mono, vec, hv]
  simp [getElem!_def, Array.getElem?_map, Array.getElem?_range, hi, Nat.toUInt64]
  omega

variable {K : Type*} [Field K] {r : ℕ} {f : Fin r → MvPolynomial (Fin context.variables) K}

/-- A stored signature represents the module term `s`: same index, and its
identifier's exponent function is the Schreyer monomial of `s`. -/
def Represents (T : MonomialTable) (a : Sig) (s : Term (order context) f) : Prop :=
  s.index.val = a.index ∧ s.schreyer = mono T context.variables a.schreyer

/-- `compareSig` is the Schreyer order. -/
theorem compareSig_eq (hT : Coherent T context.variables) {a b : Sig}
    {s s' : Term (order context) f} (ha : Represents T a s) (hb : Represents T b s') :
    compareSig T context.order a b = compare s s' := by
  rw [compare_term, compareSig, tableCompare_eq hT, ← ha.2, ← hb.2, ha.1, hb.1]

/-- `compareSigValues` is the Schreyer order, for an exponent vector `v` of the
Schreyer monomial of `s`. -/
theorem compareSigValues_eq (hT : Coherent T context.variables) {index : Nat}
    {v : Array UInt64} {b : Sig} {s s' : Term (order context) f} (hs : s.index.val = index)
    (hv : v.size = context.variables) (hsv : monoOf context.variables v = s.schreyer)
    (hb : Represents T b s') :
    compareSigValues T context.order index v b = compare s s' := by
  rw [compare_term, compareSigValues, compareWith_eq hT hv, hsv, ← hb.2, hs, hb.1]

/-- `compareRatio` compares `lm(y)·sig x` with `lm(x)·sig y`, for `la`, `lb` the
identifiers of the leading monomials `da`, `db`. -/
theorem compareRatio_eq (hT : Coherent T context.variables) {a b : Sig}
    {s s' : Term (order context) f} {la lb : Nat} {da db : Fin context.variables →₀ ℕ}
    (ha : Represents T a s) (hb : Represents T b s')
    (hla : mono T context.variables la = da) (hlb : mono T context.variables lb = db) :
    compareRatio T context.order a b la lb = compare (Term.shift db s) (Term.shift da s') := by
  obtain ⟨h1, h2⟩ := values_pair hT a.schreyer lb
  obtain ⟨h3, h4⟩ := values_pair hT b.schreyer la
  rw [compare_term, compareRatio, Native.Vectors.ratio, Native.Vectors.ratioPortable,
    compareValues_eq h1 h3, h2, h4, Term.schreyer_shift,
    Term.schreyer_shift, ← ha.2, ← hb.2, hla, hlb, Term.shift_index, Term.shift_index, ha.1, hb.1,
    add_comm db, add_comm da]

section Label

variable {a b : Sig} {x y : Label (order context) f} {la lb : Nat}

/-- `compareRatio` reports `.lt` exactly when `ratio x < ratio y`. -/
theorem compareRatio_lt (hT : Coherent T context.variables)
    (ha : Represents T a x.sig) (hb : Represents T b y.sig)
    (hla : mono T context.variables la = (order context).degree x.poly)
    (hlb : mono T context.variables lb = (order context).degree y.poly) :
    compareRatio T context.order a b la lb = .lt ↔ Label.RatioLt (order context) f x y := by
  rw [compareRatio_eq hT ha hb hla hlb, compare_lt_iff_lt]; rfl

/-- `compareRatio` reports `.gt` exactly when `ratio y < ratio x`. -/
theorem compareRatio_gt (hT : Coherent T context.variables)
    (ha : Represents T a x.sig) (hb : Represents T b y.sig)
    (hla : mono T context.variables la = (order context).degree x.poly)
    (hlb : mono T context.variables lb = (order context).degree y.poly) :
    compareRatio T context.order a b la lb = .gt ↔ Label.RatioLt (order context) f y x := by
  rw [compareRatio_eq hT ha hb hla hlb, compare_gt_iff_gt]; rfl

/-- `compareRatio` reports `.eq` exactly when the ratios are equal: the two
multiplied signatures coincide. -/
theorem compareRatio_eq_iff (hT : Coherent T context.variables)
    (ha : Represents T a x.sig) (hb : Represents T b y.sig)
    (hla : mono T context.variables la = (order context).degree x.poly)
    (hlb : mono T context.variables lb = (order context).degree y.poly) :
    compareRatio T context.order a b la lb = .eq ↔
      Term.shift ((order context).degree y.poly) x.sig =
        Term.shift ((order context).degree x.poly) y.sig := by
  rw [compareRatio_eq hT ha hb hla hlb, compare_eq_iff_eq]

end Label

/-- `State.ratio` is `compareRatio` of the stored labels and leading monomials. -/
theorem State.ratio_def (state : State) (a b : Nat) :
    state.ratio T context.order a b = compareRatio T context.order (state.labels.sig a)
      (state.labels.sig b) (state.leadingAt a) (state.leadingAt b) := by
  unfold State.ratio; rfl

/-- info: 'HexGroebnerTheory.Refines.Signature.compare_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_term

/-- info: 'HexGroebnerTheory.Refines.Signature.cmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cmp_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.tableCompare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tableCompare_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.compareValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareValues_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.compareWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareWith_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.values_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.values_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values_pair

/-- info: 'HexGroebnerTheory.Refines.Signature.compareSig_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareSig_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.compareSigValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareSigValues_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.compareRatio_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareRatio_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.compareRatio_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareRatio_lt

/-- info: 'HexGroebnerTheory.Refines.Signature.compareRatio_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareRatio_gt

/-- info: 'HexGroebnerTheory.Refines.Signature.compareRatio_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareRatio_eq_iff

end HexGroebnerTheory.Refines.Signature
