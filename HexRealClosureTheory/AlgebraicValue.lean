/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexRealClosureTheory.Algebraic
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Order.Lattice
public import Mathlib.Algebra.Order.Ring.InjSurj
public section

/-!
# The field of selected values of a simple algebraic extension

`Context.field` is the subfield of the ambient real closed field consisting of the values
`Element.denote` of stored elements, and `Value` is its type with the inherited field and linear
order. `Element.toValue` maps storage onto it surjectively; `Element.toValue_equal` identifies its
kernel with `Element.equal`, and `Element.toValue_add`, `Element.toValue_mul`, `Element.toValue_inv`
and the related lemmas show it commutes with the executable operations and `Element.sign_toValue`
with the cached sign.

`Context.setoid` is semantic equality on stored elements, and `Context.quotientEquiv` identifies its
quotient with `Context.field`. `Context.quotientField` and `Context.quotientOrder` are an ordered
field (`Context.quotientOrdered`) whose operations are the packed operations lifted to classes, and
whose order and its decisions are the executable comparison and equality of representatives, so
`Context.quotient_add` through `Context.quotient_nat`, `Context.quotient_compare_mk` and
`Context.quotient_decidableLT` hold by `rfl`. Only the laws come from evaluation, which is a strictly
monotone ring homomorphism `Context.quotientHom` onto the selected values.
-/

namespace Hex.RealClosure.Algebraic
variable {E : Type u} {K : Type v} {Ctx : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
variable (h1 : f 1 = 1) (ha : ∀ a b, f (a + b) = f a + f b)
variable (hs : ∀ a b, f (a - b) = f a - f b)
variable (hm : ∀ a b, f (a * b) = f a * f b)
variable (hnat : ∀ n : Nat, f (n : E) = (n : K))
variable (hsign : ∀ a, coeffSign a = (SignType.sign (f a) : Int))
variable (hn : ∀ a, f (-a) = -f a) (hi : ∀ a, f a⁻¹ = (f a)⁻¹)

/-- The selected values form a genuine subfield; closure follows from the
actual executable operations, rather than field laws on representatives. -/
@[expose] noncomputable def Context.field
    (context : Context E Ctx coeffSign parent) : Subfield K where
  carrier := Set.range (Element.denote f hz h1 ha hs hm hnat hsign (context := context))
  zero_mem' := ⟨0, Element.denote_zero f hz h1 ha hs hm hnat hsign⟩
  one_mem' := ⟨1, Element.denote_one f hz h1 ha hs hm hnat hsign hn hi⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, Element.denote_add f hz h1 ha hs hm hnat hsign hn hi x y⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨-x, Element.denote_neg f hz h1 ha hs hm hnat hsign hn hi x⟩
  mul_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, Element.denote_mul f hz h1 ha hs hm hnat hsign hn hi x y⟩
  inv_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨x⁻¹, Element.denote_inv f hz h1 ha hs hm hnat hsign hn hi x⟩

/-- Mathematical selected values, with the field and order inherited from
their image subfield. Core constructors do not consume these semantic laws. -/
noncomputable abbrev Value (context : Context E Ctx coeffSign parent) :=
  context.field f hz h1 ha hs hm hnat hsign hn hi

-- The value type has lawful field and order instances inherited from the image.
noncomputable example (context : Context E Ctx coeffSign parent) :
    Field (Value f hz h1 ha hs hm hnat hsign hn hi context) := inferInstance
noncomputable example (context : Context E Ctx coeffSign parent) :
    LinearOrder (Value f hz h1 ha hs hm hnat hsign hn hi context) := inferInstance
noncomputable example (context : Context E Ctx coeffSign parent) :
    IsStrictOrderedRing (Value f hz h1 ha hs hm hnat hsign hn hi context) := inferInstance

/-- The value of a stored element in the subfield `Context.field` of selected values. -/
@[expose] noncomputable def Element.toValue {context : Context E Ctx coeffSign parent}
    (a : Element context) : context.field f hz h1 ha hs hm hnat hsign hn hi :=
  ⟨a.denote f hz h1 ha hs hm hnat hsign, ⟨a, rfl⟩⟩

include hn hi in
/-- Two stored elements have the same value exactly when the executable `Element.equal`
returns `true`. -/
theorem Element.toValue_equal {context : Context E Ctx coeffSign parent}
    (a b : Element context) :
    a.toValue f hz h1 ha hs hm hnat hsign hn hi =
      b.toValue f hz h1 ha hs hm hnat hsign hn hi ↔ a.equal b = true := by
  rw [Subtype.ext_iff, toValue, toValue]
  exact (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a b).symm

include hn hi in
/-- Every selected value is the value of some stored element. -/
theorem Element.toValue_surjective {context : Context E Ctx coeffSign parent} :
    Function.Surjective (Element.toValue f hz h1 ha hs hm hnat hsign hn hi
      (context := context)) := by
  intro y
  obtain ⟨a, ha⟩ := y.property
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

namespace Element
variable {context : Context E Ctx coeffSign parent}

include hn hi in
/-- The value of the zero element is `0`. -/
theorem toValue_zero : toValue f hz h1 ha hs hm hnat hsign hn hi
    (0 : Element context) = 0 := by
  apply Subtype.ext
  exact denote_zero f hz h1 ha hs hm hnat hsign

include hn hi in
/-- The value of the one element is `1`. -/
theorem toValue_one : toValue f hz h1 ha hs hm hnat hsign hn hi
    (1 : Element context) = 1 := by
  apply Subtype.ext
  exact denote_one f hz h1 ha hs hm hnat hsign hn hi

include hn hi in
/-- The value map commutes with executable addition. -/
theorem toValue_add (a b : Element context) :
    (a + b).toValue f hz h1 ha hs hm hnat hsign hn hi =
      a.toValue f hz h1 ha hs hm hnat hsign hn hi +
        b.toValue f hz h1 ha hs hm hnat hsign hn hi := by
  apply Subtype.ext
  exact denote_add f hz h1 ha hs hm hnat hsign hn hi a b

include hn hi in
/-- The value map commutes with executable subtraction. -/
theorem toValue_sub (a b : Element context) :
    (a - b).toValue f hz h1 ha hs hm hnat hsign hn hi =
      a.toValue f hz h1 ha hs hm hnat hsign hn hi -
        b.toValue f hz h1 ha hs hm hnat hsign hn hi := by
  apply Subtype.ext
  exact denote_sub f hz h1 ha hs hm hnat hsign hn hi a b

include hn hi in
/-- The value map commutes with executable negation. -/
theorem toValue_neg (a : Element context) :
    (-a).toValue f hz h1 ha hs hm hnat hsign hn hi =
      -(a.toValue f hz h1 ha hs hm hnat hsign hn hi) := by
  apply Subtype.ext
  exact denote_neg f hz h1 ha hs hm hnat hsign hn hi a

include hn hi in
/-- The value map commutes with executable multiplication. -/
theorem toValue_mul (a b : Element context) :
    (a * b).toValue f hz h1 ha hs hm hnat hsign hn hi =
      a.toValue f hz h1 ha hs hm hnat hsign hn hi *
        b.toValue f hz h1 ha hs hm hnat hsign hn hi := by
  apply Subtype.ext
  exact denote_mul f hz h1 ha hs hm hnat hsign hn hi a b

include hn hi in
/-- The value map commutes with executable inversion. -/
theorem toValue_inv (a : Element context) :
    (a⁻¹).toValue f hz h1 ha hs hm hnat hsign hn hi =
      (a.toValue f hz h1 ha hs hm hnat hsign hn hi)⁻¹ := by
  apply Subtype.ext
  exact denote_inv f hz h1 ha hs hm hnat hsign hn hi a

include hn hi in
/-- The value map commutes with executable division. -/
theorem toValue_div (a b : Element context) :
    (a / b).toValue f hz h1 ha hs hm hnat hsign hn hi =
      a.toValue f hz h1 ha hs hm hnat hsign hn hi /
        b.toValue f hz h1 ha hs hm hnat hsign hn hi := by
  apply Subtype.ext
  exact denote_div f hz h1 ha hs hm hnat hsign hn hi a b

include hn hi in
/-- The value map sends the natural-number cast `n` to `n`. -/
theorem toValue_nat (n : Nat) :
    (n : Element context).toValue f hz h1 ha hs hm hnat hsign hn hi = n := by
  apply Subtype.ext
  exact denote_nat f hz h1 ha hs hm hnat hsign hn hi n

include hn hi in
/-- The executable sign of an element is the sign of its image under `toValue`. -/
theorem sign_toValue (a : Element context) : a.sign =
    (SignType.sign (a.toValue f hz h1 ha hs hm hnat hsign hn hi) : Int) := by
  rw [a.sign_spec f hz h1 ha hs hm hnat hsign hn hi]
  congr 1

end Element

/-- Semantic equality on stored representatives. Its equivalence laws follow
from the actual sign-query semantics; no representative field laws are assumed. -/
@[expose] def Context.setoid (context : Context E Ctx coeffSign parent) :
    Setoid (Element context) where
  r a b := a.equal b = true
  iseqv := {
    refl := fun a => (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a a).mpr rfl
    symm := by
      intro a b h
      exact (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi b a).mpr
        ((Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a b).mp h).symm
    trans := by
      intro a b c hab hbc
      exact (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a c).mpr
        (((Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a b).mp hab).trans
          ((Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi b c).mp hbc)) }

/-- Evaluation of semantic-equality classes of stored elements in the subfield of selected
values, well defined by `Element.toValue_equal`. -/
@[expose] noncomputable def Context.quotientMap (context : Context E Ctx coeffSign parent) :
    Quotient (context.setoid f hz h1 ha hs hm hnat hsign hn hi) →
      context.field f hz h1 ha hs hm hnat hsign hn hi :=
  Quotient.lift (Element.toValue f hz h1 ha hs hm hnat hsign hn hi)
    (fun a b h => (Element.toValue_equal f hz h1 ha hs hm hnat hsign hn hi a b).mpr h)

/-- The field of selected values is precisely the semantic quotient of storage. -/
noncomputable def Context.quotientEquiv (context : Context E Ctx coeffSign parent) :
    Quotient (context.setoid f hz h1 ha hs hm hnat hsign hn hi) ≃
      context.field f hz h1 ha hs hm hnat hsign hn hi :=
  Equiv.ofBijective (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi) (by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          apply Quotient.sound
          exact (Element.toValue_equal f hz h1 ha hs hm hnat hsign hn hi a b).mp hxy
    · intro y
      obtain ⟨a, ha⟩ := Element.toValue_surjective f hz h1 ha hs hm hnat hsign hn hi y
      exact ⟨Quotient.mk _ a, ha⟩)

include hn hi in
/-- `a.compare b` differs from `.gt` exactly when the denotation of `a` is at most that of `b`. -/
private theorem Element.compare_ne_gt {context : Context E Ctx coeffSign parent}
    (a b : Element context) :
    a.compare b ≠ .gt ↔ a.denote f hz h1 ha hs hm hnat hsign ≤ b.denote f hz h1 ha hs hm hnat hsign := by
  rw [Element.compare_spec f hz h1 ha hs hm hnat hsign hn hi]
  split_ifs with hlt heq
  · simp [hlt.le]
  · simp [heq]
  · simp only [ne_eq, not_true_eq_false, false_iff, not_le]
    exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)

include hn hi in
/-- `a.compare b = .lt` exactly when the denotation of `a` is less than that of `b`. -/
private theorem Element.compare_eq_lt {context : Context E Ctx coeffSign parent}
    (a b : Element context) :
    a.compare b = .lt ↔ a.denote f hz h1 ha hs hm hnat hsign < b.denote f hz h1 ha hs hm hnat hsign := by
  rw [Element.compare_spec f hz h1 ha hs hm hnat hsign hn hi]
  split_ifs with hlt heq
  · simp [hlt]
  · simp [heq]
  · simp [hlt]

include hn hi in
/-- Executable comparison decides the transferred non-strict order. -/
theorem Context.compare_le_iff (context : Context E Ctx coeffSign parent)
    (a b : Element context) :
    a.compare b ≠ .gt ↔
      (context.quotientEquiv f hz h1 ha hs hm hnat hsign hn hi) (Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) a) ≤ (context.quotientEquiv f hz h1 ha hs hm hnat hsign hn hi) (Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) b) :=
  Element.compare_ne_gt f hz h1 ha hs hm hnat hsign hn hi a b

include hn hi in
/-- Executable comparison decides the transferred strict order. -/
theorem Context.compare_lt_iff (context : Context E Ctx coeffSign parent)
    (a b : Element context) :
    a.compare b = .lt ↔
      (context.quotientEquiv f hz h1 ha hs hm hnat hsign hn hi) (Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) a) < (context.quotientEquiv f hz h1 ha hs hm hnat hsign hn hi) (Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) b) :=
  Element.compare_eq_lt f hz h1 ha hs hm hnat hsign hn hi a b

/-- Executable equality decides equality of semantic classes. -/
theorem Context.equal_iff (context : Context E Ctx coeffSign parent)
    (a b : Element context) :
    a.equal b = true ↔ Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) a = Quotient.mk (context.setoid f hz h1 ha hs hm hnat hsign hn hi) b :=
  ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

section Quotient

variable (context : Context E Ctx coeffSign parent)
include f hz h1 ha hs hm hnat hsign hn hi

local notation "S" => Context.setoid f hz h1 ha hs hm hnat hsign hn hi context
local notation "Q" => Quotient (Context.setoid f hz h1 ha hs hm hnat hsign hn hi context)
local notation "V" => Element.toValue f hz h1 ha hs hm hnat hsign hn hi

/-- Related representatives have equal values. -/
theorem Context.value_eq {a b : Element context} (h : a.equal b = true) : V a = V b :=
  (Element.toValue_equal f hz h1 ha hs hm hnat hsign hn hi a b).mpr h

/-- Representatives with equal values have equal classes. -/
theorem Context.class_eq {a b : Element context} (h : V a = V b) :
    Quotient.mk S a = Quotient.mk S b :=
  Quotient.sound ((Element.toValue_equal f hz h1 ha hs hm hnat hsign hn hi a b).mp h)

/-- The executable comparison respects the semantic relation. -/
theorem Context.compare_congr {a b a' b' : Element context} (h : a.equal a' = true)
    (h' : b.equal b' = true) : a.compare b = a'.compare b' := by
  rw [Element.compare_spec f hz h1 ha hs hm hnat hsign hn hi,
    Element.compare_spec f hz h1 ha hs hm hnat hsign hn hi,
    (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi a a').mp h,
    (Element.equal_spec f hz h1 ha hs hm hnat hsign hn hi b b').mp h']

/-- The packed sum of representatives, on classes. -/
@[expose] def Context.quotientAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (a + b)) fun a b a' b' h h' =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_add, Element.toValue_add,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h'])

/-- The packed difference of representatives, on classes. -/
@[expose] def Context.quotientSub : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (a - b)) fun a b a' b' h h' =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_sub, Element.toValue_sub,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h'])

/-- The packed product of representatives, on classes. -/
@[expose] def Context.quotientMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (a * b)) fun a b a' b' h h' =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_mul, Element.toValue_mul,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h'])

/-- The packed quotient of representatives, on classes. -/
@[expose] def Context.quotientDiv : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk S (a / b)) fun a b a' b' h h' =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_div, Element.toValue_div,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h'])

/-- The packed negation of a representative, on classes. -/
@[expose] def Context.quotientNeg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk S (-a)) fun a a' h =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_neg, Element.toValue_neg,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h])

/-- The packed total inverse of a representative, on classes. -/
@[expose] def Context.quotientInv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk S a⁻¹) fun a a' h =>
    context.class_eq f hz h1 ha hs hm hnat hsign hn hi (by
      rw [Element.toValue_inv, Element.toValue_inv,
        context.value_eq f hz h1 ha hs hm hnat hsign hn hi h])

/-- The executable comparison of representatives, on classes. -/
@[expose] def Context.quotientCompare : Q → Q → Ordering :=
  Quotient.lift₂ Element.compare fun _ _ _ _ h h' =>
    context.compare_congr f hz h1 ha hs hm hnat hsign hn hi h h'

/-- The executable decision of `a.compare b ≠ .gt`, on classes. -/
@[expose] def Context.decideLE (x y : Q) :
    Decidable (context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi x y ≠ .gt) :=
  inferInstance

/-- The executable decision of `a.compare b = .lt`, on classes. -/
@[expose] def Context.decideLT (x y : Q) :
    Decidable (context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi x y = .lt) :=
  inferInstance

/-- The executable equality test of representatives, on classes. -/
@[expose] def Context.decideEq : DecidableEq Q :=
  fun x y => Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (a.equal b = true) (context.equal_iff f hz h1 ha hs hm hnat hsign hn hi a b)

/-- Integer casts of representatives, through the packed natural cast and negation. -/
@[expose] def Context.quotientIntCast : ℤ → Q
  | .ofNat n => Quotient.mk S (n : Element context)
  | .negSucc n => Quotient.mk S (-((n + 1 : Nat) : Element context))

/-- Natural powers by repeated packed multiplication. -/
@[expose] def Context.quotientNpow (n : ℕ) (x : Q) : Q :=
  @npowRec Q ⟨Quotient.mk S 1⟩ ⟨context.quotientMul f hz h1 ha hs hm hnat hsign hn hi⟩ n x

/-- Integer powers through packed inversion of natural powers. -/
@[expose] def Context.quotientZpow (n : ℤ) (x : Q) : Q :=
  @zpowRec Q ⟨Quotient.mk S 1⟩ ⟨context.quotientMul f hz h1 ha hs hm hnat hsign hn hi⟩
    ⟨context.quotientInv f hz h1 ha hs hm hnat hsign hn hi⟩
    (context.quotientNpow f hz h1 ha hs hm hnat hsign hn hi) n x

/-- Evaluation is injective on classes. -/
theorem Context.quotientMap_injective :
    Function.Injective (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi) := by
  intro x y hxy
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  exact context.class_eq f hz h1 ha hs hm hnat hsign hn hi hxy

/-- The field laws of the classes, transported from evaluation along the lifted
operations. `Context.quotientField` restates its data computably. -/
@[instance_reducible, expose] noncomputable def Context.quotientTransport : Field Q :=
  letI : Add Q := ⟨context.quotientAdd f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Sub Q := ⟨context.quotientSub f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Mul Q := ⟨context.quotientMul f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Div Q := ⟨context.quotientDiv f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Neg Q := ⟨context.quotientNeg f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Inv Q := ⟨context.quotientInv f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : Zero Q := ⟨Quotient.mk S 0⟩
  letI : One Q := ⟨Quotient.mk S 1⟩
  letI : NatCast Q := ⟨fun n => Quotient.mk S (n : Element context)⟩
  letI : IntCast Q := ⟨context.quotientIntCast f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : NNRatCast Q := ⟨fun q => (q.num : Q) / (q.den : Q)⟩
  letI : RatCast Q := ⟨fun q => (q.num : Q) / (q.den : Q)⟩
  letI : SMul ℕ Q := ⟨fun n x => (n : Q) * x⟩
  letI : SMul ℤ Q := ⟨fun n x => (n : Q) * x⟩
  letI : SMul ℚ≥0 Q := ⟨fun q x => (q : Q) * x⟩
  letI : SMul ℚ Q := ⟨fun q x => (q : Q) * x⟩
  letI : Pow Q ℕ := ⟨fun x n => context.quotientNpow f hz h1 ha hs hm hnat hsign hn hi n x⟩
  letI : Pow Q ℤ := ⟨fun x n => context.quotientZpow f hz h1 ha hs hm hnat hsign hn hi n x⟩
  have value (a : Element context) :
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (Quotient.mk S a) = V a := rfl
  have zero : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi 0 = 0 :=
    Element.toValue_zero f hz h1 ha hs hm hnat hsign hn hi
  have one : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi 1 = 1 :=
    Element.toValue_one f hz h1 ha hs hm hnat hsign hn hi
  have add (x y : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (x + y) =
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x +
        context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_add f hz h1 ha hs hm hnat hsign hn hi a b
  have sub (x y : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (x - y) =
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x -
        context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_sub f hz h1 ha hs hm hnat hsign hn hi a b
  have mul (x y : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (x * y) =
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x *
        context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_mul f hz h1 ha hs hm hnat hsign hn hi a b
  have div (x y : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (x / y) =
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x /
        context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_div f hz h1 ha hs hm hnat hsign hn hi a b
  have neg (x : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi (-x) =
      -context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x := by
    induction x using Quotient.inductionOn with | _ a =>
    exact Element.toValue_neg f hz h1 ha hs hm hnat hsign hn hi a
  have inv (x : Q) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x⁻¹ =
      (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x)⁻¹ := by
    induction x using Quotient.inductionOn with | _ a =>
    exact Element.toValue_inv f hz h1 ha hs hm hnat hsign hn hi a
  have nat (n : ℕ) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi n = n :=
    Element.toValue_nat f hz h1 ha hs hm hnat hsign hn hi n
  have int (n : ℤ) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi n = n := by
    cases n with
    | ofNat n =>
      exact (Element.toValue_nat f hz h1 ha hs hm hnat hsign hn hi n).trans
        (by rw [Int.ofNat_eq_natCast, Int.cast_natCast])
    | negSucc n =>
      exact (Element.toValue_neg f hz h1 ha hs hm hnat hsign hn hi _).trans
        (by rw [Element.toValue_nat, Int.cast_negSucc])
  have npow (x : Q) (m : ℕ) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi
      (npowRec m x) = context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x ^ m := by
    induction m with
    | zero => rw [npowRec, pow_zero]; exact one
    | succ m ih => exact (mul _ x).trans (by rw [ih, pow_succ])
  have zpow (x : Q) (n : ℤ) : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi
      (zpowRec npowRec n x) = context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x ^ n := by
    cases n with
    | ofNat m => exact (npow x m).trans (by rw [Int.ofNat_eq_natCast, zpow_natCast])
    | negSucc m => exact (inv _).trans (by rw [npow, zpow_negSucc])
  Function.Injective.field (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi)
    (context.quotientMap_injective f hz h1 ha hs hm hnat hsign hn hi)
    zero one add mul neg sub inv div
    (fun n x => (mul (n : Q) x).trans (by rw [nat, nsmul_eq_mul]))
    (fun n x => (mul (n : Q) x).trans (by rw [int, zsmul_eq_mul]))
    (fun q x => (mul ((q.num : Q) / (q.den : Q)) x).trans
      (by rw [div, nat, nat, NNRat.smul_def, NNRat.cast_def]))
    (fun q x => (mul ((q.num : Q) / (q.den : Q)) x).trans
      (by rw [div, int, nat, Rat.smul_def, Rat.cast_def]))
    npow zpow
    nat int
    (fun q => (div _ _).trans (by rw [nat, nat, NNRat.cast_def]))
    (fun q => (div _ _).trans (by rw [int, nat, Rat.cast_def]))

local notation "qT" => context.quotientTransport f hz h1 ha hs hm hnat hsign hn hi
local notation "qmul" => context.quotientMul f hz h1 ha hs hm hnat hsign hn hi
local notation "qdiv" => context.quotientDiv f hz h1 ha hs hm hnat hsign hn hi
local notation "qint" => context.quotientIntCast f hz h1 ha hs hm hnat hsign hn hi

/-- The field of classes of stored representatives. Every operation is the class
of the packed operation on representatives: casts are packed casts and packed
quotients, scalar actions multiply by casts, and powers repeat packed
multiplication and inversion. The laws come from evaluation, which is injective
on classes. -/
@[instance_reducible, expose] def Context.quotientField : Field Q where
  add := context.quotientAdd f hz h1 ha hs hm hnat hsign hn hi
  add_assoc := (qT).add_assoc
  zero := Quotient.mk S 0
  zero_add := (qT).zero_add
  add_zero := (qT).add_zero
  nsmul n x := qmul (Quotient.mk S (n : Element context)) x
  nsmul_zero := (qT).nsmul_zero
  nsmul_succ := (qT).nsmul_succ
  add_comm := (qT).add_comm
  mul := qmul
  mul_assoc := (qT).mul_assoc
  one := Quotient.mk S 1
  one_mul := (qT).one_mul
  mul_one := (qT).mul_one
  npow := context.quotientNpow f hz h1 ha hs hm hnat hsign hn hi
  npow_zero := (qT).npow_zero
  npow_succ := (qT).npow_succ
  zero_mul := (qT).zero_mul
  mul_zero := (qT).mul_zero
  left_distrib := (qT).left_distrib
  right_distrib := (qT).right_distrib
  natCast n := Quotient.mk S (n : Element context)
  natCast_zero := (qT).natCast_zero
  natCast_succ := (qT).natCast_succ
  neg := context.quotientNeg f hz h1 ha hs hm hnat hsign hn hi
  sub := context.quotientSub f hz h1 ha hs hm hnat hsign hn hi
  zsmul n x := qmul (qint n) x
  sub_eq_add_neg := (qT).sub_eq_add_neg
  zsmul_zero' := (qT).zsmul_zero'
  zsmul_succ' := (qT).zsmul_succ'
  zsmul_neg' := (qT).zsmul_neg'
  neg_add_cancel := (qT).neg_add_cancel
  intCast := qint
  intCast_ofNat := (qT).intCast_ofNat
  intCast_negSucc := (qT).intCast_negSucc
  mul_comm := (qT).mul_comm
  inv := context.quotientInv f hz h1 ha hs hm hnat hsign hn hi
  div := qdiv
  zpow := context.quotientZpow f hz h1 ha hs hm hnat hsign hn hi
  div_eq_mul_inv := (qT).div_eq_mul_inv
  zpow_zero' := (qT).zpow_zero'
  zpow_succ' := (qT).zpow_succ'
  zpow_neg' := (qT).zpow_neg'
  exists_pair_ne := (qT).exists_pair_ne
  nnratCast q := qdiv (Quotient.mk S (q.num : Element context))
    (Quotient.mk S (q.den : Element context))
  ratCast q := qdiv (qint q.num)
    (Quotient.mk S (q.den : Element context))
  mul_inv_cancel := (qT).mul_inv_cancel
  inv_zero := (qT).inv_zero
  nnratCast_def := (qT).nnratCast_def
  nnqsmul q x := qmul (qdiv
    (Quotient.mk S (q.num : Element context)) (Quotient.mk S (q.den : Element context))) x
  nnqsmul_def := (qT).nnqsmul_def
  ratCast_def := (qT).ratCast_def
  qsmul q x := qmul (qdiv (qint q.num)
    (Quotient.mk S (q.den : Element context))) x
  qsmul_def := (qT).qsmul_def

/-- The executable comparison of representatives is the comparison of their values. -/
theorem Context.compare_value (a b : Element context) : a.compare b = compare (V a) (V b) := by
  have heq : V a = V b ↔
      a.denote f hz h1 ha hs hm hnat hsign = b.denote f hz h1 ha hs hm hnat hsign := Subtype.ext_iff
  have hlt : V a < V b ↔
      a.denote f hz h1 ha hs hm hnat hsign < b.denote f hz h1 ha hs hm hnat hsign := Iff.rfl
  rw [Element.compare_spec f hz h1 ha hs hm hnat hsign hn hi,
    LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq]
  simp only [heq, hlt]

/-- The linear order of classes, decided by the executable comparison of
representatives: `≤` is `compare ≠ .gt` and `<` is `compare = .lt`, and `min`
and `max` choose by that decision. The laws come from evaluation. -/
@[instance_reducible, expose] noncomputable def Context.quotientOrderTransport : LinearOrder Q :=
  letI : LE Q := ⟨fun x y => context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi x y ≠ .gt⟩
  letI : LT Q := ⟨fun x y => context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi x y = .lt⟩
  letI : Ord Q := ⟨context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi⟩
  letI : DecidableLE Q := context.decideLE f hz h1 ha hs hm hnat hsign hn hi
  letI : DecidableLT Q := context.decideLT f hz h1 ha hs hm hnat hsign hn hi
  letI : DecidableEq Q := context.decideEq f hz h1 ha hs hm hnat hsign hn hi
  letI : Min Q := ⟨fun x y => if x ≤ y then x else y⟩
  letI : Max Q := ⟨fun x y => if x ≤ y then y else x⟩
  have cmp (x y : Q) : compare (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x)
      (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y) = compare x y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact (context.compare_value f hz h1 ha hs hm hnat hsign hn hi a b).symm
  have le {x y : Q} : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x ≤
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y ↔ x ≤ y := by
    rw [← not_lt, ← compare_gt_iff_gt, cmp]
    exact Iff.rfl
  have lt {x y : Q} : context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x <
      context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y ↔ x < y := by
    rw [← compare_lt_iff_lt, cmp]
    exact Iff.rfl
  Function.Injective.linearOrder (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi)
    (context.quotientMap_injective f hz h1 ha hs hm hnat hsign hn hi) le lt
    (fun x y => by
      by_cases h : x ≤ y
      · exact (congrArg _ (ite_eq_left h)).trans (min_eq_left (le.mpr h)).symm
      · exact (congrArg _ (ite_eq_right h)).trans
          (min_eq_right (le_of_lt (lt_of_not_ge (mt le.mp h)))).symm)
    (fun x y => by
      by_cases h : x ≤ y
      · exact (congrArg _ (ite_eq_left h)).trans (max_eq_right (le.mpr h)).symm
      · exact (congrArg _ (ite_eq_right h)).trans
          (max_eq_left (le_of_lt (lt_of_not_ge (mt le.mp h)))).symm)
    cmp

local notation "qOT" => context.quotientOrderTransport f hz h1 ha hs hm hnat hsign hn hi
local notation "qcmp" => context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi
local notation "qdecLE" => context.decideLE f hz h1 ha hs hm hnat hsign hn hi

/-- The linear order of classes, decided by the executable comparison of
representatives: `≤` is `compare ≠ .gt` and `<` is `compare = .lt`, and `min`
and `max` choose by that decision. The laws come from evaluation. -/
@[instance_reducible, expose] def Context.quotientOrder : LinearOrder Q where
  le x y := qcmp x y ≠ .gt
  lt x y := qcmp x y = .lt
  le_refl := (qOT).le_refl
  le_trans := (qOT).le_trans
  lt_iff_le_not_ge := (qOT).lt_iff_le_not_ge
  le_antisymm := (qOT).le_antisymm
  min x y := @ite _ (qcmp x y ≠ .gt) (qdecLE x y) x y
  max x y := @ite _ (qcmp x y ≠ .gt) (qdecLE x y) y x
  compare := qcmp
  le_total := (qOT).le_total
  toDecidableLE := qdecLE
  toDecidableEq := context.decideEq f hz h1 ha hs hm hnat hsign hn hi
  toDecidableLT := context.decideLT f hz h1 ha hs hm hnat hsign hn hi
  min_def := (qOT).min_def
  max_def := (qOT).max_def
  compare_eq_compareOfLessAndEq := (qOT).compare_eq_compareOfLessAndEq

/-- With the quotient field and order, the classes form a strictly ordered field. -/
theorem Context.quotientOrdered :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    letI := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
    IsStrictOrderedRing Q := by
  let := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
  let := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
  have cmp (x y : Q) : compare (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi x)
      (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi y) = compare x y := by
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact (context.compare_value f hz h1 ha hs hm hnat hsign hn hi a b).symm
  apply Function.Injective.isStrictOrderedRing
    (context.quotientMap f hz h1 ha hs hm hnat hsign hn hi)
  · exact Element.toValue_zero f hz h1 ha hs hm hnat hsign hn hi
  · exact Element.toValue_one f hz h1 ha hs hm hnat hsign hn hi
  · intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_add f hz h1 ha hs hm hnat hsign hn hi a b
  · intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact Element.toValue_mul f hz h1 ha hs hm hnat hsign hn hi a b
  · intro x y
    rw [← not_lt, ← compare_gt_iff_gt, cmp, compare_gt_iff_gt, not_lt]
  · intro x y
    rw [← compare_lt_iff_lt, cmp, compare_lt_iff_lt]

/-! Every quotient operation is, definitionally, the class of the packed operation. -/

/-- Quotient addition is, by definition, the class of the executable addition of
representatives. -/
theorem Context.quotient_add (a b : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (a + b) = Quotient.mk S a + Quotient.mk S b := rfl

/-- Quotient subtraction is, by definition, the class of the executable subtraction of
representatives. -/
theorem Context.quotient_sub (a b : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (a - b) = Quotient.mk S a - Quotient.mk S b := rfl

/-- Quotient multiplication is, by definition, the class of the executable multiplication of
representatives. -/
theorem Context.quotient_mul (a b : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (a * b) = Quotient.mk S a * Quotient.mk S b := rfl

/-- Quotient division is, by definition, the class of the executable division of
representatives. -/
theorem Context.quotient_div (a b : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (a / b) = Quotient.mk S a / Quotient.mk S b := rfl

/-- Quotient negation is, by definition, the class of the executable negation of
representatives. -/
theorem Context.quotient_neg (a : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (-a) = -Quotient.mk S a := rfl

/-- Quotient inversion is, by definition, the class of the executable inversion of
representatives. -/
theorem Context.quotient_inv (a : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S a⁻¹ = (Quotient.mk S a)⁻¹ := rfl

/-- The zero of the quotient field is, by definition, the class of the executable zero. -/
theorem Context.quotient_zero :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (0 : Element context) = 0 := rfl

/-- The one of the quotient field is, by definition, the class of the executable one. -/
theorem Context.quotient_one :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (1 : Element context) = 1 := rfl

/-- The natural-number cast in the quotient field is the class of the executable cast. -/
theorem Context.quotient_nat (n : Nat) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Quotient.mk S (n : Element context) = n := rfl

/-- Quotient `compare` is the executable comparison of representatives. -/
theorem Context.quotient_compare_mk (a b : Element context) :
    (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).compare
        (Quotient.mk S a) (Quotient.mk S b) = a.compare b := rfl

/-- The order's `≤` is `compare ≠ .gt` on representatives, decided by it. -/
theorem Context.quotient_le (a b : Element context) :
    letI := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
    (Quotient.mk S a ≤ Quotient.mk S b) = (a.compare b ≠ .gt) := rfl

/-- The order's `<` is `compare = .lt` on representatives. -/
theorem Context.quotient_lt (a b : Element context) :
    letI := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
    (Quotient.mk S a < Quotient.mk S b) = (a.compare b = .lt) := rfl

/-- Quotient order decisions are the executable comparison of representatives. -/
theorem Context.quotient_decidableLT (a b : Element context) :
    (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableLT
        (Quotient.mk S a) (Quotient.mk S b) = inferInstanceAs (Decidable (a.compare b = .lt)) :=
  rfl

/-- Quotient non-strict order decisions are the executable comparison of representatives. -/
theorem Context.quotient_decidableLE (a b : Element context) :
    (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableLE
        (Quotient.mk S a) (Quotient.mk S b) = inferInstanceAs (Decidable (a.compare b ≠ .gt)) :=
  rfl

/-- Quotient equality decisions are the executable equality of representatives. -/
theorem Context.quotient_decidableEq (a b : Element context) :
    (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableEq
        (Quotient.mk S a) (Quotient.mk S b) =
      decidable_of_iff (a.equal b = true) (context.equal_iff f hz h1 ha hs hm hnat hsign hn hi a b) :=
  rfl

/-- Evaluation of classes is a ring homomorphism onto the selected values. -/
noncomputable def Context.quotientHom :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    Q →+* context.field f hz h1 ha hs hm hnat hsign hn hi :=
  letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
  { toFun := context.quotientMap f hz h1 ha hs hm hnat hsign hn hi
    map_one' := Element.toValue_one f hz h1 ha hs hm hnat hsign hn hi
    map_zero' := Element.toValue_zero f hz h1 ha hs hm hnat hsign hn hi
    map_add' := fun x y => by
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      exact Element.toValue_add f hz h1 ha hs hm hnat hsign hn hi a b
    map_mul' := fun x y => by
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      exact Element.toValue_mul f hz h1 ha hs hm hnat hsign hn hi a b }

/-- Evaluation of classes is strictly monotone for the quotient order. -/
theorem Context.quotientHom_strictMono :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    letI := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
    StrictMono (context.quotientHom f hz h1 ha hs hm hnat hsign hn hi) := by
  let := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
  intro x y h
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  rw [← compare_lt_iff_lt]
  exact (context.compare_value f hz h1 ha hs hm hnat hsign hn hi a b).symm.trans h

/-- The dictionaries are exactly the lifted operations and decisions. -/
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toAdd =
    ⟨context.quotientAdd f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toMul =
    ⟨context.quotientMul f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toNeg =
    ⟨context.quotientNeg f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toSub =
    ⟨context.quotientSub f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toInv =
    ⟨context.quotientInv f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientField f hz h1 ha hs hm hnat hsign hn hi).toDiv =
    ⟨context.quotientDiv f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toOrd =
    ⟨context.quotientCompare f hz h1 ha hs hm hnat hsign hn hi⟩ := rfl
example : (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableLE =
    context.decideLE f hz h1 ha hs hm hnat hsign hn hi := rfl
example : (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableLT =
    context.decideLT f hz h1 ha hs hm hnat hsign hn hi := rfl
example : (context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi).toDecidableEq =
    context.decideEq f hz h1 ha hs hm hnat hsign hn hi := rfl

/-- Executable comparison agrees with the quotient order. -/
theorem Context.quotient_compare (a b : Element context) :
    letI := context.quotientField f hz h1 ha hs hm hnat hsign hn hi
    letI := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
    a.compare b =
      if Quotient.mk S a < Quotient.mk S b then .lt
      else if Quotient.mk S a = Quotient.mk S b then .eq else .gt := by
  let := context.quotientOrder f hz h1 ha hs hm hnat hsign hn hi
  rw [← context.quotient_compare_mk f hz h1 ha hs hm hnat hsign hn hi a b,
    LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq]
  split_ifs <;> rfl

end Quotient

/-- info: 'Hex.RealClosure.Algebraic.Context.quotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Context.quotientEquiv
/-- info: 'Hex.RealClosure.Algebraic.Element.toValue_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Element.toValue_inv
/-- info: 'Hex.RealClosure.Algebraic.Context.quotientOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Context.quotientOrdered
/-- info: 'Hex.RealClosure.Algebraic.Context.quotient_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Context.quotient_inv
/-- info: 'Hex.RealClosure.Algebraic.Context.quotient_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Context.quotient_compare
/-- info: 'Hex.RealClosure.Algebraic.Context.quotientHom_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Context.quotientHom_strictMono
end Hex.RealClosure.Algebraic
