/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.FinitePoint

public section

/-!
# Transporting Tarski-query certificates through packing equations

These results lift the stored identities of a `Hex.TarskiCertificate` over an algebraic
extension to transport data for its evaluation at a point, using the packing equations and the
predecessor operations actually reached (`PackingArithmetic`). `RecurrenceData`, `InitialData`,
`TerminalData` and `ProductIdentityData` list what each kind of identity of a signed remainder
sequence needs, with `lift_recurrence`, `lift_initial`, `lift_terminal` and
`lift_productIdentity`. `ChainData` and `lift_chain` treat a whole `SignedRemainderChain` with its
cached scale and leading-coefficient signs, `OrderData` and `lift_order` the comparison of
interval endpoints, and `QueryData` and `lift_query` a complete Tarski query at the point
`finitePoint` selected by the descriptor.
-/

namespace Hex.RealClosure.Algebraic.Packing
open Hex.SignDet

variable {E : Type u} {Ctx : Type v} {K : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}
variable {context : Context E Ctx coeffSign parent}
variable [Field K] [DecidableEq K]

/-- Retained original packing keys and reached predecessor arithmetic of the
literal recurrence identity. No source coefficient field laws are assumed. -/
structure RecurrenceData (entries : List (Packing context)) (read : E → K)
    (a b c : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context) : Prop where
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale left a`, and `read` respects the predecessor arithmetic of those polynomial
products. -/
  leftScale : ScalingData entries read left a
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `quotient * b`, and `read` respects the predecessor arithmetic of each. -/
  quotientProduct : ProductData entries read quotient b
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale right c`, and `read` respects the predecessor arithmetic of those polynomial
products. -/
  rightScale : ScalingData entries read right c
  /-- Packing records for the differences of coefficient representatives of `quotient * b` and
`Hex.DensePoly.scale right c`, and `read` respects the predecessor arithmetic of those polynomial
differences. -/
  remainder : DifferenceData entries read (quotient * b) (Hex.DensePoly.scale right c)
  /-- Packing records for the differences of coefficient representatives of the two sides
`Hex.DensePoly.scale left a` and `quotient * b - Hex.DensePoly.scale right c` of the recurrence, and
`read` respects the predecessor arithmetic of those polynomial differences. -/
  identity : DifferenceData entries read (Hex.DensePoly.scale left a) (quotient * b - Hex.DensePoly.scale right c)

/-- Lift the actual stored recurrence identity at one point using every
retained packing equation and its finite predecessor operations. -/
theorem lift_recurrence (entries : List (Packing context)) (read : E → K)
    (zero : read 0 = 0) (x : K) (a b c : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context)
    (equations : ∀ entry ∈ entries,
      eval read x entry.value.polynomial = eval read x entry.original)
    (data : RecurrenceData entries read a b c left quotient right) :
    Transport.Recurrence (fun a : Element context => eval read x a.polynomial)
      a b c left quotient right := by
  exact ⟨lift_scaling entries read zero x left a equations data.leftScale,
    lift_product entries read zero x quotient b equations data.quotientProduct,
    lift_scaling entries read zero x right c equations data.rightScale,
    lift_difference entries read zero x (quotient * b) (Hex.DensePoly.scale right c) equations data.remainder,
    lift_difference entries read zero x (Hex.DensePoly.scale left a) (quotient * b - Hex.DensePoly.scale right c) equations data.identity⟩

/-- Retained original packing keys and reached predecessor arithmetic of the
literal initial identity. No source coefficient field laws are assumed. -/
structure InitialData (entries : List (Packing context)) (read : E → K)
    (p f c : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context) : Prop where
  /-- Packing records for the casts and the products of coefficient representatives in the
derivative of `p`; `read` preserves the casts and respects the predecessor arithmetic of those
products. -/
  derivative : DifferentiationData entries read p
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `f * p.derivative`, and `read` respects the predecessor arithmetic of each. -/
  inputProduct : ProductData entries read f p.derivative
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale left (f * p.derivative)`, and `read` respects the predecessor arithmetic of
those polynomial products. -/
  leftScale : ScalingData entries read left (f * p.derivative)
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `quotient * p`, and `read` respects the predecessor arithmetic of each. -/
  quotientProduct : ProductData entries read quotient p
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale right c`, and `read` respects the predecessor arithmetic of those polynomial
products. -/
  rightScale : ScalingData entries read right c
  /-- Packing records for the sums of coefficient representatives of `quotient * p` and
`Hex.DensePoly.scale right c`, and `read` respects the predecessor arithmetic of those polynomial
sums. -/
  remainder : SumData entries read (quotient * p) (Hex.DensePoly.scale right c)
  /-- Packing records for the differences of coefficient representatives of the two sides
`Hex.DensePoly.scale left (f * p.derivative)` and `quotient * p + Hex.DensePoly.scale right c` of
the initial identity, and `read` respects the predecessor arithmetic of those polynomial
differences. -/
  identity : DifferenceData entries read (Hex.DensePoly.scale left (f * p.derivative)) (quotient * p + Hex.DensePoly.scale right c)

/-- Lift the actual stored initial identity at one point using every
retained packing equation and its finite predecessor operations. -/
theorem lift_initial (entries : List (Packing context)) (read : E → K)
    (zero : read 0 = 0) (x : K) (p f c : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context)
    (equations : ∀ entry ∈ entries,
      eval read x entry.value.polynomial = eval read x entry.original)
    (data : InitialData entries read p f c left quotient right) :
    Transport.Initial (fun a : Element context => eval read x a.polynomial)
      p f c left quotient right := by
  exact ⟨lift_differentiation entries read zero x p equations data.derivative,
    lift_product entries read zero x f p.derivative equations data.inputProduct,
    lift_scaling entries read zero x left (f * p.derivative) equations data.leftScale,
    lift_product entries read zero x quotient p equations data.quotientProduct,
    lift_scaling entries read zero x right c equations data.rightScale,
    lift_sum entries read zero x (quotient * p) (Hex.DensePoly.scale right c) equations data.remainder,
    lift_difference entries read zero x (Hex.DensePoly.scale left (f * p.derivative)) (quotient * p + Hex.DensePoly.scale right c) equations data.identity⟩

/-- Retained original packing keys and reached predecessor arithmetic of the
literal terminal identity. No source coefficient field laws are assumed. -/
structure TerminalData (entries : List (Packing context)) (read : E → K)
    (a b : Hex.DensePoly (Element context)) (scale : Element context)
    (quotient : Hex.DensePoly (Element context)) : Prop where
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale scale a`, and `read` respects the predecessor arithmetic of those polynomial
products. -/
  scaling : ScalingData entries read scale a
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `quotient * b`, and `read` respects the predecessor arithmetic of each. -/
  product : ProductData entries read quotient b
  /-- Packing records for the differences of coefficient representatives of the two sides
`Hex.DensePoly.scale scale a` and `quotient * b` of the terminal identity, and `read` respects the
predecessor arithmetic of those polynomial differences. -/
  identity : DifferenceData entries read (Hex.DensePoly.scale scale a) (quotient * b)

/-- Lift the actual stored terminal identity at one point using every
retained packing equation and its finite predecessor operations. -/
theorem lift_terminal (entries : List (Packing context)) (read : E → K)
    (zero : read 0 = 0) (x : K) (a b : Hex.DensePoly (Element context)) (scale : Element context)
    (quotient : Hex.DensePoly (Element context))
    (equations : ∀ entry ∈ entries,
      eval read x entry.value.polynomial = eval read x entry.original)
    (data : TerminalData entries read a b scale quotient) :
    Transport.Terminal (fun a : Element context => eval read x a.polynomial)
      a b scale quotient := by
  exact ⟨lift_scaling entries read zero x scale a equations data.scaling,
    lift_product entries read zero x quotient b equations data.product,
    lift_difference entries read zero x (Hex.DensePoly.scale scale a) (quotient * b) equations data.identity⟩

/-- Retained original packing keys and reached predecessor arithmetic of the
literal product identity. No source coefficient field laws are assumed. -/
structure ProductIdentityData (entries : List (Packing context)) (read : E → K)
    (p prev factor next : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context) : Prop where
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `prev * factor`, and `read` respects the predecessor arithmetic of each. -/
  inputProduct : ProductData entries read prev factor
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale left (prev * factor)`, and `read` respects the predecessor arithmetic of those
polynomial products. -/
  leftScale : ScalingData entries read left (prev * factor)
  /-- Packing records for the coefficient-representative products and schoolbook accumulator sums of
the product `quotient * p`, and `read` respects the predecessor arithmetic of each. -/
  quotientProduct : ProductData entries read quotient p
  /-- Packing records for the products of coefficient representatives in the scaling
`Hex.DensePoly.scale right next`, and `read` respects the predecessor arithmetic of those polynomial
products. -/
  rightScale : ScalingData entries read right next
  /-- Packing records for the sums of coefficient representatives of `quotient * p` and
`Hex.DensePoly.scale right next`, and `read` respects the predecessor arithmetic of those polynomial
sums. -/
  remainder : SumData entries read (quotient * p) (Hex.DensePoly.scale right next)
  /-- Packing records for the differences of coefficient representatives of the two sides
`Hex.DensePoly.scale left (prev * factor)` and `quotient * p + Hex.DensePoly.scale right next` of
the product identity, and `read` respects the predecessor arithmetic of those polynomial
differences. -/
  identity : DifferenceData entries read (Hex.DensePoly.scale left (prev * factor)) (quotient * p + Hex.DensePoly.scale right next)

/-- Lift the actual stored product identity at one point using every
retained packing equation and its finite predecessor operations. -/
theorem lift_productIdentity (entries : List (Packing context)) (read : E → K)
    (zero : read 0 = 0) (x : K) (p prev factor next : Hex.DensePoly (Element context))
    (left : Element context) (quotient : Hex.DensePoly (Element context)) (right : Element context)
    (equations : ∀ entry ∈ entries,
      eval read x entry.value.polynomial = eval read x entry.original)
    (data : ProductIdentityData entries read p prev factor next left quotient right) :
    Transport.ProductIdentity (fun a : Element context => eval read x a.polynomial)
      p prev factor next left quotient right := by
  exact ⟨lift_product entries read zero x prev factor equations data.inputProduct,
    lift_scaling entries read zero x left (prev * factor) equations data.leftScale,
    lift_product entries read zero x quotient p equations data.quotientProduct,
    lift_scaling entries read zero x right next equations data.rightScale,
    lift_sum entries read zero x (quotient * p) (Hex.DensePoly.scale right next) equations data.remainder,
    lift_difference entries read zero x (Hex.DensePoly.scale left (prev * factor)) (quotient * p + Hex.DensePoly.scale right next) equations data.identity⟩

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The signed chain's exact original packing keys, cached scale/leading signs
and reached predecessor operations, retaining every positional recurrence. -/
structure ChainData (entries : List (Packing context)) (records : List (ValueSign context))
    (read : E → K) (p f : Hex.DensePoly (Element context))
    (cert : Hex.SignedRemainderChain (Element context)) : Prop where
  /-- If `p` has positive size, its leading coefficient has a sign record in `records`. -/
  head : ValueSign.LeadingData records p
  /-- Every polynomial of `cert.chain` of positive size has a sign record in `records` for its
leading coefficient. -/
  rows : ∀ r ∈ cert.chain, ValueSign.LeadingData records r
  /-- `InitialData` for the initial reduction of `f * p.derivative` by `p` to the chain entry
`cert.chain.getD 1 0`, with the scales and quotient stored in `cert.initial`. -/
  initial : InitialData entries read p f (cert.chain.getD 1 0)
    cert.initial.leftScale cert.initial.quotient cert.initial.rightScale
  /-- The left scale `cert.initial.leftScale` has a sign record in `records`. -/
  initialLeft : (ValueSign.find records cert.initial.leftScale).isSome = true
  /-- The right scale `cert.initial.rightScale` has a sign record in `records`. -/
  initialRight : (ValueSign.find records cert.initial.rightScale).isSome = true
  /-- For each stored step `i`, `RecurrenceData` for the recurrence relating chain entries `i`,
`i + 1` and `i + 2` (read with `getD` and default `0`), with the scales and quotient of that step
(default `⟨0, 0, 0⟩`). -/
  recurrences : ∀ i < cert.steps.size,
    RecurrenceData entries read (cert.chain.getD i 0) (cert.chain.getD (i + 1) 0)
      (cert.chain.getD (i + 2) 0) (cert.steps.getD i ⟨0, 0, 0⟩).leftScale
      (cert.steps.getD i ⟨0, 0, 0⟩).quotient (cert.steps.getD i ⟨0, 0, 0⟩).rightScale
  /-- The left scale of each stored step has a sign record in `records`. -/
  stepLeft : ∀ i < cert.steps.size,
    (ValueSign.find records (cert.steps.getD i ⟨0, 0, 0⟩).leftScale).isSome = true
  /-- The right scale of each stored step has a sign record in `records`. -/
  stepRight : ∀ i < cert.steps.size,
    (ValueSign.find records (cert.steps.getD i ⟨0, 0, 0⟩).rightScale).isSome = true
  /-- If the chain stores a terminal pair `(scale, q)`, `TerminalData` for the terminal identity
between chain entries `size - 2` and `size - 1` (read with `getD` and default `0`). -/
  terminal : ∀ scale q, cert.terminal = some (scale, q) →
    TerminalData entries read (cert.chain.getD (cert.chain.size - 2) 0)
      (cert.chain.getD (cert.chain.size - 1) 0) scale q
  /-- If the chain stores a terminal pair `(scale, q)`, `scale` has a sign record in `records`. -/
  terminalSign : ∀ scale q, cert.terminal = some (scale, q) →
    (ValueSign.find records scale).isSome = true

/-- Assemble all signed-chain transport premises at the common selected point
from its retained packing/sign inventories and finite predecessor arithmetic.
No independently interpreted source chain or universal closed domain is used. -/
theorem lift_chain (entries : List (Packing context)) (records : List (ValueSign context))
    (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (descriptorData : Transport.Finite.DescriptorData read coeffSign
      (fun x : K => (SignType.sign x : Int)) context.root.raw context.root.evidence)
    (packingData : ∀ entry ∈ entries, Packing.Data entry read)
    (signData : ∀ record ∈ records, ValueSign.Data record read)
    (p f : Hex.DensePoly (Element context)) (cert : Hex.SignedRemainderChain (Element context))
    (data : ChainData entries records read p f cert) :
    Transport.ChainData (fun a : Element context => eval read
      (context.finitePoint read zero unit descriptorData) a.polynomial)
      Element.sign (fun x : K => (SignType.sign x : Int)) p f cert := by
  let x := context.finitePoint read zero unit descriptorData
  have equations (entry : Packing context) (member : entry ∈ entries) :
      eval read x entry.value.polynomial = eval read x entry.original :=
    (entry.atPoint read zero unit descriptorData (packingData entry member)).1
  refine ⟨ValueSign.lift_leading records p read zero unit descriptorData signData data.head,
    fun r member => ValueSign.lift_leading records r read zero unit descriptorData
      signData (data.rows r member),
    lift_initial entries read zero x p f _ _ _ _ equations data.initial,
    ValueSign.lookup_sign records _ read zero unit descriptorData signData data.initialLeft,
    ValueSign.lookup_sign records _ read zero unit descriptorData signData data.initialRight,
    fun i bound => lift_recurrence entries read zero x _ _ _ _ _ _ equations
      (data.recurrences i bound),
    fun i bound => ValueSign.lookup_sign records _ read zero unit descriptorData signData
      (data.stepLeft i bound),
    fun i bound => ValueSign.lookup_sign records _ read zero unit descriptorData signData
      (data.stepRight i bound),
    fun scale q produced => lift_terminal entries read zero x _ _ scale q equations
      (data.terminal scale q produced),
    fun scale q produced => ValueSign.lookup_sign records _ read zero unit descriptorData signData
      (data.terminalSign scale q produced)⟩

/-- Finite endpoint comparisons retain the original subtraction key and its
cached sign. Comparisons involving infinity perform no coefficient work. -/
@[expose] def OrderData (entries : List (Packing context)) (records : List (ValueSign context))
    (read : E → K) : Hex.Endpoint (Element context) → Hex.Endpoint (Element context) → Prop
  | .finite a, .finite b =>
    (Packing.find entries (a.polynomial - b.polynomial)).isSome = true ∧
      Transport.Difference read a.polynomial b.polynomial ∧
      (ValueSign.find records (a - b)).isSome = true
  | _, _ => True

/-- Lift the comparison actually reached by the interval checker at the same
point as its retained packing and sign inventories. -/
theorem lift_order (entries : List (Packing context)) (records : List (ValueSign context))
    (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (descriptorData : Transport.Finite.DescriptorData read coeffSign
      (fun x : K => (SignType.sign x : Int)) context.root.raw context.root.evidence)
    (packingData : ∀ entry ∈ entries, Packing.Data entry read)
    (signData : ∀ record ∈ records, ValueSign.Data record read)
    (a b : Hex.Endpoint (Element context)) (data : OrderData entries records read a b) :
    Transport.OrderData (fun a : Element context => eval read
      (context.finitePoint read zero unit descriptorData) a.polynomial)
      Element.sign (fun x : K => (SignType.sign x : Int)) a b := by
  cases a <;> cases b <;> try exact trivial
  rename_i a b
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp data.1
  refine ⟨eval_sub entry a b (Packing.find_native entries _ found).1 read zero _ data.2.1
    (entry.atPoint read zero unit descriptorData
      (packingData entry (find_mem entries _ found))).1,
    ValueSign.lookup_sign records (a - b) read zero unit descriptorData signData data.2.2⟩

/-- The exact data of both stored chains, interval comparison and every head
and recurrence endpoint of the complete Tarski query. -/
structure QueryData {C : Type z} (entries : List (Packing context))
    (records : List (ValueSign context)) (read : E → K)
    (p f : Hex.DensePoly (Element context)) (a b : Hex.Endpoint (Element context))
    (cert : Hex.TarskiCertificate (Element context) (Element context) C) : Prop where
  /-- `ChainData` for the squarefreeness chain `cert.squarefree`, with head `p` and multiplier
`1`. -/
  squarefree : ChainData entries records read p 1 cert.squarefree
  /-- `ChainData` for the query chain `cert.remainders`, with head `p` and multiplier `f`. -/
  remainders : ChainData entries records read p f cert.remainders
  /-- `OrderData` for the comparison of the endpoints `a` and `b`. -/
  order : OrderData entries records read a b
  /-- `Packing.EndpointData` for the sign of `p` at the endpoint `a`. -/
  lower : Packing.EndpointData entries records read p a
  /-- `Packing.EndpointData` for the sign of `p` at the endpoint `b`. -/
  upper : Packing.EndpointData entries records read p b
  /-- `Packing.EndpointData` for the sign of every polynomial of `cert.remainders.chain` at the
endpoint `a`. -/
  lowerRows : ∀ r ∈ cert.remainders.chain, Packing.EndpointData entries records read r a
  /-- `Packing.EndpointData` for the sign of every polynomial of `cert.remainders.chain` at the
endpoint `b`. -/
  upperRows : ∀ r ∈ cert.remainders.chain, Packing.EndpointData entries records read r b

/-- Assemble a complete query's finite premises from retained original keys,
cached signs and reached predecessor operations at one common selected point. -/
theorem lift_query {C : Type z} (entries : List (Packing context))
    (records : List (ValueSign context)) (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (descriptorData : Transport.Finite.DescriptorData read coeffSign
      (fun x : K => (SignType.sign x : Int)) context.root.raw context.root.evidence)
    (packingData : ∀ entry ∈ entries, Packing.Data entry read)
    (signData : ∀ record ∈ records, ValueSign.Data record read)
    (p f : Hex.DensePoly (Element context)) (a b : Hex.Endpoint (Element context))
    (cert : Hex.TarskiCertificate (Element context) (Element context) C)
    (data : QueryData entries records read p f a b cert) :
    Transport.QueryData (fun a : Element context => eval read
      (context.finitePoint read zero unit descriptorData) a.polynomial)
      Element.sign (fun x : K => (SignType.sign x : Int)) p f a b cert := by
  exact ⟨lift_chain entries records read zero unit descriptorData packingData signData
      p 1 cert.squarefree data.squarefree,
    lift_chain entries records read zero unit descriptorData packingData signData
      p f cert.remainders data.remainders,
    lift_order entries records read zero unit descriptorData packingData signData a b data.order,
    Packing.lift_endpoint entries records read zero unit descriptorData packingData signData p a data.lower,
    Packing.lift_endpoint entries records read zero unit descriptorData packingData signData p b data.upper,
    fun r member => Packing.lift_endpoint entries records read zero unit descriptorData
      packingData signData r a (data.lowerRows r member),
    fun r member => Packing.lift_endpoint entries records read zero unit descriptorData
      packingData signData r b (data.upperRows r member)⟩

end Hex.RealClosure.Algebraic.Packing

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_recurrence

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_initial

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_terminal

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_productIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_productIdentity

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_chain

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_order

/-- info: 'Hex.RealClosure.Algebraic.Packing.lift_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Packing.lift_query
