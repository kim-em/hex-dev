/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldSpecialize

public section

/-! Closed fixed-field arithmetic as a program of nodes whose operands are
earlier nodes. `FieldCompile` records the program while it compiles source
arithmetic, and computes each node's coordinates with `Node.step`, so the
values it quotes are those of `Program.run`. The guards bound every computed
value (`Limits.bits`) and the worst case of every native product or inverse
(`Limits.work`) before it runs; a single native operation is not interruptible,
so these limits are fixed. `run_eq` shows that limits at least `Program.need`,
computed from the unguarded values, let every node pass, and `value_plain`
shows that the unguarded values denote the real arithmetic of the nodes. -/

namespace Hex.RCF.RealCoefficients.FieldProgram

open Hex

/-- One closed arithmetic node. Operands are indices of earlier nodes; a leaf
is an index into the supplied leaf values. -/
inductive Node where
  | leaf (i : Nat)
  | rat (q : Rat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  | div (a b : Nat)
  | pow (a n : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- Limits on computed coordinate bits and on the worst-case bits of one native
field product or inverse. -/
structure Limits where
  /-- Maximum coordinate bit count the guards accept for node results, inverses and the
  intermediate left operands of binary powering. -/
  bits : Nat
  /-- Maximum `productBits` or `inverseBits` estimate accepted before a guarded
  multiplication or inversion. -/
  work : Nat
  deriving Repr, Inhabited

/-- The componentwise maximum of two requirements. -/
@[expose] def Limits.max (a b : Limits) : Limits := ⟨Nat.max a.bits b.bits, Nat.max a.work b.work⟩

/-- No requirement. -/
@[expose] def Limits.none : Limits := ⟨0, 0⟩

/-- `limits` covers the requirement `need`. -/
@[expose] def Limits.covers (limits need : Limits) : Prop :=
  need.bits ≤ limits.bits ∧ need.work ≤ limits.work

/-- `limits` covers `⟨bits, work⟩` exactly when both components are within `limits`. -/
@[simp] theorem Limits.covers_mk {limits : Limits} {bits work : Nat} :
    limits.covers ⟨bits, work⟩ ↔ bits ≤ limits.bits ∧ work ≤ limits.work := Iff.rfl

/-- `limits` covers the maximum of two requirements exactly when it covers each. -/
theorem Limits.covers_max {limits a b : Limits} :
    limits.covers (a.max b) ↔ limits.covers a ∧ limits.covers b := by
  simp only [covers, max, Nat.max_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- Why guarded evaluation stopped: a value over `bits`, a native operation over
`work`, or a division by the zero value of node `node`. -/
inductive Error where
  | bits (requested : Nat)
  | work (requested : Nat)
  | zero (node : Nat)
  deriving Repr, DecidableEq

variable {p : ZPoly} {root : SimpleRoot p}
local notation "E" => PolyQuot p root

/-- Decline a value above `limits.bits`. -/
@[expose] def guardBits (limits : Limits) (value : E) : Except Error Unit :=
  if PolyQuot.coordinateBits value > limits.bits then
    .error (.bits (PolyQuot.coordinateBits value))
  else pure ()

/-- Decline a native operation whose worst-case bound exceeds `limits.work`. -/
@[expose] def guardWork (limits : Limits) (requested : Nat) : Except Error Unit :=
  if requested > limits.work then .error (.work requested) else pure ()

/-- `a * b`, bounded by `PolyQuot.productBits` before it runs. -/
@[expose] def mulGuarded (limits : Limits) (a b : E) : Except Error E := do
  guardWork limits (PolyQuot.productBits a b)
  pure (a * b)

section Inverse

variable [ZPoly.CheckedIrreducible p]

/-- `b⁻¹`, bounded by `PolyQuot.inverseBits` before the extended gcd computes it, and by its
coordinates once computed. -/
@[expose] def invGuarded (limits : Limits) (b : E) : Except Error E := do
  guardWork limits (PolyQuot.inverseBits b)
  let inverse := b⁻¹
  guardBits limits inverse
  pure inverse

/-- `a * b⁻¹`. The inverse is `invGuarded`, and the product is bounded by
`PolyQuot.productBits` before it runs. -/
@[expose] def divGuarded (limits : Limits) (a b : E) : Except Error E := do
  let inverse ← invGuarded limits b
  let value ← mulGuarded limits a inverse
  guardBits limits value
  pure value

end Inverse

/-- `a ^ n` by binary powering in any monad, running `poll` at every level before
it halves the exponent, with every square and product formed by `mul`. -/
@[expose] def powBy {m : Type → Type} [Monad m] (poll : m Unit) (mul : E → E → m E) (a : E) :
    Nat → m E
  | 0 => pure 1
  | n + 1 => do
    poll
    let q ← powBy poll mul a ((n + 1) / 2)
    let q2 ← mul q q
    if (n + 1) % 2 = 0 then pure q2 else mul q2 a
termination_by n => n
decreasing_by omega

/-- One product of binary powering: its left operand is bounded by `limits.bits`, and
the product by `PolyQuot.productBits`, before it runs. -/
@[expose] def powStep (limits : Limits) (a b : E) : Except Error E := do
  guardBits limits a
  mulGuarded limits a b

/-- `a ^ n` by binary powering, bounding every square and product. -/
@[expose] def powGuarded (limits : Limits) (a : E) (n : Nat) : Except Error E :=
  powBy (pure ()) (powStep limits) a n

/-- Binary powering without guards. -/
@[expose] def powPlain (a : E) : Nat → E
  | 0 => 1
  | n + 1 =>
    let q := powPlain a ((n + 1) / 2)
    if (n + 1) % 2 = 0 then q * q else q * q * a
termination_by n => n
decreasing_by omega

/-- The limits `powGuarded` needs at the unguarded intermediate values. -/
@[expose] def powNeed (a : E) : Nat → Limits
  | 0 => .none
  | n + 1 =>
    let q := powPlain a ((n + 1) / 2)
    let q2 := q * q
    let base := (powNeed a ((n + 1) / 2)).max
      ⟨PolyQuot.coordinateBits q, PolyQuot.productBits q q⟩
    if (n + 1) % 2 = 0 then base
    else base.max ⟨PolyQuot.coordinateBits q2, PolyQuot.productBits q2 a⟩
termination_by n => n
decreasing_by omega

/-- A power with a trivial exponent or base is read off without powering. -/
@[expose] def power {α : Type} (a : E) (n : Nat) (powering : E → Nat → α) (trivial : E → α) : α :=
  if n = 0 then trivial 1 else if n = 1 then trivial a
  else if a = 0 then trivial a else if a = 1 then trivial a else powering a n

/-- The operand at an index, or zero. -/
@[expose] def get (values : Array E) (i : Nat) : E := values[i]?.getD 0

variable [ZPoly.CheckedIrreducible p]

/-- Guarded coordinates of one node at index `index`, given the leaf values and
the values of earlier nodes. Every result is bounded by `limits.bits`. -/
@[expose] def Node.step (limits : Limits) (leaves values : Array E) (index : Nat) :
    Node → Except Error E
  | node => do
    let value ← match node with
      | .leaf i => pure (get leaves i)
      | .rat q => pure (PolyQuot.ofRat q)
      | .add a b => pure (get values a + get values b)
      | .sub a b => pure (get values a - get values b)
      | .mul a b => mulGuarded limits (get values a) (get values b)
      | .neg a => pure (-get values a)
      | .div a b =>
        if get values b = 0 then .error (.zero index)
        else divGuarded limits (get values a) (get values b)
      | .pow a n => power (get values a) n (powGuarded limits) pure
    guardBits limits value
    pure value

/-- Unguarded coordinates of one node. -/
@[expose] def Node.plain (leaves values : Array E) : Node → E
  | .leaf i => get leaves i
  | .rat q => PolyQuot.ofRat q
  | .add a b => get values a + get values b
  | .sub a b => get values a - get values b
  | .mul a b => get values a * get values b
  | .neg a => -get values a
  | .div a b => get values a * (get values b)⁻¹
  | .pow a n => power (get values a) n powPlain id

/-- The limits one node needs at the unguarded values. -/
@[expose] def Node.need (leaves values : Array E) (node : Node) : Limits :=
  let result : Limits := ⟨PolyQuot.coordinateBits (node.plain leaves values), 0⟩
  match node with
  | .mul a b => result.max ⟨0, PolyQuot.productBits (get values a) (get values b)⟩
  | .div a b =>
    let inverse := (get values b)⁻¹
    result.max ((Limits.mk (PolyQuot.coordinateBits inverse)
      (PolyQuot.inverseBits (get values b))).max
      ⟨0, PolyQuot.productBits (get values a) inverse⟩)
  | .pow a n => result.max (power (get values a) n powNeed fun _ => .none)
  | _ => result

/-- Every division of the program divides by a nonzero unguarded value. -/
@[expose] def Node.nonzero (values : Array E) : Node → Prop
  | .div _ b => get values b ≠ 0
  | _ => True

/-- Guarded evaluation of a whole program, in node order. -/
@[expose] def run (limits : Limits) (leaves : Array E) (nodes : List Node) :
    Except Error (Array E) :=
  nodes.foldlM (fun values node => do
    let value ← node.step limits leaves values values.size
    pure (values.push value)) #[]

/-- Unguarded evaluation of a whole program. -/
@[expose] def plain (leaves : Array E) (nodes : List Node) : Array E :=
  nodes.foldl (fun values node => values.push (node.plain leaves values)) #[]

/-- The limits a whole program needs at its unguarded values. -/
@[expose] def need (leaves : Array E) (nodes : List Node) : Limits :=
  (nodes.foldl (fun (state : Array E × Limits) node =>
    (state.1.push (node.plain leaves state.1), state.2.max (node.need leaves state.1)))
    (#[], .none)).2

/-- Every division of the program divides by a nonzero unguarded value. -/
@[expose] def Nonzero (leaves : Array E) (nodes : List Node) : Prop :=
  ∀ k (h : k < nodes.length), nodes[k].nonzero (plain leaves (nodes.take k))

/-! # Guards accept at covering limits -/

omit [ZPoly.CheckedIrreducible p] in
/-- Binding a successful result applies the continuation to its value. -/
@[simp] theorem ok_bind {α β : Type} (a : α) (f : α → Except Error β) :
    (Except.ok a : Except Error α) >>= f = f a := rfl

omit [ZPoly.CheckedIrreducible p] in
/-- `pure` in `Except Error` is `Except.ok`. -/
@[simp] theorem pure_ok {α : Type} (a : α) : (pure a : Except Error α) = .ok a := rfl

omit [ZPoly.CheckedIrreducible p] in
/-- `guardBits` accepts a value whose coordinate bits are within `limits.bits`. -/
theorem guardBits_ok {limits : Limits} {value : E}
    (h : PolyQuot.coordinateBits value ≤ limits.bits) : guardBits limits value = .ok () := by
  simp [guardBits, Nat.not_lt.mpr h]

omit [ZPoly.CheckedIrreducible p] in
/-- `guardWork` accepts a request within `limits.work`. -/
theorem guardWork_ok {limits : Limits} {requested : Nat}
    (h : requested ≤ limits.work) : guardWork limits requested = .ok () := by
  simp [guardWork, Nat.not_lt.mpr h]

omit [ZPoly.CheckedIrreducible p] in
/-- `mulGuarded` returns `a * b` when `PolyQuot.productBits a b` is within `limits.work`. -/
theorem mulGuarded_ok {limits : Limits} {a b : E}
    (h : PolyQuot.productBits a b ≤ limits.work) : mulGuarded limits a b = .ok (a * b) := by
  simp only [mulGuarded, guardWork_ok h, ok_bind, pure_ok]

omit [ZPoly.CheckedIrreducible p] in
/-- Limits covering `powNeed a n` let `powGuarded` return the unguarded power `powPlain a n`. -/
theorem powGuarded_ok (limits : Limits) (a : E) :
    ∀ n, limits.covers (powNeed a n) → powGuarded limits a n = .ok (powPlain a n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro _; rw [powGuarded, powBy, powPlain]; rfl
    | n + 1 =>
      intro covered
      have half : (n + 1) / 2 < n + 1 := by omega
      have inner := ih _ half
      rw [powGuarded] at inner
      rw [powNeed] at covered
      rw [powGuarded, powBy, powPlain]
      by_cases even : (n + 1) % 2 = 0
      · simp only [even, ↓reduceIte, Limits.covers_max, Limits.covers_mk] at covered
        obtain ⟨previous, bits, work⟩ := covered
        rw [inner previous]
        simp only [pure_ok, ok_bind, powStep, guardBits_ok bits, mulGuarded_ok work,
          even, ↓reduceIte]
      · simp only [even, ↓reduceIte, Limits.covers_max, Limits.covers_mk] at covered
        obtain ⟨⟨previous, bits, work⟩, bits2, work2⟩ := covered
        rw [inner previous]
        simp only [pure_ok, ok_bind, powStep, guardBits_ok bits, mulGuarded_ok work,
          even, ↓reduceIte, guardBits_ok bits2, mulGuarded_ok work2]

/-- `divGuarded` returns `a * b⁻¹` when the inversion and multiplication estimates fit
`limits.work` and the inverse and quotient coordinate sizes fit `limits.bits`. -/
theorem divGuarded_ok {limits : Limits} {a b : E}
    (bits : PolyQuot.coordinateBits b⁻¹ ≤ limits.bits)
    (work : PolyQuot.inverseBits b ≤ limits.work)
    (product : PolyQuot.productBits a b⁻¹ ≤ limits.work)
    (result : PolyQuot.coordinateBits (a * b⁻¹) ≤ limits.bits) :
    divGuarded limits a b = .ok (a * b⁻¹) := by
  simp only [divGuarded, invGuarded, guardWork_ok work, ok_bind, guardBits_ok bits,
    mulGuarded_ok product, guardBits_ok result, pure_ok]

/-- Limits covering a node's need, with a nonzero divisor, let `Node.step` return the
unguarded value `Node.plain`. -/
theorem step_ok (limits : Limits) (leaves values : Array E) (index : Nat) (node : Node)
    (covered : limits.covers (node.need leaves values)) (nonzero : node.nonzero values) :
    node.step limits leaves values index = .ok (node.plain leaves values) := by
  cases node with
  | div a b =>
    simp only [Node.need, Node.plain, Limits.covers_max, Limits.covers_mk] at covered
    obtain ⟨⟨result, _⟩, ⟨bits, work⟩, _, product⟩ := covered
    have hb : ¬ get values b = 0 := nonzero
    simp only [Node.step, Node.plain, hb, ↓reduceIte, divGuarded_ok bits work product result,
      ok_bind, guardBits_ok result, pure_ok]
  | mul a b =>
    simp only [Node.need, Node.plain, Limits.covers_max, Limits.covers_mk] at covered
    obtain ⟨⟨result, _⟩, _, work⟩ := covered
    simp only [Node.step, Node.plain, mulGuarded_ok work, ok_bind, guardBits_ok result, pure_ok]
  | pow a n =>
    simp only [Node.need, Node.plain, Limits.covers_max, Limits.covers_mk] at covered
    obtain ⟨⟨result, _⟩, inner⟩ := covered
    have powered : power (get values a) n (powGuarded limits) pure =
        .ok (power (get values a) n powPlain id) := by
      unfold power at inner ⊢
      split_ifs at inner ⊢ <;> first | rfl | exact powGuarded_ok limits _ n inner
    simp only [Node.step, Node.plain, powered, ok_bind, guardBits_ok result, pure_ok]
  | _ =>
    simp only [Node.need, Node.plain, Limits.covers_mk] at covered
    obtain ⟨result, _⟩ := covered
    simp only [Node.step, Node.plain, pure_ok, ok_bind, guardBits_ok result]

/-- If `limits` covers the final requirements of the fold, it covers the starting
accumulator `acc`, since each step combines the accumulated and new
requirements by componentwise maximum. -/
private theorem covers_acc (leaves : Array E) (nodes : List Node) (values : Array E)
    (acc : Limits) (limits : Limits)
    (covered : limits.covers (nodes.foldl (fun (state : Array E × Limits) node =>
      (state.1.push (node.plain leaves state.1), state.2.max (node.need leaves state.1)))
      (values, acc)).2) : limits.covers acc := by
  induction nodes generalizing values acc with
  | nil => exact covered
  | cons node rest ih =>
    simp only [List.foldl_cons] at covered
    exact (Limits.covers_max.mp (ih _ _ covered)).1

/-- Guarded execution agrees with the plain fold when `limits` covers the final
requirements accumulated from `acc` and each division's denominator is nonzero
on its prefix: the final bound covers each step, and the denominator hypotheses
restrict to the tail. -/
private theorem run_foldlM (limits : Limits) (leaves : Array E) (nodes : List Node)
    (values : Array E) (acc : Limits)
    (covered : limits.covers (nodes.foldl (fun (state : Array E × Limits) node =>
      (state.1.push (node.plain leaves state.1), state.2.max (node.need leaves state.1)))
      (values, acc)).2)
    (nonzero : ∀ k (h : k < nodes.length), nodes[k].nonzero
      ((nodes.take k).foldl (fun values node => values.push (node.plain leaves values)) values)) :
    nodes.foldlM (fun values node => do
      let value ← node.step limits leaves values values.size
      pure (values.push value)) values =
    .ok (nodes.foldl (fun values node => values.push (node.plain leaves values)) values) := by
  induction nodes generalizing values acc with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.foldl_cons] at covered
    have here := (Limits.covers_max.mp (covers_acc leaves rest _ _ limits covered)).2
    have zero := nonzero 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.foldl_nil] at zero
    have first := step_ok limits leaves values values.size node here zero
    simp only [List.foldlM_cons, first, ok_bind, pure_ok, List.foldl_cons]
    exact ih _ _ covered fun k h => by
      have later := nonzero (k + 1) (by simpa using h)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons] using later

/-- Limits that cover the program's need, with no zero divisor, let guarded
evaluation return the unguarded values. -/
theorem run_eq (limits : Limits) (leaves : Array E) (nodes : List Node)
    (covered : limits.covers (need leaves nodes)) (nonzero : Nonzero leaves nodes) :
    run limits leaves nodes = .ok (plain leaves nodes) :=
  run_foldlM limits leaves nodes #[] .none covered nonzero

/-! # Unguarded values denote real arithmetic -/

/-- The real value at an index, or zero. -/
@[expose] def getReal (values : Array ℝ) (i : Nat) : ℝ := values[i]?.getD 0

/-- The real meaning of one node at real leaf and earlier node values. -/
@[expose] noncomputable def Node.real (leaves values : Array ℝ) : Node → ℝ
  | .leaf i => getReal leaves i
  | .rat q => (q : ℝ)
  | .add a b => getReal values a + getReal values b
  | .sub a b => getReal values a - getReal values b
  | .mul a b => getReal values a * getReal values b
  | .neg a => -getReal values a
  | .div a b => getReal values a / getReal values b
  | .pow a n => getReal values a ^ n

/-- The real meaning of a whole program. -/
@[expose] noncomputable def reals (leaves : Array ℝ) (nodes : List Node) : Array ℝ :=
  nodes.foldl (fun values node => values.push (node.real leaves values)) #[]

omit [ZPoly.CheckedIrreducible p] in
private theorem get_push (values : Array E) (v : E) (i : Nat) :
    get (values.push v) i = if i = values.size then v else get values i := by
  unfold get
  by_cases h : i = values.size
  · subst h; simp
  · simp only [h, ↓reduceIte, Array.getElem?_push]

private theorem getReal_push (values : Array ℝ) (v : ℝ) (i : Nat) :
    getReal (values.push v) i = if i = values.size then v else getReal values i := by
  unfold getReal
  by_cases h : i = values.size
  · subst h; simp
  · simp only [h, ↓reduceIte, Array.getElem?_push]

section Value

variable (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
variable (hr : rep.root.im = 0)
include hrep hr

omit [ZPoly.CheckedIrreducible p] in
/-- When `rep` represents `root` and `rep.root` is real, unguarded binary powering denotes
the real power: the value of `powPlain a n` is the `n`th power of the value of `a`. -/
theorem value_powPlain (a : E) :
    ∀ n, Field.value rep (powPlain a n) = Field.value rep a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [powPlain, Field.value_one rep hrep hr, pow_zero]
    | n + 1 =>
      have half : (n + 1) / 2 < n + 1 := by omega
      rw [powPlain]
      have split := Nat.div_add_mod (n + 1) 2
      by_cases even : (n + 1) % 2 = 0
      · simp only [even, ↓reduceIte, Field.value_mul rep hrep hr, ih _ half, ← pow_add]
        congr 1; omega
      · simp only [even, ↓reduceIte, Field.value_mul rep hrep hr, ih _ half, ← pow_add,
          ← pow_succ]
        congr 1; omega

omit [ZPoly.CheckedIrreducible p] in
/-- When `rep` represents `root` and `rep.root` is real, the value of
`power a n powPlain id` is the `n`th power of the value of `a`. -/
theorem value_power (a : E) (n : Nat) :
    Field.value rep (power a n powPlain id) = Field.value rep a ^ n := by
  unfold power
  split_ifs with zero one zeroBase oneBase
  · subst zero; simp [Field.value_one rep hrep hr]
  · subst one; simp
  · subst zeroBase
    simp only [id, Field.value_zero rep hrep hr]
    exact (zero_pow zero).symm
  · subst oneBase
    simp [Field.value_one rep hrep hr]
  · exact value_powPlain rep hrep hr a n

/-- When `rep` represents `root`, `rep.root` is real, and leaf and earlier node values
denote the given reals, the value of a node's unguarded coordinates is the node's real
meaning `Node.real`. -/
theorem value_node (leaves values : Array E) (leafReals real : Array ℝ)
    (hleaves : ∀ i, Field.value rep (get leaves i) = getReal leafReals i)
    (same : ∀ i, Field.value rep (get values i) = getReal real i) (node : Node) :
    Field.value rep (node.plain leaves values) = node.real leafReals real := by
  cases node <;>
    simp only [Node.plain, Node.real, Field.value_add rep hrep hr, Field.value_sub rep hrep hr,
      Field.value_mul rep hrep hr, Field.value_neg rep hrep hr, Field.value_inv rep hrep hr,
      FieldSpecialize.value_ofRat rep hrep hr, same, hleaves, div_eq_mul_inv]
  case pow a n => rw [value_power rep hrep hr, same]

/-- The unguarded program values denote the real program values. -/
theorem value_plain (leaves : Array E) (leafReals : Array ℝ)
    (hleaves : ∀ i, Field.value rep (get leaves i) = getReal leafReals i)
    (nodes : List Node) :
    (plain leaves nodes).size = (reals leafReals nodes).size ∧
      ∀ i, Field.value rep (get (plain leaves nodes) i) = getReal (reals leafReals nodes) i := by
  unfold plain reals
  suffices ∀ (values : Array E) (real : Array ℝ), values.size = real.size →
      (∀ i, Field.value rep (get values i) = getReal real i) →
      (nodes.foldl (fun values node => values.push (node.plain leaves values)) values).size =
        (nodes.foldl (fun values node => values.push (node.real leafReals values)) real).size ∧
      ∀ i, Field.value rep (get (nodes.foldl
          (fun values node => values.push (node.plain leaves values)) values) i) =
        getReal (nodes.foldl (fun values node => values.push (node.real leafReals values))
          real) i from
    this #[] #[] rfl (fun i => by simp [get, getReal, Field.value_zero rep hrep hr])
  induction nodes with
  | nil => intro values real size same; exact ⟨size, same⟩
  | cons node rest ih =>
    intro values real size same
    apply ih
    · simp [size]
    · intro i
      rw [get_push, getReal_push, ← size]
      split_ifs
      · exact value_node rep hrep hr leaves values leafReals real hleaves same node
      · exact same i

end Value

end Hex.RCF.RealCoefficients.FieldProgram
