/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula.Kernel

@[expose] public section

/-! Prefix views and checked permutations of adjacent equal quantifiers. -/

namespace Hex.RealFormula

/-- Encoding commutes with an arity transport. -/
theorem kernelBody_cast {a b : Nat} (hab : a = b) (h : QF a = QF b) (p : QF a) :
    (cast h p).kernelBody = p.kernelBody := by
  subst hab; rfl

/-- Decoding at two equal arities agrees up to the transport. -/
theorem ofKernel?_cast {a b : Nat} (hab : a = b) (k : Kernel.QF) :
    (QF.ofKernel? k : Option (QF a)).map (cast (congrArg QF hab)) = QF.ofKernel? k := by
  subst hab
  cases (QF.ofKernel? k : Option (QF a)) <;> rfl

/-- A serialized prefix and a matrix whose arity includes the whole prefix. -/
structure Prenex.View (n : Nat) where
  /-- The quantifiers, outermost first. -/
  «prefix» : List Quantifier
  /-- The quantifier-free matrix over the free and bound coordinates. -/
  matrix : QF (n + prefix.length)

/-- Prepend one quantifier, confining arity transport to the list view. -/
def Prenex.View.cons (q : Quantifier) (v : Prenex.View (n + 1)) : Prenex.View n :=
  ⟨q :: v.prefix, (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using v.matrix)⟩

/-- Flatten a prefix, preserving outermost-to-innermost coordinate order. -/
def Prenex.toView : Prenex n → Prenex.View n
  | .matrix p => ⟨[], p⟩
  | .quant q p => p.toView.cons q

/-- Reconstruct structural binding from a checked prefix view. -/
def Prenex.ofPrefix : (qs : List Quantifier) → QF (n + qs.length) → Prenex n
  | [], p => .matrix p
  | q :: qs, p => .quant q (ofPrefix qs (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p))

/-- Interpret a checked prefix view as inductive syntax. -/
def Prenex.ofView (v : Prenex.View n) : Prenex n := ofPrefix v.prefix v.matrix

/-- The list view transports coordinates without changing the formula. -/
theorem Prenex.ofView_toView (p : Prenex n) : ofView p.toView = p := by
  induction p with
  | matrix p => rfl
  | quant q p ih => simpa [ofView, toView, View.cons, ofPrefix] using congrArg (quant q) ih

/-- Every well-typed prefix view is recovered by structural reconstruction. -/
theorem Prenex.toView_ofPrefix (qs : List Quantifier) (p : QF (n + qs.length)) :
    (ofPrefix qs p).toView = ⟨qs, p⟩ := by
  induction qs generalizing n with
  | nil => rfl
  | cons q qs ih =>
    simp only [ofPrefix, toView, ih]
    simp [View.cons]

/-- Only two adjacent quantifiers of the same kind may be commuted.
The remaining prefix renames the exchanged coordinates and fixes later binders. -/
def Prenex.swap? (depth : Nat) : Prenex n → Option (Prenex n)
  | .matrix _ => none
  | .quant q p => match depth with
    | 0 => match p with
      | .matrix _ => none
      | .quant r p => if q == r then
          some (.quant r (.quant q (p.rename (QF.exchange ⟨n, by omega⟩ ⟨n + 1, by omega⟩))))
          else none
    | k + 1 => return .quant q (← p.swap? k)

/-- Serialized prenex data uses the matrix's explicit total arity. -/
structure Kernel.Prenex where
  /-- The schema version; only `1` is accepted. -/
  version : Nat := 1
  /-- The number of free coordinates. -/
  freeArity : Nat
  /-- The quantifiers, outermost first. -/
  «prefix» : List Quantifier
  /-- The matrix; `Prenex.ofKernel?` accepts it only at arity `freeArity` plus the
  prefix length. -/
  matrix : Kernel.QF
  deriving DecidableEq, BEq, Repr

/-- Encode the matrix and its total arity with the ordered prefix. -/
def Prenex.toKernel (p : Prenex n) : Kernel.Prenex :=
  let v := p.toView
  ⟨1, n, v.prefix, v.matrix.toKernel⟩

/-- Check the free and total arities before interpreting the prefix. -/
def Prenex.ofKernel? (p : Kernel.Prenex) : Option (Prenex n) := do
  if p.version != 1 || p.freeArity != n then none else do
    let matrix : QF (n + p.prefix.length) ← QF.ofKernel? p.matrix
    return ofView ⟨p.prefix, matrix⟩

/-- The prefix and the encoded matrix, in one walk that carries the matrix
arity as the free arity plus the binder depth. -/
def Prenex.kernelParts : Prenex n → List Quantifier × Kernel.QF
  | .matrix p => ([], p.toKernel)
  | .quant q p => let r := p.kernelParts; (q :: r.1, r.2)

/-- `kernelParts` returns the view's prefix and encoded matrix. -/
theorem Prenex.kernelParts_eq (p : Prenex n) :
    p.kernelParts = (p.toView.prefix, p.toView.matrix.toKernel) := by
  induction p with
  | matrix p => rfl
  | @quant n q p ih =>
    simp only [kernelParts, ih, toView, View.cons, Prod.mk.injEq, true_and]
    have hlen : n + 1 + p.toView.prefix.length = n + (q :: p.toView.prefix).length := by
      simp; omega
    unfold QF.toKernel
    simp only [Kernel.QF.mk.injEq, true_and]
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp [kernelBody_cast hlen]

/-- Compiled `Prenex.toKernel`: the prefix is walked once. -/
def Prenex.toKernelFast (p : Prenex n) : Kernel.Prenex :=
  let r := p.kernelParts
  ⟨1, n, r.1, r.2⟩

/-- `Prenex.toKernel` compiles to `Prenex.toKernelFast`. -/
@[csimp] theorem Prenex.toKernel_eq_fast : @Prenex.toKernel = @Prenex.toKernelFast := by
  funext n p
  simp only [toKernel, toKernelFast, kernelParts_eq]

/-- Decode a matrix under a prefix in one walk, checking the matrix arity at
the base against the free arity plus the accumulated depth. -/
def Prenex.ofKernelParts (k : Kernel.QF) : (qs : List Quantifier) → Option (Prenex n)
  | [] => (QF.ofKernel? k).map .matrix
  | q :: qs => (ofKernelParts k qs).map (.quant q)

/-- `ofKernelParts` decodes the matrix at the total arity and rebuilds the prefix. -/
theorem Prenex.ofKernelParts_eq (k : Kernel.QF) (qs : List Quantifier) :
    (ofKernelParts k qs : Option (Prenex n)) =
      (QF.ofKernel? k : Option (QF (n + qs.length))).map (ofPrefix qs) := by
  induction qs generalizing n with
  | nil => rfl
  | cons q qs ih =>
    simp only [ofKernelParts, ih, Option.map_map]
    have hlen : n + 1 + qs.length = n + (q :: qs).length := by simp; omega
    rw [← ofKernel?_cast hlen k]
    simp only [Option.map_map]
    congr 1
    funext x
    simp [ofPrefix]

/-- Compiled `Prenex.ofKernel?`: the prefix is walked once. -/
def Prenex.ofKernelFast? (p : Kernel.Prenex) : Option (Prenex n) :=
  if p.version != 1 || p.freeArity != n then none else ofKernelParts p.matrix p.prefix

/-- `Prenex.ofKernel?` compiles to `Prenex.ofKernelFast?`. -/
@[csimp] theorem Prenex.ofKernel?_eq_fast : @Prenex.ofKernel? = @Prenex.ofKernelFast? := by
  funext n p
  unfold ofKernel? ofKernelFast?
  split
  · rfl
  · rw [ofKernelParts_eq]
    simp only [ofView]
    cases (QF.ofKernel? p.matrix : Option (QF (n + p.prefix.length))) <;> rfl

/-- The checked prenex wire format is a structural round trip. -/
theorem Prenex.ofKernel_toKernel (p : Prenex n) : ofKernel? p.toKernel = some p := by
  simp [ofKernel?, toKernel, QF.ofKernel_toKernel, ← ofView_toView p, ofView]

end Hex.RealFormula
