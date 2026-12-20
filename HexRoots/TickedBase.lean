/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
Ticked list and array traversals shared by the ticked twins of the root isolation driver
(`HexRoots/Ticked.lean`) and of the Float-guided seeding (`HexRoots/Seed.lean`). Each runs a
caller-supplied `tick` between elements and returns its pure counterpart's value together
with the equation identifying them.
-/

namespace Hex

namespace Ticked

variable {m : Type → Type} [Monad m]

/-- `l.map f` with `tick` before each element, accumulating into `acc`. -/
@[expose] def listMapAux {α β : Type} (tick : m Unit) (f : α → β) :
    (l : List α) → (acc : Array β) → m {r : Array β // r.toList = acc.toList ++ l.map f}
  | [], acc => pure ⟨acc, by simp⟩
  | a :: l, acc => do
    tick
    let r ← listMapAux tick f l (acc.push (f a))
    pure ⟨r.1, by simp [r.2]⟩

/-- `xs.map f` with `tick` before each element. -/
@[expose] def arrayMap {α β : Type} (tick : m Unit) (f : α → β) (xs : Array α) :
    m {r : Array β // r = xs.map f} := do
  let r ← listMapAux tick f xs.toList #[]
  pure ⟨r.1, Array.ext' (by simp [r.2])⟩

/-- `l.filter f` through its twin `g`, with `tick` before each element, accumulating into
`acc`. -/
@[expose] def listFilterAux {α : Type} (tick : m Unit) {f : α → Bool}
    (g : (a : α) → m {b : Bool // b = f a}) :
    (l : List α) → (acc : Array α) → m {r : Array α // r.toList = acc.toList ++ l.filter f}
  | [], acc => pure ⟨acc, by simp⟩
  | a :: l, acc => do
    tick
    let b ← g a
    if h : b.1 = true then do
      let r ← listFilterAux tick g l (acc.push a)
      pure ⟨r.1, by rw [b.2] at h; simp [r.2, h]⟩
    else do
      let r ← listFilterAux tick g l acc
      pure ⟨r.1, by rw [b.2] at h; simp [r.2, h]⟩

/-- `xs.filter f` through its twin `g`, with `tick` before each element. -/
@[expose] def arrayFilter {α : Type} (tick : m Unit) {f : α → Bool}
    (g : (a : α) → m {b : Bool // b = f a}) (xs : Array α) :
    m {r : Array α // r = xs.filter f} := do
  let r ← listFilterAux tick g xs.toList #[]
  pure ⟨r.1, Array.ext' (by simp [r.2])⟩

/-- `l.flatMap` of `f` through its twin `g`, accumulating into `acc`. -/
@[expose] def listFlatMapAux {α β : Type} {f : α → Array β}
    (g : (a : α) → m {b : Array β // b = f a}) :
    (l : List α) → (acc : Array β) →
      m {r : Array β // r.toList = acc.toList ++ l.flatMap fun a => (f a).toList}
  | [], acc => pure ⟨acc, by simp⟩
  | a :: l, acc => do
    let b ← g a
    let r ← listFlatMapAux g l (acc ++ b.1)
    pure ⟨r.1, by simp [r.2, b.2]⟩

/-- `xs.flatMap f` through its twin `g`. -/
@[expose] def arrayFlatMap {α β : Type} {f : α → Array β}
    (g : (a : α) → m {b : Array β // b = f a}) (xs : Array α) :
    m {r : Array β // r = xs.flatMap f} := do
  let r ← listFlatMapAux g xs.toList #[]
  pure ⟨r.1, Array.ext' (by simp [r.2])⟩

/-- `l.mapM f` in `Option` through its twin `g`, accumulating into `acc`. -/
@[expose] def listMapOptAux {α β : Type} {f : α → Option β}
    (g : (a : α) → m {b : Option β // b = f a}) :
    (l : List α) → (acc : Array β) →
      m {r : Option (Array β) // r = (l.mapM f).map fun bs => acc ++ bs.toArray}
  | [], acc => pure ⟨some acc, by simp⟩
  | a :: l, acc => do
    let b ← g a
    match h : b.1 with
    | none => pure ⟨none, by rw [b.2] at h; simp [List.mapM_cons, h]⟩
    | some y => do
      let r ← listMapOptAux g l (acc.push y)
      pure ⟨r.1, by
        rw [r.2]; rw [b.2] at h
        cases hl : List.mapM f l <;> simp [List.mapM_cons, h, hl]⟩

/-- `xs.mapM f` in `Option` through its twin `g`. -/
@[expose] def arrayMapOpt {α β : Type} {f : α → Option β}
    (g : (a : α) → m {b : Option β // b = f a}) (xs : Array α) :
    m {r : Option (Array β) // r = xs.mapM f} := do
  let r ← listMapOptAux g xs.toList #[]
  pure ⟨r.1, by
    rw [r.2, Array.mapM_eq_mapM_toList]
    cases List.mapM f xs.toList <;> simp⟩

/-- `l.any f` through its twin `g`, stopping at the first success. -/
@[expose] def listAny {α : Type} {f : α → Bool} (g : (a : α) → m {b : Bool // b = f a}) :
    (l : List α) → m {b : Bool // b = l.any f}
  | [] => pure ⟨false, rfl⟩
  | a :: l => do
    let b ← g a
    if h : b.1 = true then pure ⟨true, by rw [b.2] at h; simp [h]⟩
    else do
      let r ← listAny g l
      pure ⟨r.1, by rw [b.2] at h; simp [h, r.2]⟩

/-- `l.all f` through its twin `g`, stopping at the first `false`. -/
@[expose] def listAll {α : Type} {f : α → Bool} (g : (a : α) → m {b : Bool // b = f a}) :
    (l : List α) → m {b : Bool // b = l.all f}
  | [] => pure ⟨true, rfl⟩
  | a :: l => do
    let b ← g a
    if h : b.1 = true then do
      let r ← listAll g l
      pure ⟨r.1, by rw [b.2] at h; simp [h, r.2]⟩
    else pure ⟨false, by rw [b.2] at h; simp [h]⟩

/-- `l.map f` through its twin `g`, accumulating into `acc`. -/
@[expose] def listMapTwinAux {α β : Type} {f : α → β} (g : (a : α) → m {b : β // b = f a}) :
    (l : List α) → (acc : Array β) → m {r : Array β // r.toList = acc.toList ++ l.map f}
  | [], acc => pure ⟨acc, by simp⟩
  | a :: l, acc => do
    let b ← g a
    let r ← listMapTwinAux g l (acc.push b.1)
    pure ⟨r.1, by simp [r.2, b.2]⟩

/-- `xs.map f` through its twin `g`. -/
@[expose] def arrayMapTwin {α β : Type} {f : α → β} (g : (a : α) → m {b : β // b = f a})
    (xs : Array α) : m {r : Array β // r = xs.map f} := do
  let r ← listMapTwinAux g xs.toList #[]
  pure ⟨r.1, Array.ext' (by simp [r.2])⟩

/-- `l.foldl f b` with `tick` before each element. -/
@[expose] def listFoldl {α β : Type} (tick : m Unit) (f : β → α → β) :
    (l : List α) → (b : β) → m {r : β // r = l.foldl f b}
  | [], b => pure ⟨b, rfl⟩
  | a :: l, b => do
    tick
    let r ← listFoldl tick f l (f b a)
    pure ⟨r.1, r.2⟩


/-- `l.foldl f b` with `tick` before every `k`-th element, counting from `i`. -/
@[expose] def listFoldlEvery {α β : Type} (tick : m Unit) (k : Nat) (f : β → α → β) :
    (l : List α) → (b : β) → (i : Nat) → m {r : β // r = l.foldl f b}
  | [], b, _ => pure ⟨b, rfl⟩
  | a :: l, b, i => do
    if i % k = 0 then tick
    let r ← listFoldlEvery tick k f l (f b a) (i + 1)
    pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `l.foldl f b` through a twin `g` of each step. -/
@[expose] def listFoldlTwin {α β : Type} {f : β → α → β}
    (g : (b : β) → (a : α) → m {r : β // r = f b a}) :
    (l : List α) → (b : β) → m {r : β // r = l.foldl f b}
  | [], b => pure ⟨b, rfl⟩
  | a :: l, b => do
    let x ← g b a
    let r ← listFoldlTwin g l x.1
    pure ⟨r.1, by rw [r.2, x.2]; rfl⟩

end Ticked

end Hex
