/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.PairsDigits

@[expose] public section

/-! Kernel S-pair checking on packed monomials.

`checkPairs` decides each quotient identity with the list operations of
`Hex.MvPoly.Kernel`, whose monomials are exponent lists compared and added
coordinate by coordinate. Under kernel reduction every such comparison walks
the list. `Packed.checkPairs` stores each exponent vector `e` of a pair check
as the single natural number `pack B e = ∑ eᵢ · B^(n-1-i)`, the base-`B` number
with digits `e`, where `B` exceeds every exponent formed by the check. The
kernel then compares and multiplies monomials by at most two `Nat.blt` and one
`Nat.add` on GMP numbers.

On exponent vectors of one length with every entry below `B`, `pack B` is
injective and orders vectors lexicographically (`cmp_pack`), and it is additive
on vectors of one length whatever their entries (`pack_addExp`). Every packed
operation is the list operation with `pack B` applied to its exponents, so the
packed identity is the list identity term by term (`identity_eq`), and
`checkPairs_eq` states that `Packed.checkPairs` is `Certificate.checkPairs`. -/

namespace Hex.Groebner.Certificate.Packed

open Hex.MvPoly.Kernel

universe u
variable {κ : Type u}

/-- A term with a packed monomial. -/
abbrev Term (κ : Type u) := Nat × κ

/-- A term list with packed monomials. -/
abbrev Poly (κ : Type u) := List (Term κ)

/-- The base-`B` number whose digits, most significant first, are `e`. -/
def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x * B ^ xs.length + pack B xs

/-- Pack every monomial of a term list. -/
def packPoly (B : Nat) (p : PolyList κ) : Poly κ :=
  p.map fun t => (pack B t.1, t.2)

@[simp] theorem packPoly_nil (B : Nat) : packPoly B ([] : PolyList κ) = [] := rfl

@[simp] theorem packPoly_cons (B : Nat) (t : List Nat × κ) (p : PolyList κ) :
    packPoly B (t :: p) = (pack B t.1, t.2) :: packPoly B p := rfl

@[simp] theorem length_packPoly (B : Nat) (p : PolyList κ) : (packPoly B p).length = p.length := by
  simp [packPoly]

/-- Comparison of packed monomials, by `Nat.blt` alone. -/
def cmp (a b : Nat) : Ordering :=
  if Nat.blt a b then .lt else if Nat.blt b a then .gt else .eq

/-! # Operations, mirroring `Hex.MvPoly.Kernel` -/

section Operations
variable [Zero κ] [Add κ] [DecidableEq κ]

/-- `Hex.MvPoly.Kernel.insert` on packed monomials. -/
def insert (t : Term κ) : Poly κ → Poly κ
  | [] => if t.2 = 0 then [] else [t]
  | u :: us =>
      match cmp t.1 u.1 with
      | .gt => if t.2 = 0 then u :: us else t :: u :: us
      | .eq =>
          let c := t.2 + u.2
          if c = 0 then us else (u.1, c) :: us
      | .lt => u :: insert t us

/-- `Hex.MvPoly.Kernel.insertSum` on packed monomials. -/
def insertSum : Poly κ → Poly κ → Poly κ
  | [], q => q
  | t :: ts, q => insert t (insertSum ts q)

/-- `Hex.MvPoly.Kernel.merge` on packed monomials. -/
def merge : Nat → Poly κ → Poly κ → Poly κ
  | _, [], q => q
  | _, p, [] => p
  | 0, p, q => insertSum p q
  | fuel + 1, t :: ts, u :: us =>
      match cmp t.1 u.1 with
      | .gt => t :: merge fuel ts (u :: us)
      | .lt => u :: merge fuel (t :: ts) us
      | .eq =>
          let c := t.2 + u.2
          if c = 0 then merge fuel ts us
          else (t.1, c) :: merge fuel ts us

/-- `Hex.MvPoly.Kernel.add` on packed monomials. -/
def add (p q : Poly κ) : Poly κ :=
  merge (Nat.add p.length q.length) p q

/-- `Hex.MvPoly.Kernel.mapCoeffs` on packed monomials. -/
def mapCoeffs (f : κ → κ) : Poly κ → Poly κ
  | [] => []
  | t :: ts =>
      let c := f t.2
      if c = 0 then mapCoeffs f ts else (t.1, c) :: mapCoeffs f ts

/-- `Hex.MvPoly.Kernel.sumRows` on packed monomials. -/
def sumRows : List (Poly κ) → Poly κ
  | [] => []
  | p :: ps => add p (sumRows ps)

/-- `Hex.MvPoly.Kernel.mergeRound` on packed monomials. -/
def mergeRound : List (Poly κ) → List (Poly κ)
  | [] => []
  | [p] => [p]
  | p :: q :: ps => add p q :: mergeRound ps

/-- `Hex.MvPoly.Kernel.mergeRows` on packed monomials. -/
def mergeRows : Nat → List (Poly κ) → Poly κ
  | _, [] => []
  | _, [p] => p
  | 0, ps => sumRows ps
  | fuel + 1, ps => mergeRows fuel (mergeRound ps)

variable [Mul κ]

/-- `Hex.MvPoly.Kernel.mulTerm` on packed monomials: a monomial product is a sum. -/
def mulTerm (t : Term κ) : Poly κ → Poly κ
  | [] => []
  | u :: us => insert (t.1 + u.1, t.2 * u.2) (mulTerm t us)

/-- `Hex.MvPoly.Kernel.mul` on packed monomials. -/
def mul (p q : Poly κ) : Poly κ :=
  mergeRows p.length (p.map fun t => mulTerm t q)

end Operations

/-- `Hex.MvPoly.Kernel.beq` on packed monomials. -/
def beq [DecidableEq κ] : Poly κ → Poly κ → Bool
  | [], [] => true
  | t :: ts, u :: us => Nat.beq t.1 u.1 && decide (t.2 = u.2) && beq ts us
  | _, _ => false

/-! # Correspondence with exponent lists -/

/-- An exponent vector of length `n` with every entry below `B`. -/
def Good (n B : Nat) (e : List Nat) : Prop := e.length = n ∧ ∀ x ∈ e, x < B

/-- Every monomial of a term list is `Good`. -/
def Fit (n B : Nat) (p : PolyList κ) : Prop := ∀ t ∈ p, Good n B t.1

theorem pack_lt {B : Nat} : ∀ {e : List Nat}, (∀ x ∈ e, x < B) → pack B e < B ^ e.length
  | [], _ => by simp [pack]
  | x :: xs, h => by
    have hx : x < B := h x (List.mem_cons_self ..)
    have ih := pack_lt (e := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hm : (x + 1) * B ^ xs.length ≤ B * B ^ xs.length := Nat.mul_le_mul_right _ hx
    simp only [pack, List.length_cons, Nat.pow_succ, Nat.succ_mul] at hm ⊢
    rw [Nat.mul_comm (B ^ xs.length) B]
    omega

theorem cmp_lt {a b : Nat} (h : a < b) : cmp a b = .lt := by
  simp [cmp, Nat.blt_eq, h]

theorem cmp_gt {a b : Nat} (h : b < a) : cmp a b = .gt := by
  simp [cmp, Nat.blt_eq, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem cmp_self (a : Nat) : cmp a a = .eq := by
  simp [cmp]

theorem cmp_add (k a b : Nat) : cmp (k + a) (k + b) = cmp a b := by
  simp [cmp, Nat.blt_eq]

/-- On vectors of one length with entries below `B`, packing compares
lexicographically. -/
theorem cmp_pack {B : Nat} : ∀ {a b : List Nat}, a.length = b.length →
    (∀ x ∈ a, x < B) → (∀ x ∈ b, x < B) → cmp (pack B a) (pack B b) = expCmp a b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have pa := pack_lt (B := B) (e := xs) fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have pb := pack_lt (B := B) (e := ys) fun z hz => hb z (List.mem_cons_of_mem _ hz)
    have ih := cmp_pack h (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    rw [expCmp_cons_cons]
    simp only [pack]
    rw [← h] at pb ⊢
    by_cases hxy : x < y
    · have hle : (x + 1) * B ^ xs.length ≤ y * B ^ xs.length := Nat.mul_le_mul_right _ hxy
      rw [Nat.succ_mul] at hle
      rw [cmp_lt (by omega)]
      simp [Nat.blt_eq, hxy]
    · by_cases hyx : y < x
      · have hle : (y + 1) * B ^ xs.length ≤ x * B ^ xs.length := Nat.mul_le_mul_right _ hyx
        rw [Nat.succ_mul] at hle
        rw [cmp_gt (by omega)]
        simp [Nat.blt_eq, hxy, hyx]
      · have hx : x = y := by omega
        subst hx
        rw [cmp_add, ih]
        simp [Nat.blt_eq, hxy]

/-- Packing is additive on vectors of one length. -/
theorem pack_addExp {B : Nat} : ∀ {a b : List Nat}, a.length = b.length →
    pack B (addExp a b) = pack B a + pack B b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hl : (addExp xs ys).length = xs.length := length_addExp rfl h.symm
    simp only [addExp_cons_cons, pack, hl, pack_addExp h, Nat.add_eq, ← h, Nat.add_mul]
    omega

theorem expCmp_eq_iff {a b : List Nat} : expCmp a b = .eq ↔ a = b := by
  rw [expCmp_eq_compare]
  exact ⟨Std.LawfulEqCmp.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩

theorem cmp_eq_iff {a b : Nat} : cmp a b = .eq ↔ a = b := by
  constructor
  · intro h
    by_cases hab : a < b
    · rw [cmp_lt hab] at h; cases h
    · by_cases hba : b < a
      · rw [cmp_gt hba] at h; cases h
      · omega
  · rintro rfl; exact cmp_self a

theorem pack_inj {n B : Nat} {a b : List Nat} (ha : Good n B a) (hb : Good n B b) :
    pack B a = pack B b ↔ a = b := by
  rw [← cmp_eq_iff, cmp_pack (ha.1.trans hb.1.symm) ha.2 hb.2, expCmp_eq_iff]

theorem fit_nil {n B : Nat} : Fit (κ := κ) n B [] := fun _ h => by cases h

theorem fit_cons {n B : Nat} {t : List Nat × κ} {p : PolyList κ} :
    Fit n B (t :: p) ↔ Good n B t.1 ∧ Fit n B p := by
  simp [Fit]

section Simulation
variable [Zero κ] [Add κ] [DecidableEq κ] {n B : Nat}

theorem fit_insert {t : List Nat × κ} {p : PolyList κ} (ht : Good n B t.1) (hp : Fit n B p) :
    Fit n B (Hex.MvPoly.Kernel.insert t p) := by
  intro u hu
  rcases exp_mem_insert hu with h | ⟨v, hv, h⟩
  · exact h ▸ ht
  · exact h ▸ hp v hv

theorem insert_pack {t : List Nat × κ} {p : PolyList κ} (ht : Good n B t.1) (hp : Fit n B p) :
    packPoly B (Hex.MvPoly.Kernel.insert t p) = insert (pack B t.1, t.2) (packPoly B p) := by
  induction p with
  | nil =>
    simp only [Hex.MvPoly.Kernel.insert, packPoly_nil, insert]
    split <;> rfl
  | cons u us ih =>
    have hu := (fit_cons.mp hp).1
    have hus := (fit_cons.mp hp).2
    have hc : cmp (pack B t.1) (pack B u.1) = expCmp t.1 u.1 :=
      cmp_pack (ht.1.trans hu.1.symm) ht.2 hu.2
    simp only [Hex.MvPoly.Kernel.insert, packPoly_cons, insert, hc]
    cases expCmp t.1 u.1 with
    | gt => by_cases h : t.2 = 0 <;> simp [h]
    | eq => by_cases h : t.2 + u.2 = 0 <;> simp [h]
    | lt => rw [packPoly_cons, ih hus]

theorem fit_insertSum {p q : PolyList κ} (hp : Fit n B p) (hq : Fit n B q) :
    Fit n B (Hex.MvPoly.Kernel.insertSum p q) := by
  induction p with
  | nil => exact hq
  | cons t ts ih =>
    exact fit_insert (fit_cons.mp hp).1 (ih (fit_cons.mp hp).2)

theorem insertSum_pack {p q : PolyList κ} (hp : Fit n B p) (hq : Fit n B q) :
    packPoly B (Hex.MvPoly.Kernel.insertSum p q) = insertSum (packPoly B p) (packPoly B q) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [Hex.MvPoly.Kernel.insertSum, packPoly_cons, insertSum]
    rw [insert_pack (fit_cons.mp hp).1 (fit_insertSum (fit_cons.mp hp).2 hq), ih (fit_cons.mp hp).2]

theorem fit_merge : ∀ (fuel : Nat) {p q : PolyList κ}, Fit n B p → Fit n B q →
    Fit n B (Hex.MvPoly.Kernel.merge fuel p q)
  | _, [], _, _, hq => by simpa [Hex.MvPoly.Kernel.merge] using hq
  | _, _ :: _, [], hp, _ => by simpa [Hex.MvPoly.Kernel.merge] using hp
  | 0, _ :: _, _ :: _, hp, hq => by
    simp only [Hex.MvPoly.Kernel.merge]; exact fit_insertSum hp hq
  | fuel + 1, t :: ts, u :: us, hp, hq => by
    have ht := (fit_cons.mp hp).1
    have hts := (fit_cons.mp hp).2
    have hu := (fit_cons.mp hq).1
    have hus := (fit_cons.mp hq).2
    simp only [Hex.MvPoly.Kernel.merge]
    split
    · exact fit_cons.mpr ⟨ht, fit_merge fuel hts hq⟩
    · exact fit_cons.mpr ⟨hu, fit_merge fuel hp hus⟩
    · split
      · exact fit_merge fuel hts hus
      · exact fit_cons.mpr ⟨ht, fit_merge fuel hts hus⟩

theorem merge_pack : ∀ (fuel : Nat) {p q : PolyList κ}, Fit n B p → Fit n B q →
    packPoly B (Hex.MvPoly.Kernel.merge fuel p q) = merge fuel (packPoly B p) (packPoly B q)
  | _, [], _, _, _ => by simp [Hex.MvPoly.Kernel.merge, merge]
  | _, _ :: _, [], _, _ => by simp [Hex.MvPoly.Kernel.merge, merge]
  | 0, _ :: _, _ :: _, hp, hq => by
    simp only [Hex.MvPoly.Kernel.merge]
    rw [insertSum_pack hp hq]
    rfl
  | fuel + 1, t :: ts, u :: us, hp, hq => by
    have ht := (fit_cons.mp hp).1
    have hts := (fit_cons.mp hp).2
    have hu := (fit_cons.mp hq).1
    have hus := (fit_cons.mp hq).2
    have hc : cmp (pack B t.1) (pack B u.1) = expCmp t.1 u.1 :=
      cmp_pack (ht.1.trans hu.1.symm) ht.2 hu.2
    have e1 := merge_pack fuel hts hq
    have e2 := merge_pack fuel hp hus
    have e3 := merge_pack fuel hts hus
    simp only [packPoly_cons] at e1 e2
    simp only [Hex.MvPoly.Kernel.merge, packPoly_cons, merge, hc]
    cases expCmp t.1 u.1 with
    | gt => simp only [packPoly_cons, e1]
    | lt => simp only [packPoly_cons, e2]
    | eq => by_cases h : t.2 + u.2 = 0 <;> simp [h, e3]

theorem fit_add {p q : PolyList κ} (hp : Fit n B p) (hq : Fit n B q) :
    Fit n B (Hex.MvPoly.Kernel.add p q) := fit_merge _ hp hq

theorem add_pack {p q : PolyList κ} (hp : Fit n B p) (hq : Fit n B q) :
    packPoly B (Hex.MvPoly.Kernel.add p q) = add (packPoly B p) (packPoly B q) := by
  simp only [Hex.MvPoly.Kernel.add, add, merge_pack _ hp hq, length_packPoly]

omit [Add κ] in
theorem fit_mapCoeffs (f : κ → κ) {p : PolyList κ} (hp : Fit n B p) :
    Fit n B (Hex.MvPoly.Kernel.mapCoeffs f p) := by
  intro u hu
  obtain ⟨v, hv, h⟩ := exp_mem_mapCoeffs f hu
  exact h ▸ hp v hv

omit [Add κ] in
theorem mapCoeffs_pack (f : κ → κ) (p : PolyList κ) :
    packPoly B (Hex.MvPoly.Kernel.mapCoeffs f p) = mapCoeffs f (packPoly B p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [Hex.MvPoly.Kernel.mapCoeffs, packPoly_cons, mapCoeffs] at ih ⊢
    split <;> simp [ih]

theorem fit_sumRows : ∀ {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    Fit n B (Hex.MvPoly.Kernel.sumRows rows)
  | [], _ => fit_nil
  | r :: _, h => fit_add (h r (List.mem_cons_self ..))
      (fit_sumRows fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem sumRows_pack : ∀ {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    packPoly B (Hex.MvPoly.Kernel.sumRows rows) = sumRows (rows.map (packPoly B))
  | [], _ => rfl
  | r :: rs, h => by
    have hr := h r (List.mem_cons_self ..)
    have hrs : ∀ s ∈ rs, Fit n B s := fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [Hex.MvPoly.Kernel.sumRows, List.map_cons, sumRows]
    rw [add_pack hr (fit_sumRows hrs), sumRows_pack hrs]

theorem fit_mergeRound : ∀ {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    ∀ r ∈ Hex.MvPoly.Kernel.mergeRound rows, Fit n B r
  | [], _ => by simp [Hex.MvPoly.Kernel.mergeRound]
  | [r], h => by simpa [Hex.MvPoly.Kernel.mergeRound] using h
  | r :: s :: rs, h => by
    simp only [Hex.MvPoly.Kernel.mergeRound, List.mem_cons]
    rintro x (rfl | hx)
    · exact fit_add (h r (by simp)) (h s (by simp))
    · exact fit_mergeRound (fun t ht => h t (by simp [ht])) x hx

theorem mergeRound_pack : ∀ {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    (Hex.MvPoly.Kernel.mergeRound rows).map (packPoly B) = mergeRound (rows.map (packPoly B))
  | [], _ => rfl
  | [_], _ => rfl
  | r :: s :: rs, h => by
    simp only [Hex.MvPoly.Kernel.mergeRound, List.map_cons, mergeRound]
    rw [add_pack (h r (by simp)) (h s (by simp)), mergeRound_pack (fun t ht => h t (by simp [ht]))]

theorem fit_mergeRows : ∀ (fuel : Nat) {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    Fit n B (Hex.MvPoly.Kernel.mergeRows fuel rows)
  | _, [], _ => by simp only [Hex.MvPoly.Kernel.mergeRows]; exact fit_nil
  | _, [r], h => by simpa [Hex.MvPoly.Kernel.mergeRows] using h
  | 0, _ :: _ :: _, h => by simp only [Hex.MvPoly.Kernel.mergeRows]; exact fit_sumRows h
  | fuel + 1, _ :: _ :: _, h => by
    simp only [Hex.MvPoly.Kernel.mergeRows]; exact fit_mergeRows fuel (fit_mergeRound h)

theorem mergeRows_pack : ∀ (fuel : Nat) {rows : List (PolyList κ)}, (∀ r ∈ rows, Fit n B r) →
    packPoly B (Hex.MvPoly.Kernel.mergeRows fuel rows) = mergeRows fuel (rows.map (packPoly B))
  | _, [], _ => by simp [Hex.MvPoly.Kernel.mergeRows, mergeRows]
  | _, [_], _ => by simp [Hex.MvPoly.Kernel.mergeRows, mergeRows]
  | 0, _ :: _ :: _, h => by
    simp only [Hex.MvPoly.Kernel.mergeRows, List.map_cons, mergeRows]
    rw [sumRows_pack h]; rfl
  | fuel + 1, r :: s :: rs, h => by
    simp only [Hex.MvPoly.Kernel.mergeRows]
    rw [mergeRows_pack fuel (fit_mergeRound h), mergeRound_pack h]
    rfl

/-- Exponent vectors of length `n` with every entry at most `M`. -/
def Small (n M : Nat) (p : PolyList κ) : Prop := ∀ t ∈ p, t.1.length = n ∧ ∀ x ∈ t.1, x ≤ M

theorem addExp_le {M : Nat} : ∀ {a b : List Nat}, a.length = b.length →
    (∀ x ∈ a, x ≤ M) → (∀ x ∈ b, x ≤ M) → ∀ x ∈ addExp a b, x ≤ 2 * M
  | [], [], _, _, _ => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [addExp_cons_cons, List.mem_cons]
    rintro z (rfl | hz)
    · have := ha x (List.mem_cons_self ..)
      have := hb y (List.mem_cons_self ..)
      simp only [Nat.add_eq]; omega
    · exact addExp_le h (fun w hw => ha w (List.mem_cons_of_mem _ hw))
        (fun w hw => hb w (List.mem_cons_of_mem _ hw)) z hz

theorem good_addExp {M : Nat} {a b : List Nat} (ha : a.length = n ∧ ∀ x ∈ a, x ≤ M)
    (hb : b.length = n ∧ ∀ x ∈ b, x ≤ M) : Good n (2 * M + 1) (addExp a b) :=
  ⟨length_addExp ha.1 hb.1, fun x hx => Nat.lt_succ_of_le (addExp_le (ha.1.trans hb.1.symm) ha.2 hb.2 x hx)⟩

omit [Zero κ] [Add κ] [DecidableEq κ] in
theorem fit_of_small {M : Nat} {p : PolyList κ} (h : Small n M p) : Fit n (2 * M + 1) p :=
  fun t ht => ⟨(h t ht).1, fun x hx => by have := (h t ht).2 x hx; omega⟩

variable [Mul κ]

theorem mulTerm_pack {M : Nat} {t : List Nat × κ} {q : PolyList κ}
    (ht : t.1.length = n ∧ ∀ x ∈ t.1, x ≤ M) (hq : Small n M q) :
    Fit n (2 * M + 1) (Hex.MvPoly.Kernel.mulTerm t q) ∧
      packPoly (2 * M + 1) (Hex.MvPoly.Kernel.mulTerm t q) =
        mulTerm (pack (2 * M + 1) t.1, t.2) (packPoly (2 * M + 1) q) := by
  induction q with
  | nil => exact ⟨fit_nil, rfl⟩
  | cons u us ih =>
    have hu := hq u (List.mem_cons_self ..)
    obtain ⟨f, e⟩ := ih fun v hv => hq v (List.mem_cons_of_mem _ hv)
    have hg := good_addExp ht hu
    refine ⟨fit_insert hg f, ?_⟩
    rw [mulTerm_cons, insert_pack hg f, e, pack_addExp (ht.1.trans hu.1.symm)]
    rfl

theorem mul_pack {M : Nat} {p q : PolyList κ} (hp : Small n M p) (hq : Small n M q) :
    Fit n (2 * M + 1) (Hex.MvPoly.Kernel.mul p q) ∧
      packPoly (2 * M + 1) (Hex.MvPoly.Kernel.mul p q) =
        mul (packPoly (2 * M + 1) p) (packPoly (2 * M + 1) q) := by
  have hrows : ∀ r ∈ p.map (fun t => Hex.MvPoly.Kernel.mulTerm t q), Fit n (2 * M + 1) r := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact (mulTerm_pack (hp t ht) hq).1
  refine ⟨fit_mergeRows _ hrows, ?_⟩
  simp only [Hex.MvPoly.Kernel.mul, mul, mergeRows_pack _ hrows, length_packPoly, List.map_map]
  congr 1
  simp only [packPoly, List.map_map]
  apply List.map_congr_left
  intro t ht
  exact (mulTerm_pack (hp t ht) hq).2

end Simulation

theorem beq_pack [DecidableEq κ] {n B : Nat} : ∀ {p q : PolyList κ}, Fit n B p → Fit n B q →
    beq (packPoly B p) (packPoly B q) = Hex.MvPoly.Kernel.beq p q
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | t :: ts, u :: us, hp, hq => by
    have ht := (fit_cons.mp hp).1
    have hu := (fit_cons.mp hq).1
    simp only [packPoly_cons, beq, beq_cons_cons] at *
    rw [beq_pack (fit_cons.mp hp).2 (fit_cons.mp hq).2]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [Nat.beq_eq, pack_inj ht hu, expBeq_iff]


/-! # Kernel evaluation

The operations below are the ones above for natural coefficient codes, written
for kernel reduction: the inner loops are `List.rec` and `Nat.rec` folds that
branch with `Bool.rec` and `Ordering.rec` on `Nat.blt` and `Nat.beq`, so that
no step goes through structural-recursion compilation or a `Decidable`
instance. Each is equal to its structural counterpart (`@[csimp]`), which
compiled code runs. -/

/-- `cmp` by `Bool.rec`. -/
noncomputable def cmpK (a b : Nat) : Ordering :=
  Bool.rec (Bool.rec Ordering.eq Ordering.gt (Nat.blt b a)) Ordering.lt (Nat.blt a b)

@[csimp] theorem cmpK_eq : @cmpK = @cmp := by
  funext a b
  simp only [cmpK, cmp]
  cases Nat.blt a b <;> cases Nat.blt b a <;> rfl

/-- `insert` for natural codes added by `add`. -/
def insertN (add : Nat → Nat → Nat) (t : Term Nat) (p : Poly Nat) : Poly Nat :=
  letI : Add Nat := ⟨add⟩
  insert t p

/-- `insertN` by `List.rec`. -/
noncomputable def insertK (add : Nat → Nat → Nat) (t : Term Nat) (p : Poly Nat) : Poly Nat :=
  List.rec (motive := fun _ => Poly Nat)
    (Bool.rec [t] [] (Nat.beq t.2 0))
    (fun u us ih => Ordering.rec (u :: ih)
      (Bool.rec ((u.1, add t.2 u.2) :: us) us (Nat.beq (add t.2 u.2) 0))
      (Bool.rec (t :: u :: us) (u :: us) (Nat.beq t.2 0))
      (cmpK t.1 u.1)) p

theorem bool_rec_beq {α : Sort u} (x y : α) (c : Nat) :
    (Bool.rec x y (Nat.beq c 0) : α) = if c = 0 then y else x := by
  cases c with
  | zero => rfl
  | succ n => simp only [Nat.add_one_ne_zero, ↓reduceIte]; rfl

@[csimp] theorem insertK_eq : @insertK = @insertN := by
  funext add t p
  induction p with
  | nil => simp only [insertK, insertN, insert, bool_rec_beq]
  | cons u us ih =>
    simp only [insertK, insertN, insert, cmpK_eq] at ih ⊢
    cases cmp t.1 u.1 with
    | lt => simp only [← ih]
    | eq => simp only [bool_rec_beq]; rfl
    | gt => simp only [bool_rec_beq]

/-- `insertSum` for natural codes. -/
def insertSumN (add : Nat → Nat → Nat) (p q : Poly Nat) : Poly Nat :=
  letI : Add Nat := ⟨add⟩
  insertSum p q

/-- `insertSumN` by `List.rec`. -/
noncomputable def insertSumK (add : Nat → Nat → Nat) (p q : Poly Nat) : Poly Nat :=
  List.rec (motive := fun _ => Poly Nat) q (fun t _ ih => insertK add t ih) p

@[csimp] theorem insertSumK_eq : @insertSumK = @insertSumN := by
  funext add p q
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [insertSumK, insertSumN, insertSum, insertK_eq] at ih ⊢
    rw [ih]; rfl

/-- `merge` for natural codes. -/
def mergeN (add : Nat → Nat → Nat) (fuel : Nat) (p q : Poly Nat) : Poly Nat :=
  letI : Add Nat := ⟨add⟩
  merge fuel p q

/-- `mergeN` by `Nat.rec` on the fuel. -/
noncomputable def mergeK (add : Nat → Nat → Nat) (fuel : Nat) : Poly Nat → Poly Nat → Poly Nat :=
  Nat.rec (motive := fun _ => Poly Nat → Poly Nat → Poly Nat)
    (fun p q => List.casesOn (motive := fun _ => Poly Nat) p q
      (fun _ _ => List.casesOn (motive := fun _ => Poly Nat) q p (fun _ _ => insertSumK add p q)))
    (fun _ ih p q => List.casesOn (motive := fun _ => Poly Nat) p q (fun t ts =>
      List.casesOn (motive := fun _ => Poly Nat) q p (fun u us =>
        Ordering.rec (u :: ih (t :: ts) us)
          (Bool.rec ((t.1, add t.2 u.2) :: ih ts us) (ih ts us) (Nat.beq (add t.2 u.2) 0))
          (t :: ih ts (u :: us))
          (cmpK t.1 u.1))))
    fuel

theorem mergeK_succ (add : Nat → Nat → Nat) (fuel : Nat) (t u : Term Nat) (ts us : Poly Nat) :
    mergeK add (fuel + 1) (t :: ts) (u :: us) =
      Ordering.rec (u :: mergeK add fuel (t :: ts) us)
        (Bool.rec ((t.1, add t.2 u.2) :: mergeK add fuel ts us) (mergeK add fuel ts us)
          (Nat.beq (add t.2 u.2) 0))
        (t :: mergeK add fuel ts (u :: us))
        (cmpK t.1 u.1) := rfl

@[csimp] theorem mergeK_eq : @mergeK = @mergeN := by
  funext add fuel
  induction fuel with
  | zero =>
    funext p q
    cases p with
    | nil => rfl
    | cons t ts =>
      cases q with
      | nil => rfl
      | cons u us => simp only [mergeK, mergeN, merge, insertSumK_eq]; rfl
  | succ fuel ih =>
    funext p q
    cases p with
    | nil => rfl
    | cons t ts =>
      cases q with
      | nil => rfl
      | cons u us =>
        have h : ∀ p q, mergeK add fuel p q = mergeN add fuel p q := fun p q => congrFun (congrFun ih p) q
        rw [mergeK_succ, cmpK_eq]
        simp only [mergeN, merge] at h ⊢
        cases cmp t.1 u.1 with
        | lt => simp only [h]
        | eq => simp only [bool_rec_beq, h]; rfl
        | gt => simp only [h]

/-- `mulTerm` for natural codes. -/
def mulTermN (add mul : Nat → Nat → Nat) (t : Term Nat) (q : Poly Nat) : Poly Nat :=
  letI : Add Nat := ⟨add⟩
  letI : Mul Nat := ⟨mul⟩
  mulTerm t q

/-- `mulTermN` by `List.rec`. -/
noncomputable def mulTermK (add mul : Nat → Nat → Nat) (t : Term Nat) (q : Poly Nat) : Poly Nat :=
  List.rec (motive := fun _ => Poly Nat) []
    (fun u _ ih => insertK add (Nat.add t.1 u.1, mul t.2 u.2) ih) q

@[csimp] theorem mulTermK_eq : @mulTermK = @mulTermN := by
  funext add mul t q
  induction q with
  | nil => rfl
  | cons u us ih =>
    simp only [mulTermK, mulTermN, mulTerm, insertK_eq] at ih ⊢
    rw [ih]; rfl

/-- `beq` for natural codes. -/
def beqN (p q : Poly Nat) : Bool := beq p q

/-- `beqN` by `List.rec`. -/
noncomputable def beqK (p q : Poly Nat) : Bool :=
  List.rec (motive := fun _ => Poly Nat → Bool)
    (fun q => List.casesOn (motive := fun _ => Bool) q true (fun _ _ => false))
    (fun t _ ih q => List.casesOn (motive := fun _ => Bool) q false (fun u us =>
      Bool.rec false (Bool.rec false (ih us) (Nat.beq t.2 u.2)) (Nat.beq t.1 u.1))) p q

@[csimp] theorem beqK_eq : @beqK = @beqN := by
  funext p
  induction p with
  | nil => funext q; cases q <;> rfl
  | cons t ts ih =>
    funext q
    cases q with
    | nil => rfl
    | cons u us =>
      have h := congrFun ih us
      simp only [beqK, beqN, beq] at h ⊢
      rw [← h]
      have e : decide (t.2 = u.2) = Nat.beq t.2 u.2 := by
        cases h2 : Nat.beq t.2 u.2
        · simp [Nat.ne_of_beq_eq_false h2]
        · simp [Nat.eq_of_beq_eq_true h2]
      rw [e]
      cases Nat.beq t.1 u.1 <;> cases Nat.beq t.2 u.2 <;> rfl

/-- `add` for natural codes, through `mergeK`. -/
def addK (add : Nat → Nat → Nat) (p q : Poly Nat) : Poly Nat :=
  mergeK add (Nat.add p.length q.length) p q

/-- `mergeRound` through `addK`. -/
def mergeRoundK (add : Nat → Nat → Nat) : List (Poly Nat) → List (Poly Nat)
  | [] => []
  | [p] => [p]
  | p :: q :: ps => addK add p q :: mergeRoundK add ps

/-- `sumRows` through `addK`. -/
def sumRowsK (add : Nat → Nat → Nat) : List (Poly Nat) → Poly Nat
  | [] => []
  | p :: ps => addK add p (sumRowsK add ps)

/-- `mergeRows` through `addK`. -/
def mergeRowsK (add : Nat → Nat → Nat) : Nat → List (Poly Nat) → Poly Nat
  | _, [] => []
  | _, [p] => p
  | 0, ps => sumRowsK add ps
  | fuel + 1, ps => mergeRowsK add fuel (mergeRoundK add ps)

/-- `mul` through `mulTermK` and `mergeRowsK`. -/
def mulK (add mul : Nat → Nat → Nat) (p q : Poly Nat) : Poly Nat :=
  mergeRowsK add p.length (p.map fun t => mulTermK add mul t q)

section
variable (add mul : Nat → Nat → Nat)

theorem addK_eq (p q : Poly Nat) : addK add p q = (letI : Add Nat := ⟨add⟩; Packed.add p q) := by
  simp only [addK, mergeK_eq]; rfl

theorem mergeRoundK_eq : ∀ rows : List (Poly Nat),
    mergeRoundK add rows = (letI : Add Nat := ⟨add⟩; mergeRound rows)
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by simp only [mergeRoundK, mergeRound, addK_eq, mergeRoundK_eq ps]

theorem sumRowsK_eq : ∀ rows : List (Poly Nat),
    sumRowsK add rows = (letI : Add Nat := ⟨add⟩; sumRows rows)
  | [] => rfl
  | p :: ps => by simp only [sumRowsK, sumRows, addK_eq, sumRowsK_eq ps]

theorem mergeRowsK_eq : ∀ (fuel : Nat) (rows : List (Poly Nat)),
    mergeRowsK add fuel rows = (letI : Add Nat := ⟨add⟩; mergeRows fuel rows)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [_] => rfl
  | 0, _ :: _ :: _ => by simp only [mergeRowsK, mergeRows, sumRowsK_eq]
  | fuel + 1, p :: q :: ps => by
    show mergeRowsK add fuel (mergeRoundK add (p :: q :: ps)) = _
    rw [mergeRowsK_eq fuel, mergeRoundK_eq]; rfl

theorem mulK_eq (p q : Poly Nat) :
    mulK add mul p q = (letI : Add Nat := ⟨add⟩; letI : Mul Nat := ⟨mul⟩; Packed.mul p q) := by
  simp only [mulK, mergeRowsK_eq, mulTermK_eq]; rfl

end

/-! # Code arithmetic and the S-pair check -/

/-- `Coefficients.add` as a function chosen once. -/
def addFn : Coefficients → Nat → Nat → Nat
  | .prime p => fun a b => residueAdd p a b
  | .ops _ add _ _ => add
  | .digits p k _ _ => fun a b => digitAdd p k a b
  | .logs p k _ => fun a b => digitAdd p k a b

/-- `Coefficients.mul` as a function chosen once. -/
def mulFn : Coefficients → Nat → Nat → Nat
  | .prime p => fun a b => residueMul p a b
  | .ops _ _ mul _ => mul
  | .digits _ _ mul _ => mul
  | .logs _ _ T => T.mul

theorem addFn_eq (C : Coefficients) : addFn C = fun a b => C.add a b := by
  cases C <;> rfl

theorem mulFn_eq (C : Coefficients) : mulFn C = fun a b => C.mul a b := by
  cases C <;> rfl

/-- `Coefficients.addPoly` on packed monomials. -/
def addPoly (C : Coefficients) (a b : Poly Nat) : Poly Nat :=
  addK (addFn C) a b

/-- `Coefficients.mulPoly` on packed monomials. -/
def mulPoly (C : Coefficients) (a b : Poly Nat) : Poly Nat :=
  mulK (addFn C) (mulFn C) a b

theorem addPoly_eq (C : Coefficients) (a b : Poly Nat) :
    addPoly C a b = (letI : Add Nat := ⟨fun a b => C.add a b⟩; add a b) := by
  simp only [addPoly, addK_eq, addFn_eq]

theorem mulPoly_eq (C : Coefficients) (a b : Poly Nat) :
    mulPoly C a b = (letI : Add Nat := ⟨fun a b => C.add a b⟩; letI : Mul Nat := ⟨fun a b => C.mul a b⟩;
      mul a b) := by
  simp only [mulPoly, mulK_eq, addFn_eq, mulFn_eq]

/-- `Coefficients.subPoly` on packed monomials. -/
def subPoly (C : Coefficients) (a b : Poly Nat) : Poly Nat :=
  addPoly C a (mapCoeffs (fun x => C.neg x) b)

/-- `Certificate.pairUp` on packed monomials. -/
def pairUp (C : Coefficients) : List (Poly Nat) → List (Poly Nat)
  | a :: b :: rest => addPoly C a b :: pairUp C rest
  | rows => rows

/-- `Certificate.sumRounds` on packed monomials. -/
def sumRounds (C : Coefficients) : Nat → List (Poly Nat) → Poly Nat
  | _, [] => []
  | _, [a] => a
  | 0, rows => rows.foldl (addPoly C) []
  | fuel + 1, rows => sumRounds C fuel (pairUp C rows)

/-- The products of a quotient row with the packed basis members it addresses. -/
def products (C : Coefficients) (B : Nat) (basis : Array (Poly Nat)) :
    List (Nat × Polynomial) → Option (List (Poly Nat))
  | [] => some []
  | (k, q) :: rest => do
    let g ← basis[k]?
    let rows ← products C B basis rest
    return mulPoly C (packPoly B q) g :: rows

/-- `sPolynomialHeads` of packed members with monic list heads `a`, `b`. -/
def sPolynomial (C : Coefficients) (B : Nat) (f g : Poly Nat) (a b : List Nat × Nat) : Poly Nat :=
  subPoly C (mulPoly C [(pack B (difference b.1 a.1), b.2)] f)
    (mulPoly C [(pack B (difference a.1 b.1), a.2)] g)

/-- The quotient identity of a row against the S-polynomial of `f` and `g`. -/
def identity (C : Coefficients) (B : Nat) (basis : Array (Poly Nat))
    (quotients : List (Nat × Polynomial)) (f g : Poly Nat) (a b : List Nat × Nat) : Bool :=
  match products C B basis quotients with
  | none => false
  | some rows => beqK (sumRounds C rows.length rows) (sPolynomial C B f g a b)

/-- The conditions of `checkQuotients` other than the identity. -/
def guard (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (quotients : List (Nat × Polynomial))
    (bound : List Nat) : Bool :=
  decide (quotients.length ≤ basis.size) &&
    quotients.all (fun entry => C.isCanonical n entry.2 && productBelow order heads bound entry)

/-- `Certificate.checkPair` with the quotient identity decided on packed
monomials, `basis` packed in `packed`. -/
def checkPair (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (B : Nat) (packed : Array (Poly Nat))
    (table : Nat) : Pair → Option Nat
  | .reduce i j quotients =>
    match packed[i]?, packed[j]?, heads[i]?, heads[j]? with
    | some f, some g, some (some a), some (some b) =>
      match lcm a.1 b.1 with
      | none => none
      | some bound =>
        if guard C n order basis heads quotients bound && identity C B packed quotients f g a b then
          some (record basis.size table i j)
        else none
    | _, _, _, _ => none
  | pair => Certificate.checkPair C n order basis heads table pair

/-- `Certificate.checkPairList` through the packed `checkPair`. -/
def checkPairList (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (B : Nat) (packed : Array (Poly Nat)) :
    Nat → List Pair → Option Nat
  | table, [] => some table
  | table, pair :: pairs => do
    let table ← checkPair C n order basis heads B packed table pair
    checkPairList C n order basis heads B packed table pairs

/-- Largest entry of an exponent vector. -/
def maxExp : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxExp xs)

/-- Largest exponent of a term list. -/
def maxPoly : Polynomial → Nat
  | [] => 0
  | t :: ts => Nat.max (maxExp t.1) (maxPoly ts)

/-- Largest exponent of a quotient row. -/
def maxRow : List (Nat × Polynomial) → Nat
  | [] => 0
  | e :: es => Nat.max (maxPoly e.2) (maxRow es)

/-- Largest quotient exponent of a pair list. -/
def maxPairs : List Pair → Nat
  | [] => 0
  | .reduce _ _ quotients :: pairs => Nat.max (maxRow quotients) (maxPairs pairs)
  | .chain .. :: pairs | .divide .. :: pairs => maxPairs pairs

/-- Largest exponent of a list of members. -/
def maxPolys : List Polynomial → Nat
  | [] => 0
  | f :: fs => Nat.max (maxPoly f) (maxPolys fs)

/-- The packing base of `checkPairs`: `2M + 1` for the largest exponent `M` of
the basis and of the quotients. -/
def bound (basis : Array Polynomial) (pairs : List Pair) : Nat :=
  2 * Nat.max (maxPolys basis.toList) (maxPairs pairs) + 1

/-- The conditions of `checkPairs` before the pair list: canonical members
with monic heads. -/
def start (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial) : Bool :=
  basis.toList.all (C.isCanonical n) &&
    (basis.map (leading order)).toList.all (fun head => match head with
      | some term => term.2 == 1
      | none => false)

/-- The condition of `checkPairs` after the pair list: every pair is justified. -/
def final (heads : Array (Option (List Nat × Nat))) (size table : Nat) : Bool :=
  (List.range size).all fun i => (List.range size).all fun j => known heads table i j

/-- `Certificate.checkPairs` deciding every quotient identity on monomials
packed in base `2M + 1`, where `M` is the largest exponent of the basis and of
the quotients. Every product and S-polynomial term then has entries below the
base. -/
def checkPairs (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  let heads := basis.map (leading order)
  let B := bound basis pairs
  start C n order basis &&
    match checkPairList C n order basis heads B (basis.map (packPoly B)) 0 pairs with
    | none => false
    | some table => final heads basis.size table

/-! # Staged checking

`checkPairList` runs through a split pair list one part after another, so the
kernel can decide `checkPairs` as a sequence of declarations, each with its
own reduction caches, that pass the justified-pair table as a literal. -/

theorem checkPairList_append (C : Coefficients) (n : Nat) (order : TermOrder)
    (basis : Array Polynomial) (heads : Array (Option (List Nat × Nat))) (B : Nat)
    (packed : Array (Poly Nat)) :
    ∀ (table : Nat) (xs ys : List Pair),
      checkPairList C n order basis heads B packed table (xs ++ ys) =
        (checkPairList C n order basis heads B packed table xs).bind fun t =>
          checkPairList C n order basis heads B packed t ys
  | _, [], _ => rfl
  | table, x :: xs, ys => by
    simp only [List.cons_append, checkPairList]
    cases checkPair C n order basis heads B packed table x with
    | none => rfl
    | some t => exact checkPairList_append C n order basis heads B packed t xs ys

/-- Two parts of a pair list, checked one after the other. -/
theorem checkPairList_chain {C : Coefficients} {n : Nat} {order : TermOrder}
    {basis : Array Polynomial} {heads : Array (Option (List Nat × Nat))} {B : Nat}
    {packed : Array (Poly Nat)} {t₀ t₁ t₂ : Nat} {xs ys : List Pair}
    (h₁ : checkPairList C n order basis heads B packed t₀ xs = some t₁)
    (h₂ : checkPairList C n order basis heads B packed t₁ ys = some t₂) :
    checkPairList C n order basis heads B packed t₀ (xs ++ ys) = some t₂ := by
  rw [checkPairList_append, h₁]
  exact h₂

/-- `checkPairs` from its stages, with the base and the final table as literals. -/
theorem checkPairs_of_stages {C : Coefficients} {n : Nat} {order : TermOrder}
    {basis : Array Polynomial} {pairs : List Pair} {B table : Nat}
    (hB : bound basis pairs = B) (hs : start C n order basis = true)
    (hl : checkPairList C n order basis (basis.map (leading order)) B (basis.map (packPoly B)) 0
      pairs = some table)
    (hf : final (basis.map (leading order)) basis.size table = true) :
    checkPairs C n order basis pairs = true := by
  simp only [checkPairs, hB, hs, hl, hf, Bool.true_and]


/-! # The packed check is the list check -/

section Correspondence
variable {n M : Nat}

theorem le_maxExp : ∀ {e : List Nat} {x : Nat}, x ∈ e → x ≤ maxExp e
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (le_maxExp h) (Nat.le_max_right _ _)

theorem maxExp_le_maxPoly : ∀ {f : Polynomial} {t : List Nat × Nat}, t ∈ f → maxExp t.1 ≤ maxPoly f
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (maxExp_le_maxPoly h) (Nat.le_max_right _ _)

theorem maxPoly_le_maxRow : ∀ {qs : List (Nat × Polynomial)} {e : Nat × Polynomial},
    e ∈ qs → maxPoly e.2 ≤ maxRow qs
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (maxPoly_le_maxRow h) (Nat.le_max_right _ _)

theorem maxPoly_le_maxPolys : ∀ {fs : List Polynomial} {f : Polynomial}, f ∈ fs → maxPoly f ≤ maxPolys fs
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (maxPoly_le_maxPolys h) (Nat.le_max_right _ _)

theorem small_of {C : Coefficients} {f : Polynomial} (hc : C.isCanonical n f = true)
    (hm : maxPoly f ≤ M) : Small n M f := fun t ht =>
  ⟨(C.isCanonical_iff.mp hc).1.1 t ht,
    fun _ hx => Nat.le_trans (le_maxExp hx) (Nat.le_trans (maxExp_le_maxPoly ht) hm)⟩

theorem small_mono {M M' : Nat} {f : Polynomial} (h : Small n M f) (hm : M ≤ M') : Small n M' f :=
  fun t ht => ⟨(h t ht).1, fun x hx => Nat.le_trans ((h t ht).2 x hx) hm⟩

theorem difference_small {a b : List Nat} (ha : a.length = n) (hb : b.length = n)
    (hx : ∀ x ∈ a, x ≤ M) : (difference a b).length = n ∧ ∀ x ∈ difference a b, x ≤ M := by
  induction a generalizing b n with
  | nil => cases b <;> simp_all [difference]
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases n with
      | zero => simp at ha
      | succ m =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        have h := ih ha hb fun z hz => hx z (List.mem_cons_of_mem _ hz)
        have hxm := hx x (List.mem_cons_self ..)
        simp only [difference, List.zipWith_cons_cons, List.length_cons, List.mem_cons] at h ⊢
        refine ⟨by omega, ?_⟩
        rintro z (rfl | hz)
        · exact Nat.le_trans (Nat.sub_le x y) hxm
        · exact h.2 z hz

theorem leadingAux_mem (order : TermOrder) (best : List Nat × Nat) (terms : Polynomial) :
    leadingAux order best terms ∈ best :: terms := by
  induction terms generalizing best with
  | nil => simp [leadingAux]
  | cons t terms ih =>
    simp only [leadingAux]
    split
    · have h := ih t
      simp only [List.mem_cons] at h ⊢
      exact Or.inr h
    · have h := ih best
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem leading_mem {order : TermOrder} {f : Polynomial} {a : List Nat × Nat}
    (h : leading order f = some a) : a ∈ f := by
  cases f with
  | nil => simp [leading] at h
  | cons t ts =>
    simp only [leading, Option.some.injEq] at h
    exact h ▸ leadingAux_mem order t ts

variable (C : Coefficients)

theorem mulPoly_pack {p q : Polynomial} (hp : Small n M p) (hq : Small n M q) :
    Fit n (2 * M + 1) (C.mulPoly p q) ∧
      packPoly (2 * M + 1) (C.mulPoly p q) = mulPoly C (packPoly (2 * M + 1) p) (packPoly (2 * M + 1) q) := by
  rw [mulPoly_eq]
  letI : Add Nat := ⟨fun a b => C.add a b⟩
  letI : Mul Nat := ⟨fun a b => C.mul a b⟩
  exact mul_pack hp hq

theorem addPoly_pack {B : Nat} {p q : Polynomial} (hp : Fit n B p) (hq : Fit n B q) :
    Fit n B (C.addPoly p q) ∧ packPoly B (C.addPoly p q) = addPoly C (packPoly B p) (packPoly B q) := by
  rw [addPoly_eq]
  letI : Add Nat := ⟨fun a b => C.add a b⟩
  exact ⟨fit_add hp hq, add_pack hp hq⟩

theorem subPoly_pack {B : Nat} {p q : Polynomial} (hp : Fit n B p) (hq : Fit n B q) :
    Fit n B (C.subPoly p q) ∧ packPoly B (C.subPoly p q) = subPoly C (packPoly B p) (packPoly B q) := by
  have hm := fit_mapCoeffs (fun x => C.neg x) hq
  refine ⟨(addPoly_pack C hp hm).1, ?_⟩
  simp only [Coefficients.subPoly, Coefficients.negPoly, subPoly]
  rw [(addPoly_pack C hp hm).2, mapCoeffs_pack]

theorem pairUp_pack {B : Nat} : ∀ {rows : List Polynomial}, (∀ r ∈ rows, Fit n B r) →
    (∀ r ∈ Certificate.pairUp C rows, Fit n B r) ∧
      (Certificate.pairUp C rows).map (packPoly B) = pairUp C (rows.map (packPoly B))
  | [], _ => ⟨by simp [Certificate.pairUp], rfl⟩
  | [_], h => ⟨by simpa [Certificate.pairUp] using h, rfl⟩
  | r :: s :: rs, h => by
    have e := addPoly_pack C (h r (by simp)) (h s (by simp))
    have ih := pairUp_pack (rows := rs) fun t ht => h t (by simp [ht])
    refine ⟨?_, ?_⟩
    · simp only [Certificate.pairUp, List.mem_cons]
      rintro x (rfl | hx)
      · exact e.1
      · exact ih.1 x hx
    · simp only [Certificate.pairUp, List.map_cons, pairUp, e.2, ih.2]

theorem foldl_pack {B : Nat} : ∀ {rows : List Polynomial} {acc : Polynomial}, (∀ r ∈ rows, Fit n B r) →
    Fit n B acc → Fit n B (rows.foldl C.addPoly acc) ∧
      packPoly B (rows.foldl C.addPoly acc) = (rows.map (packPoly B)).foldl (addPoly C) (packPoly B acc)
  | [], _, _, ha => ⟨ha, rfl⟩
  | r :: rs, acc, h, ha => by
    have e := addPoly_pack C ha (h r (by simp))
    have ih := foldl_pack (rows := rs) (fun t ht => h t (by simp [ht])) e.1
    simp only [List.foldl_cons, List.map_cons]
    exact ⟨ih.1, by rw [ih.2, e.2]⟩

theorem sumRounds_pack {B : Nat} : ∀ (fuel : Nat) {rows : List Polynomial}, (∀ r ∈ rows, Fit n B r) →
    Fit n B (Certificate.sumRounds C fuel rows) ∧
      packPoly B (Certificate.sumRounds C fuel rows) = sumRounds C fuel (rows.map (packPoly B))
  | _, [], _ => ⟨by simp only [Certificate.sumRounds]; exact fit_nil, by simp [Certificate.sumRounds, sumRounds]⟩
  | _, [r], h => ⟨by simpa [Certificate.sumRounds] using h, by simp [Certificate.sumRounds, sumRounds]⟩
  | 0, r :: s :: rs, h => by
    simp only [Certificate.sumRounds, List.map_cons, sumRounds]
    have e := foldl_pack C (rows := r :: s :: rs) (acc := []) h fit_nil
    simp only [List.map_cons, packPoly_nil] at e
    exact e
  | fuel + 1, r :: s :: rs, h => by
    have e := pairUp_pack C (rows := r :: s :: rs) h
    have ih := sumRounds_pack fuel e.1
    simp only [List.map_cons] at e
    simp only [Certificate.sumRounds, List.map_cons, sumRounds]
    rw [← e.2]
    exact ih

theorem products_pack {basis : Array Polynomial} (hb : ∀ (k : Nat) (g : Polynomial), basis[k]? = some g → Small n M g) :
    ∀ {qs : List (Nat × Polynomial)}, (∀ e ∈ qs, Small n M e.2) →
      products C (2 * M + 1) (basis.map (packPoly (2 * M + 1))) qs =
          (sparseProducts C basis qs).map (·.map (packPoly (2 * M + 1))) ∧
        ∀ rows, sparseProducts C basis qs = some rows → ∀ r ∈ rows, Fit n (2 * M + 1) r
  | [], _ => ⟨rfl, by simp [sparseProducts]⟩
  | (k, q) :: rest, hq => by
    have ih := products_pack hb (qs := rest) fun e he => hq e (by simp [he])
    simp only [products, sparseProducts, Array.getElem?_map]
    cases hk : basis[k]? with
    | none => exact ⟨rfl, by simp⟩
    | some g =>
      have e := mulPoly_pack C (hq (k, q) (by simp)) (hb k g hk)
      simp only [Option.map_some, ih.1]
      cases hr : sparseProducts C basis rest with
      | none => exact ⟨rfl, by simp⟩
      | some rows =>
        refine ⟨by simp [e.2], ?_⟩
        intro rows' h' r hr'
        have h'' : C.mulPoly q g :: rows = rows' := by simpa using h'
        subst h''
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact e.1
        · exact ih.2 rows hr r hr'

theorem sPolynomial_pack {f g : Polynomial} {a b : List Nat × Nat} (hf : Small n M f) (hg : Small n M g)
    (ha : a.1.length = n ∧ ∀ x ∈ a.1, x ≤ M) (hb : b.1.length = n ∧ ∀ x ∈ b.1, x ≤ M) :
    Fit n (2 * M + 1) (sPolynomialHeads C f g (some a) (some b)) ∧
      packPoly (2 * M + 1) (sPolynomialHeads C f g (some a) (some b)) =
        sPolynomial C (2 * M + 1) (packPoly (2 * M + 1) f) (packPoly (2 * M + 1) g) a b := by
  have da := difference_small hb.1 ha.1 hb.2
  have db := difference_small ha.1 hb.1 ha.2
  have sa : Small n M [(difference b.1 a.1, b.2)] := by simpa [Small] using da
  have sb : Small n M [(difference a.1 b.1, a.2)] := by simpa [Small] using db
  have ef := mulPoly_pack C sa hf
  have eg := mulPoly_pack C sb hg
  have e := subPoly_pack C ef.1 eg.1
  refine ⟨e.1, ?_⟩
  simp only [sPolynomialHeads, sPolynomial]
  rw [e.2, ef.2, eg.2]
  rfl

theorem identity_eq {basis : Array Polynomial} (hb : ∀ (k : Nat) (g : Polynomial), basis[k]? = some g → Small n M g)
    {qs : List (Nat × Polynomial)} (hq : ∀ e ∈ qs, Small n M e.2) {f g : Polynomial}
    {a b : List Nat × Nat} (hf : Small n M f) (hg : Small n M g)
    (ha : a.1.length = n ∧ ∀ x ∈ a.1, x ≤ M) (hb' : b.1.length = n ∧ ∀ x ∈ b.1, x ≤ M) :
    identity C (2 * M + 1) (basis.map (packPoly (2 * M + 1))) qs (packPoly (2 * M + 1) f)
      (packPoly (2 * M + 1) g) a b =
      combinationPortable C basis qs (sPolynomialHeads C f g (some a) (some b)) := by
  have hp := products_pack C hb hq
  have hs := sPolynomial_pack C hf hg ha hb'
  simp only [identity, combinationPortable, hp.1]
  cases hr : sparseProducts C basis qs with
  | none => rfl
  | some rows =>
    have e := sumRounds_pack C (B := 2 * M + 1) rows.length (hp.2 rows hr)
    simp only [Option.map_some, List.length_map, Certificate.sum]
    rw [← e.2, ← hs.2, beqK_eq, beqN, beq_pack e.1 hs.1]


theorem and_eq_and {a b c : Bool} (h : a = true → b = c) : (a && b) = (a && c) := by
  cases a <;> simp_all

theorem checkPair_reduce {order : TermOrder} {basis : Array Polynomial}
    (hb : ∀ (k : Nat) (g : Polynomial), basis[k]? = some g → Small n M g) (table i j : Nat)
    {quotients : List (Nat × Polynomial)} (hq : maxRow quotients ≤ M) :
    checkPair C n order basis (basis.map (leading order)) (2 * M + 1)
        (basis.map (packPoly (2 * M + 1))) table (.reduce i j quotients) =
      Certificate.checkPair C n order basis (basis.map (leading order)) table (.reduce i j quotients) := by
  simp only [checkPair, Certificate.checkPair, Certificate.checkReduce, Array.getElem?_map]
  cases hf : basis[i]? with
  | none => rfl
  | some f =>
    cases hg : basis[j]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some]
      cases ha : leading order f with
      | none => rfl
      | some a =>
        cases hb' : leading order g with
        | none => rfl
        | some b =>
          simp only
          cases hl : lcm a.1 b.1 with
          | none => rfl
          | some bound =>
            have key : (guard C n order basis (basis.map (leading order)) quotients bound &&
                identity C (2 * M + 1) (basis.map (packPoly (2 * M + 1))) quotients
                  (packPoly (2 * M + 1) f) (packPoly (2 * M + 1) g) a b) =
                checkQuotients C n order basis (basis.map (leading order)) quotients bound
                  (sPolynomialHeads C f g (some a) (some b)) := by
              refine and_eq_and fun hQ => ?_
              rw [combination_eq]
              have hqs : ∀ e ∈ quotients, Small n M e.2 := by
                simp only [guard, Bool.and_eq_true, List.all_eq_true] at hQ
                intro e he
                exact small_of (hQ.2 e he).1 (Nat.le_trans (maxPoly_le_maxRow he) hq)
              exact identity_eq C hb hqs (hb i f hf) (hb j g hg) (hb i f hf a (leading_mem ha))
                (hb j g hg b (leading_mem hb'))
            simp only [key]

theorem checkPairList_eq {order : TermOrder} {basis : Array Polynomial}
    (hb : ∀ (k : Nat) (g : Polynomial), basis[k]? = some g → Small n M g) :
    ∀ (table : Nat) (pairs : List Pair), maxPairs pairs ≤ M →
      checkPairList C n order basis (basis.map (leading order)) (2 * M + 1)
          (basis.map (packPoly (2 * M + 1))) table pairs =
        Certificate.checkPairList C n order basis (basis.map (leading order)) table pairs
  | _, [], _ => rfl
  | table, .reduce i j quotients :: pairs, h => by
    simp only [maxPairs, Nat.max_le] at h
    simp only [checkPairList, Certificate.checkPairList, checkPair_reduce C hb table i j h.1]
    cases Certificate.checkPair C n order basis (basis.map (leading order)) table (.reduce i j quotients) with
    | none => rfl
    | some t => exact checkPairList_eq hb t pairs h.2
  | table, .chain i j k :: pairs, h => by
    simp only [maxPairs] at h
    simp only [checkPairList, Certificate.checkPairList, checkPair]
    cases Certificate.checkPair C n order basis (basis.map (leading order)) table (.chain i j k) with
    | none => rfl
    | some t => exact checkPairList_eq hb t pairs h
  | table, .divide i j steps :: pairs, h => by
    simp only [maxPairs] at h
    simp only [checkPairList, Certificate.checkPairList, checkPair]
    cases Certificate.checkPair C n order basis (basis.map (leading order)) table (.divide i j steps) with
    | none => rfl
    | some t => exact checkPairList_eq hb t pairs h

/-- The packed S-pair check is the list S-pair check. -/
theorem checkPairs_eq (n : Nat) (order : TermOrder) (basis : Array Polynomial) (pairs : List Pair) :
    checkPairs C n order basis pairs = Certificate.checkPairs C n order basis pairs := by
  simp only [checkPairs, Certificate.checkPairs, bound, start, final]
  cases hc : basis.toList.all (C.isCanonical n) with
  | false => rfl
  | true =>
    have hb : ∀ (k : Nat) (g : Polynomial), basis[k]? = some g →
        Small n (Nat.max (maxPolys basis.toList) (maxPairs pairs)) g := by
      intro k g hk
      have hm : g ∈ basis.toList := by
        obtain ⟨hk', rfl⟩ := Array.getElem?_eq_some_iff.mp hk
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hk')
      exact small_of (List.all_eq_true.mp hc g hm)
        (Nat.le_trans (maxPoly_le_maxPolys hm) (Nat.le_max_left _ _))
    simp only [Bool.true_and]
    rw [checkPairList_eq C hb 0 pairs (Nat.le_max_right _ _)]
    rfl

/-- Compiled code runs the dispatching check `Certificate.pairs` (native for
digit codes on its range), which the packed check equals. -/
@[csimp] theorem checkPairs_csimp : @checkPairs = @Certificate.pairs := by
  funext C n order basis pairs
  rw [checkPairs_eq, Certificate.pairs_eq]

end Correspondence

end Hex.Groebner.Certificate.Packed
