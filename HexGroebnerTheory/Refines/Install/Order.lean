/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeInstall
public import HexGroebner.Monomial
public import HexGroebnerTheory.CertificateOrder

@[expose] public section

/-! Agreement and order codes for the Gebauer–Möller installation plan.

`plan_eq`: the dispatching plan `Native.Install.plan` (native frame when enabled
and admitted, otherwise the reference) equals the portable `planWith` under the
strict order `less order`. `less_eq_cmp`: the order codes 0, 1, 2 of `less` are
the strict lex, grlex and grevlex orders `TermOrder.cmp` on exponent arrays of
equal length. Also: exponent arrays as `Hex.Mono`, the executable divisibility
test `divides`, and the facts that in any monomial order a divisor is not
above its multiple and a proper divisor is below it. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

theorem planWith_status (less : Array Nat → Array Nat → Bool) (width arity count new : Nat)
    (arena metadata : ByteArray) (leads ids : Array Nat) :
    (planWith less width arity count new arena metadata leads ids).status ≠ 3 := by
  unfold planWith
  split <;> simp

/-- The bounded native frame is the reference plan on admitted geometry. -/
theorem scan_eq (order width : UInt8) (arity count new : UInt64) (arena metadata : ByteArray)
    (leads ids : Array Nat) :
    scan order width arity count new arena metadata leads ids =
      scanPortable order width arity count new arena metadata leads ids := rfl

/-- **Agreement**: the dispatching plan, native or portable, is the reference
plan `planWith` under the strict order `less order`. -/
theorem plan_eq (native : Bool) (order : UInt8) (width arity count new : Nat)
    (arena metadata : ByteArray) (leads ids : Array Nat) :
    plan native order width arity count new arena metadata leads ids =
      planWith (less order) width arity count new arena metadata leads ids := by
  unfold plan
  by_cases h : (native && admitted width arity count leads.size && decide (new < count)) = true
  · rw [ite_eq_left h, scan_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, ha⟩, hn⟩ := h
    have hb : width < 256 ∧ arity < 18446744073709551616 ∧ count < 18446744073709551616 := by
      simp only [admitted, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
      omega
    have hw : width.toUInt8.toNat = width := by simp [Nat.mod_eq_of_lt hb.1]
    have har : arity.toUInt64.toNat = arity := by simp [Nat.mod_eq_of_lt hb.2.1]
    have hc : count.toUInt64.toNat = count := by simp [Nat.mod_eq_of_lt hb.2.2]
    have hnw : new.toUInt64.toNat = new := by simp [Nat.mod_eq_of_lt (Nat.lt_trans hn hb.2.2)]
    simp only [scanPortable, planReference, hw, har, hc, hnw, ha, ite_true]
    split <;> simp_all [planWith_status]
  · rw [ite_eq_right h]; simp [planReference]

/-! Order codes. -/

/-- An early-exit loop returning the first hit is `List.find?`. -/
theorem forIn_find {β : Type} (l : List Nat) (c : Nat → Bool) (v : Nat → β) :
    (forIn (m := Id) l ((none : Option β), ()) fun k _ =>
        if c k = true then pure (ForInStep.done (some (v k), ())) else pure (ForInStep.yield (none, ()))) =
      ((l.find? c).map v, ()) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, List.find?_cons]
    by_cases h : c a = true
    · simp [h]; rfl
    · simp [h, ih]

/-- The first differing position decides a lexicographic comparison. -/
theorem firstDiff (r : Nat → Nat → Bool) (c : Nat → Nat → Ordering)
    (hc : ∀ a b, c a b = if a = b then .eq else if r a b then .lt else .gt) :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (((List.range xs.length).find? fun k => xs[k]! != ys[k]!).map fun k => r xs[k]! ys[k]!).getD false =
        (List.compareLex c xs ys == .lt)
  | [], [], _ => by simp [List.compareLex_nil_nil]
  | a :: as, b :: bs, h => by
    have ih := firstDiff r c hc as bs (by simpa using h)
    simp only [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map,
      List.compareLex_cons_cons, hc]
    by_cases hab : a = b
    · subst hab
      simp only [List.getElem!_cons_zero, bne_self_eq_false, Option.map_map, ite_true,
        Ordering.eq_then]
      rw [← ih]
      congr 2
    · have : (a != b) = true := by simpa using hab
      simp [this, hab]
      split <;> simp_all

private theorem sum_foldl (x : Array Nat) : Array.foldl (fun a b => a + b) 0 x = x.toList.sum := by
  simp [← Array.foldl_toList, List.sum_eq_foldl]

/-- The exponent vector of an array, read at arity `n`. -/
def monoOf (n : Nat) (x : Array Nat) : Hex.Mono n :=
  Hex.MvPoly.Kernel.mono n x.toList

private theorem lexPart (x y : Array Nat) (h : x.size = y.size) :
    (((List.range x.size).find? fun k => x[k]! != y[k]!).map fun k => decide (x[k]! < y[k]!)).getD false =
      (Hex.MvPoly.Kernel.expCmp x.toList y.toList == .lt) := by
  rw [Hex.MvPoly.Kernel.expCmp_eq_compare, List.compare_eq_compareLex]
  have := firstDiff (fun a b => decide (a < b)) compare (fun a b => by
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · simp [h, Nat.ne_of_lt h, Nat.compare_eq_lt.mpr h]
    · simp
    · simp [Nat.ne_of_gt h, Nat.not_lt_of_gt h, Nat.compare_eq_gt.mpr h])
    x.toList y.toList (by simpa using h)
  simp only [Array.getElem!_toList, Array.length_toList] at this
  exact this

private theorem revPart (x y : Array Nat) (h : x.size = y.size) :
    (((List.range x.size).find? fun k => x[x.size - 1 - k]! != y[x.size - 1 - k]!).map
        fun k => decide (y[x.size - 1 - k]! < x[x.size - 1 - k]!)).getD false =
      (List.compareLex (fun a b : Nat => Ord.compare b a) x.toList.reverse y.toList.reverse == .lt) := by
  have := firstDiff (fun a b => decide (b < a)) (fun a b : Nat => Ord.compare b a) (fun a b => by
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · simp [Nat.ne_of_lt h, Nat.not_lt_of_gt h, Nat.compare_eq_gt.mpr h]
    · simp
    · simp [h, Nat.ne_of_gt h, Nat.compare_eq_lt.mpr h])
    x.toList.reverse y.toList.reverse (by simpa using h)
  have hrev (z : Array Nat) (hz : z.size = x.size) (k : Nat) (hk : k < x.size) :
      z.toList.reverse[k]! = z[x.size - 1 - k]! := by
    rw [getElem!_pos z.toList.reverse k (by simp; omega), getElem!_pos z _ (by omega)]
    simp [List.getElem_reverse, hz]
  simp only [List.length_reverse, Array.length_toList] at this
  rw [← this]
  congr 1
  rw [List.find?_congr (p₂ := fun k => x.toList.reverse[k]! != y.toList.reverse[k]!) rfl
    (fun k hk => by
      have hk : k < x.size := by simpa using hk
      rw [hrev x rfl k hk, hrev y h.symm k hk])]
  rcases hf : List.find? (fun k => x.toList.reverse[k]! != y.toList.reverse[k]!) (List.range x.size)
    with _ | k
  · rfl
  · have hk : k < x.size := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.map_some, hrev x rfl k hk, hrev y h.symm k hk]

theorem less_lex_eq (x y : Array Nat) (h : x.size = y.size) :
    less 0 x y = (Hex.Groebner.Certificate.compare .lex x.toList y.toList == .lt) := by
  unfold less
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ← List.range_eq_range', Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_iff_eq,
    show ((0 : UInt8) = 2) ↔ False by decide]
  change _ = (Hex.MvPoly.Kernel.expCmp x.toList y.toList == .lt)
  rw [← lexPart x y h, Id.run, forIn_find]
  cases Option.map _ _ <;> rfl

private theorem then_lt (a b : Nat) (o : Ordering) :
    ((compare a b).then o == .lt) = if a != b then decide (a < b) else (o == .lt) := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · simp [h, Nat.ne_of_lt h, Nat.compare_eq_lt.mpr h]
  · simp
  · simp [Nat.ne_of_gt h, Nat.not_lt_of_gt h, Nat.compare_eq_gt.mpr h]

theorem less_grlex_eq (x y : Array Nat) (h : x.size = y.size) :
    less 1 x y = (Hex.Groebner.Certificate.compare .grlex x.toList y.toList == .lt) := by
  unfold less
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ← List.range_eq_range', Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, sum_foldl]
  simp only [beq_iff_eq, show ((1 : UInt8) = 2) ↔ False by decide,
    show ((1 : UInt8) != 0) = true by decide, ite_false]
  change _ = ((compare x.toList.sum y.toList.sum).then
    (Hex.MvPoly.Kernel.expCmp x.toList y.toList) == .lt)
  rw [then_lt, ← lexPart x y h]
  by_cases hs : (x.toList.sum != y.toList.sum) = true
  · simp only [hs, ite_true]; rfl
  · simp only [hs, ite_true, Bool.false_eq_true, ite_false]
    rw [Id.run, forIn_find]
    cases Option.map _ _ <;> rfl

theorem less_grevlex_eq (x y : Array Nat) (h : x.size = y.size) :
    less 2 x y = (Hex.Groebner.Certificate.compare .grevlex x.toList y.toList == .lt) := by
  unfold less
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ← List.range_eq_range', Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, sum_foldl]
  simp only [beq_self_eq_true, show ((2 : UInt8) != 0) = true by decide, ite_true]
  change _ = ((compare x.toList.sum y.toList.sum).then
    (List.compareLex (fun a b : Nat => Ord.compare b a) x.toList.reverse y.toList.reverse) == .lt)
  rw [then_lt, ← revPart x y h]
  by_cases hs : (x.toList.sum != y.toList.sum) = true
  · simp only [hs, ite_true]; rfl
  · simp only [hs, Bool.false_eq_true, ite_false]
    rw [Id.run, forIn_find]
    cases Option.map _ _ <;> rfl

/-- **Order codes**: `less 0`, `less 1` and `less 2` are the strict lex, grlex
and grevlex orders `TermOrder.cmp` on exponent arrays of the same arity. -/
theorem less_eq_cmp {n : Nat} (x y : Array Nat) (hx : x.size = n) (hy : y.size = n) :
    less 0 x y = (Hex.Groebner.TermOrder.lex.cmp n (monoOf n x) (monoOf n y) == .lt) ∧
    less 1 x y = (Hex.Groebner.TermOrder.grlex.cmp n (monoOf n x) (monoOf n y) == .lt) ∧
    less 2 x y = (Hex.Groebner.TermOrder.grevlex.cmp n (monoOf n x) (monoOf n y) == .lt) := by
  have hxy : x.size = y.size := hx.trans hy.symm
  have hx' : x.toList.length = n := by simpa using hx
  have hy' : y.toList.length = n := by simpa using hy
  simp only [monoOf, ← HexGroebnerTheory.Certificate.compare_mono _ hx' hy']
  exact ⟨less_lex_eq x y hxy, less_grlex_eq x y hxy, less_grevlex_eq x y hxy⟩

/-! Exponent arrays as monomials. -/

theorem getElem_monoOf {n : Nat} (x : Array Nat) (i : Nat) (hi : i < n) :
    (monoOf n x)[i] = x[i]! := by
  simp only [monoOf, Hex.MvPoly.Kernel.mono, Hex.Vector.getElem_ofFn', List.getD_eq_getElem?_getD,
    Array.getElem?_toList, getElem!_def]
  cases x[i]? <;> rfl

theorem monoOf_inj {n : Nat} {x y : Array Nat} (hx : x.size = n) (hy : y.size = n)
    (h : monoOf n x = monoOf n y) : x = y := by
  apply Array.ext (hx.trans hy.symm)
  intro i h1 h2
  have := congrArg (fun v : Hex.Mono n => v[i]'(hx ▸ h1)) h
  simp only [getElem_monoOf _ i (hx ▸ h1)] at this
  rwa [getElem!_pos x i h1, getElem!_pos y i h2] at this

theorem divides_eq_true {x y : Array Nat} :
    divides x y = true ↔ ∀ i < x.size, x[i]! ≤ y[i]! := by
  unfold divides
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ← List.range_eq_range', Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [show (∀ i < x.size, x[i]! ≤ y[i]!) ↔ ∀ i ∈ List.range x.size, x[i]! ≤ y[i]! by simp]
  generalize List.range x.size = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : y[a]! < x[a]!
    · simp only [h, ite_true]
      constructor
      · intro h'; simp at h'
      · intro h'; omega
    · simp only [h, ite_false]
      rw [← ih]
      constructor
      · intro h'; exact ⟨by omega, h'⟩
      · intro h'; exact h'.2

section Monomial
variable {n : Nat} (cmp : Hex.Mono n → Hex.Mono n → Ordering) [Hex.IsMonomialOrder cmp]

/-- A divisor is not above its multiple. -/
theorem cmp_ne_gt_of_divides {x y : Array Nat} (hx : x.size = n)
    (h : divides x y = true) : cmp (monoOf n x) (monoOf n y) ≠ .gt := by
  have hd := divides_eq_true.1 h
  let c : Hex.Mono n := Hex.Vector.ofFn' fun i => y[i.val]! - x[i.val]!
  have hy : monoOf n y = Hex.Mono.mul c (monoOf n x) := by
    apply Vector.ext
    intro i hi
    have := hd i (by omega)
    simp only [Hex.Mono.mul, c, Hex.Vector.getElem_ofFn', Fin.getElem_fin, getElem_monoOf _ i hi]
    omega
  have hm := Hex.IsMonomialOrder.mul_mono (cmp := cmp) Hex.Mono.zero c (monoOf n x)
  rw [Hex.Mono.zero_mul] at hm
  rw [hy, ← hm]
  exact Hex.IsMonomialOrder.zero_le c

/-- A proper divisor is below its multiple. -/
theorem cmp_lt_of_divides {x y : Array Nat} (hx : x.size = n) (hy : y.size = n)
    (h : divides x y = true) (hne : x ≠ y) : cmp (monoOf n x) (monoOf n y) = .lt := by
  have h1 := cmp_ne_gt_of_divides cmp hx h
  cases hc : cmp (monoOf n x) (monoOf n y)
  · rfl
  · exact absurd (monoOf_inj hx hy (Std.LawfulEqCmp.eq_of_compare hc)) hne
  · exact absurd hc h1

end Monomial

/-- `less` is the strict part of the monomial order `cmp` on exponent arrays of
length `arity`. -/
def Agrees (less : Array Nat → Array Nat → Bool) (arity : Nat)
    (cmp : Hex.Mono arity → Hex.Mono arity → Ordering) : Prop :=
  ∀ x y, x.size = arity → y.size = arity → less x y = (cmp (monoOf arity x) (monoOf arity y) == .lt)

/-- The order codes agree with the named orders. -/
theorem agrees_lex (n : Nat) : Agrees (less 0) n (Hex.Groebner.TermOrder.lex.cmp n) :=
  fun x y hx hy => (less_eq_cmp x y hx hy).1

theorem agrees_grlex (n : Nat) : Agrees (less 1) n (Hex.Groebner.TermOrder.grlex.cmp n) :=
  fun x y hx hy => (less_eq_cmp x y hx hy).2.1

theorem agrees_grevlex (n : Nat) : Agrees (less 2) n (Hex.Groebner.TermOrder.grevlex.cmp n) :=
  fun x y hx hy => (less_eq_cmp x y hx hy).2.2

end HexGroebnerTheory.Refines.Install
