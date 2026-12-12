/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Basic
public import HexGroebnerTheory.CertificateOrder
import all HexGroebner.Monomial
import all HexGroebner.Native
import all HexGroebner.Packed
import all HexGroebner.PackedWord

public section

/-! Packed monomial comparison is the named term order on exponent vectors.

For a coherent table, `MonomialTable.compare` agrees with `TermOrder.cmp` on the
identifiers' exponent vectors for lex, grlex, grevlex and block orders (`compare_eq`),
through both the native packed scan and its portable fallback. The equality holds in
the Lean model for every identifier, since reads past the arena are zero on both sides;
compiled code may report a bounds panic on such reads, so runtime callers pass arena
identifiers. Strict, non-strict and equality results
transport to the context's Mathlib monomial order. `TermOrder.compareExponents`
agrees with `TermOrder.cmp` on interchange arrays of the arity, and `exponentsAt`
decodes an identifier to its exponent vector.

The `Scan` namespace holds the loop-level facts shared with the divisibility proofs:
`for` loops with early return are `List.find?`, and the native comparison reads the
same little-endian exponents as `MonomialTable.exponent`. -/


namespace HexGroebnerTheory.Refines
open Hex Hex.Groebner

local instance : LawfulBEq BaseOrder where
  rfl {a} := by cases a <;> rfl
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace Scan

theorem forIn_find {β : Type} (L : List Nat) (P : Nat → Prop) [DecidablePred P] (v : Nat → β) :
    (forIn (m := Id) L ((none : Option β), ()) fun k (_ : Option β × Unit) =>
      if P k then pure (ForInStep.done (some (v k), ())) else pure (ForInStep.yield (none, ()))) =
      pure ((L.find? fun k => decide (P k)).map v, ()) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases h : P k
    · simp [List.forIn_cons, h]
    · simp [List.forIn_cons, h, ih]

theorem find_compareLex (L : List Nat) (u w : Nat → Nat) (c : Nat → Nat → Ordering)
    (hc : ∀ a b, c a b = .eq ↔ a = b) :
    ((L.find? fun k => decide ¬ u k = w k).map fun k => c (u k) (w k)).getD .eq =
      List.compareLex c (L.map u) (L.map w) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases h : u k = w k
    · have : c (u k) (w k) = .eq := (hc _ _).mpr h
      rw [List.map_cons, List.map_cons, List.compareLex_cons_cons, this, Ordering.eq_then, ← ih]
      simp only [List.find?_cons, h, not_true, decide_false]
    · have : c (u k) (w k) ≠ .eq := fun e => h ((hc _ _).mp e)
      simp only [List.find?_cons, h, decide_not, decide_false, Bool.not_false, Option.map_some,
        Option.getD_some, List.map_cons, List.compareLex_cons_cons]
      cases hck : c (u k) (w k) <;> simp_all

/-- Exponents `x start, …, x (stop - 1)` of a variable block. -/
@[expose] def seg (x : Nat → Nat) (start stop : Nat) : List Nat := (List.range' start (stop - start)).map x

theorem seg_shift (x : Nat → Nat) (s t : Nat) :
    (List.range' 0 (t - s)).map (fun k => x (s + k)) = seg x s t := by
  apply List.ext_getElem <;> simp [seg]

theorem seg_reverse (x : Nat → Nat) (s t : Nat) :
    (List.range' 0 (t - s)).map (fun k => x (t - 1 - k)) = (seg x s t).reverse := by
  apply List.ext_getElem
  · simp [seg]
  · intro i h1 h2
    simp [seg] at h1 ⊢
    congr 1
    omega

theorem foldl_sum (L : List Nat) (x y : Nat → Nat) (a b : Nat) :
    List.foldl (fun (s : Nat × Nat) i => (s.1 + x i, s.2 + y i)) (a, b) L =
      (a + (L.map x).sum, b + (L.map y).sum) := by
  induction L generalizing a b with
  | nil => simp
  | cons k L ih => simp [ih]; omega

end Scan

open Scan

/-- The packed comparison of one variable block is the certificate component comparison
of its exponent lists. -/
theorem compareOn_eq (order : BaseOrder) (x y : Nat → Nat) (s t : Nat) :
    order.compareOn x y s t = Certificate.baseCompare order (seg x s t) (seg y s t) := by
  have hc : ∀ a b : Nat, compare a b = .eq ↔ a = b := fun _ _ => compare_eq_iff_eq
  have hc' : ∀ a b : Nat, compare b a = .eq ↔ a = b := fun _ _ => compare_eq_iff_eq.trans eq_comm
  have lexKey := find_compareLex (List.range' 0 (t - s)) (fun k => x (s + k)) (fun k => y (s + k))
    compare hc
  have revKey := find_compareLex (List.range' 0 (t - s)) (fun k => x (t - 1 - k))
    (fun k => y (t - 1 - k)) (fun a b => compare b a) hc'
  simp only [seg_shift, seg_reverse] at lexKey revKey
  have hsum (z : Nat → Nat) : (List.map z (List.range' s (t - s))).sum = (seg z s t).sum := rfl
  cases order <;>
  simp only [BaseOrder.compareOn, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    forIn_find, bne_self_eq_false, beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true,
    reduceCtorEq, bne_iff_ne, beq_iff_eq, ne_eq, not_false_eq_true,
    List.forIn_pure_yield_eq_foldl, pure_bind, foldl_sum, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Nat.zero_add, hsum, Certificate.baseCompare, MvPoly.Kernel.expCmp_eq_compare,
    List.compare_eq_compareLex]
  · split <;> rename_i heq <;> simp only [heq] at lexKey <;> exact (by simpa using lexKey)
  · split
    · rename_i h; simp [Ordering.then]
    · rename_i h
      simp only [not_not] at h
      rw [h, Ordering.eq_then]
      split <;> rename_i heq <;> simp only [heq] at lexKey <;> exact (by simpa using lexKey)
  · split
    · rename_i h; simp [Ordering.then]
    · rename_i h
      simp only [not_not] at h
      rw [h, Ordering.eq_then]
      split <;> rename_i heq <;> simp only [heq] at revKey <;> exact (by simpa using revKey)

namespace Scan

theorem seg_take (x : Nat → Nat) (s t k : Nat) : (seg x s t).take k = seg x s (s + min k (t - s)) := by
  apply List.ext_getElem
  · simp [seg]
  · intro i h1 h2; simp [seg]

theorem seg_drop (x : Nat → Nat) (s t k : Nat) : (seg x s t).drop k = seg x (s + min k (t - s)) t := by
  apply List.ext_getElem
  · simp [seg]; omega
  · intro i h1 h2; simp [seg] at h1 h2 ⊢; congr 1; omega

theorem seg_empty (x : Nat → Nat) {s t : Nat} (h : t ≤ s) : seg x s t = [] := by
  simp [seg, show t - s = 0 by omega]

theorem then_eq_ite (d e : Ordering) : (if (d != .eq) = true then d else e) = d.then e := by
  cases d <;> rfl

theorem run_ite (c : Bool) (p q : Ordering) :
    (if c = true then (pure p : Id Ordering) else pure q).run = if c = true then p else q := by
  cases c <;> rfl

theorem baseCompare_nil (order : BaseOrder) : Certificate.baseCompare order [] [] = .eq := by
  cases order <;> rfl

theorem blocks_loop (blocks : List (BaseOrder × Nat)) (rest : BaseOrder) (n : Nat)
    (x y : Nat → Nat) (start : Nat) :
    (do
      let __s ←
        forIn blocks ((none : Option Ordering), start) fun (b : BaseOrder × Nat) (__s : Option Ordering × Nat) =>
            if __s.2 ≥ n then pure (ForInStep.done (none, __s.2))
            else
              if (b.1.compareOn x y __s.2 (__s.2 + min b.2 (n - __s.2)) != Ordering.eq) = true then
                pure (ForInStep.done (some (b.1.compareOn x y __s.2 (__s.2 + min b.2 (n - __s.2))), __s.2))
              else pure (ForInStep.yield (none, __s.2 + min b.2 (n - __s.2)))
      match __s.1 with
        | some r => pure r
        | none =>
          if (rest.compareOn x y __s.2 n != Ordering.eq) = true then pure (rest.compareOn x y __s.2 n)
          else pure (BaseOrder.lex.compareOn x y 0 n) : Id Ordering).run =
    Certificate.blockCompare (seg x 0 n) (seg y 0 n) blocks rest (n - start)
      (seg x start n) (seg y start n) := by
  have hlex : BaseOrder.lex.compareOn x y 0 n = MvPoly.Kernel.expCmp (seg x 0 n) (seg y 0 n) := by
    rw [compareOn_eq]; rfl
  induction blocks generalizing start with
  | nil =>
    simp only [List.forIn_nil, pure_bind]
    rw [run_ite, then_eq_ite, compareOn_eq, hlex]
    rfl
  | cons b blocks ih =>
    obtain ⟨order, size⟩ := b
    by_cases hs : start ≥ n
    · simp only [List.forIn_cons, hs, ite_true, pure_bind]
      rw [compareOn_eq, seg_empty x hs, seg_empty y hs, baseCompare_nil]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hlex]
      simp [Certificate.blockCompare, show n - start = 0 by omega]
    · have hk : min (min size (n - start)) (n - start) = min size (n - start) := by omega
      simp only [List.forIn_cons, hs, ite_false]
      rw [compareOn_eq]
      simp only [Certificate.blockCompare, show ¬ n - start = 0 by omega, ite_false, seg_take,
        seg_drop, hk, show n - start - min size (n - start) = n - (start + min size (n - start)) by omega]
      cases hd : Certificate.baseCompare order (seg x start (start + min size (n - start)))
          (seg y start (start + min size (n - start)))
      · rfl
      · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind, Ordering.eq_then]
        exact ih _
      · rfl

end Scan

/-- The packed block comparison is the certificate block comparison of the exponent lists. -/
theorem compareBlocksOn_eq (blocks : List (BaseOrder × Nat)) (rest : BaseOrder) (n : Nat)
    (x y : Nat → Nat) :
    TermOrder.compareBlocksOn blocks rest n x y =
      Certificate.blockCompare (seg x 0 n) (seg y 0 n) blocks rest n (seg x 0 n) (seg y 0 n) :=
  by
    have h := blocks_loop blocks rest n x y 0
    rw [Nat.sub_zero] at h
    unfold TermOrder.compareBlocksOn
    simp only [Id.run] at h ⊢
    convert h using 6
    rename_i p
    obtain ⟨_ | r, s⟩ := p <;> rfl

/-- The exponent list of an identifier is its packed exponent reads. -/
theorem vec_toList (T : MonomialTable) (n id : Nat) :
    (vec T n id).toList = seg (fun i => (T.exponent id i).toNat) 0 n := by
  apply List.ext_getElem <;> simp [vec, seg]

namespace Scan

theorem or_shift (a b k : Nat) (ha : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]; omega

theorem shift_mod (b k : Nat) (h : b * 2 ^ k < 2 ^ 64) : b <<< k % 2 ^ 64 = b * 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

end Scan

/-- A packed exponent read is the little-endian byte read of the native comparison. -/
theorem read_toNat (w : Width) (data : ByteArray) (idx : Nat) :
    (Packed.read w data idx).toNat = Native.read data w.bytes (idx * w.bytes) := by
  cases w <;> simp only [Packed.read, Native.read, Width.bytes, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod]
  · omega
  · have h0 := (data[idx * 2]!).toNat_lt
    have h1 := (data[idx * 2 + 1]!).toNat_lt
    rw [shift_mod _ _ (by omega), or_shift _ _ _ (by omega)]
    simp only [Nat.reducePow]
    omega
  · have h0 := (data[idx * 4]!).toNat_lt
    have h1 := (data[idx * 4 + 1]!).toNat_lt
    have h2 := (data[idx * 4 + 2]!).toNat_lt
    have h3 := (data[idx * 4 + 3]!).toNat_lt
    rw [shift_mod _ _ (by omega), shift_mod _ _ (by omega), shift_mod _ _ (by omega),
      or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]
    simp only [Nat.reducePow, Nat.add_assoc, Nat.reduceAdd]
    omega

namespace Scan

theorem bytes_toUInt8 (w : Width) : w.bytes.toUInt8.toNat = w.bytes := by
  cases w <;> rfl

/-- Byte encoding of an `Ordering` used by the native comparison. -/
@[expose] def code : Ordering → UInt8
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- Lexicographic comparison of the exponents read by `x`, `y` at arity `n`, in
variable order or, when `reverse`, in reverse variable order with reversed
inequality: the tie-breaks of lex/grlex and grevlex. -/
@[expose] def scan (reverse : Bool) (x y : Nat → Nat) (n : Nat) : Ordering :=
  if reverse then List.compareLex (fun p q => compare q p) (seg x 0 n).reverse (seg y 0 n).reverse
  else List.compareLex compare (seg x 0 n) (seg y 0 n)

theorem find_code (o : Option Nat) (v : Nat → UInt8) (f : Nat → Ordering)
    (h : ∀ k, o = some k → v k = code (f k)) :
    (o.map v).getD 1 = code ((o.map f).getD .eq) := by
  cases o with
  | none => rfl
  | some k => simp [h k rfl]

theorem portable_eq (reverse : Bool) (w : Width) (n a b : Nat) (data : ByteArray) :
    Native.Monomial.comparePortable (if reverse then 1 else 0) w.bytes.toUInt8 n a b data = 3 ∨
    Native.Monomial.comparePortable (if reverse then 1 else 0) w.bytes.toUInt8 n a b data =
      code (scan reverse (fun i => Native.read data w.bytes ((a * n + i) * w.bytes))
        (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) n) := by
  unfold Native.Monomial.comparePortable
  have h02 : ((0 : UInt8) = 2) = False := by decide
  have h01 : ((0 : UInt8) = 1) = False := by decide
  have h12 : ((1 : UInt8) = 2) = False := by decide
  have h11 : ((1 : UInt8) = 1) = True := by decide
  cases reverse <;>
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true,
    bne_iff_ne, beq_iff_eq, ne_eq, pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, h02, h01, h12,
    bytes_toUInt8, forIn_find]
  · split
    · exact .inl rfl
    split
    · subst n; exact .inr (by simp [scan, seg]; rfl)
    split
    · exact .inl rfl
    refine .inr ?_
    have key := find_code (List.find? (fun k => decide ¬Native.read data w.bytes ((a * n + k) * w.bytes) =
        Native.read data w.bytes ((b * n + k) * w.bytes)) (List.range' 0 n))
      (fun k => if Native.read data w.bytes ((a * n + k) * w.bytes) <
        Native.read data w.bytes ((b * n + k) * w.bytes) then 0 else 2)
      (fun k => compare (Native.read data w.bytes ((a * n + k) * w.bytes))
        (Native.read data w.bytes ((b * n + k) * w.bytes))) (fun k hk => by
          have := List.find?_some hk
          simp only [decide_eq_true_eq] at this
          simp only [compare, compareOfLessAndEq, this, ite_false]
          split <;> rfl)
    rw [find_compareLex _ _ _ _ (fun _ _ => compare_eq_iff_eq)] at key
    have hs : scan false (fun i => Native.read data w.bytes ((a * n + i) * w.bytes))
        (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) n =
        List.compareLex compare ((List.range' 0 n).map fun k => Native.read data w.bytes ((a * n + k) * w.bytes))
          ((List.range' 0 n).map fun k => Native.read data w.bytes ((b * n + k) * w.bytes)) := by
      simp [scan, seg]
    rw [hs, ← key]
    split <;> rename_i heq <;> rw [heq] <;> rfl
  · split
    · exact .inl rfl
    split
    · subst n; exact .inr (by simp [scan, seg]; rfl)
    split
    · exact .inl rfl
    refine .inr ?_
    have key := find_code (List.find? (fun k => decide ¬Native.read data w.bytes ((a * n + (n - 1 - k)) * w.bytes) =
        Native.read data w.bytes ((b * n + (n - 1 - k)) * w.bytes)) (List.range' 0 n))
      (fun k => if Native.read data w.bytes ((b * n + (n - 1 - k)) * w.bytes) <
        Native.read data w.bytes ((a * n + (n - 1 - k)) * w.bytes) then 0 else 2)
      (fun k => compare (Native.read data w.bytes ((b * n + (n - 1 - k)) * w.bytes))
        (Native.read data w.bytes ((a * n + (n - 1 - k)) * w.bytes))) (fun k hk => by
          have := List.find?_some hk
          simp only [decide_eq_true_eq] at this
          simp only [compare, compareOfLessAndEq, Ne.symm this, ite_false]
          split <;> rfl)
    rw [find_compareLex (List.range' 0 n) (fun k => Native.read data w.bytes ((a * n + (n - 1 - k)) * w.bytes))
      (fun k => Native.read data w.bytes ((b * n + (n - 1 - k)) * w.bytes)) (fun p q => compare q p)
      (fun _ _ => compare_eq_iff_eq.trans eq_comm)] at key
    have hs : scan true (fun i => Native.read data w.bytes ((a * n + i) * w.bytes))
        (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) n =
        List.compareLex (fun p q => compare q p)
          ((List.range' 0 n).map fun k => Native.read data w.bytes ((a * n + (n - 1 - k)) * w.bytes))
          ((List.range' 0 n).map fun k => Native.read data w.bytes ((b * n + (n - 1 - k)) * w.bytes)) := by
      have h1 := seg_reverse (fun i => Native.read data w.bytes ((a * n + i) * w.bytes)) 0 n
      have h2 := seg_reverse (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) 0 n
      simp only [Nat.sub_zero] at h1 h2
      simp only [scan, ite_true, h1, h2]
    rw [hs, ← key]
    split <;> rename_i heq <;> rw [heq] <;> rfl

theorem native_compare {reverse : Bool} {w : Width} {n a b : Nat} {data : ByteArray} {r : Ordering}
    (h : Native.Monomial.compare reverse w.bytes.toUInt8 n a b data = some r) :
    r = scan reverse (fun i => Native.read data w.bytes ((a * n + i) * w.bytes))
      (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) n := by
  unfold Native.Monomial.compare at h
  rw [Native.Monomial.compareCode_eq] at h
  rcases portable_eq reverse w n a b data with h3 | hc
  · rw [show (if reverse then (1 : UInt8) else 0) = if reverse = true then 1 else 0 from rfl, h3] at h
    simp only [show ((3 : UInt8) == 0) = false by decide, show ((3 : UInt8) == 1) = false by decide,
      show ((3 : UInt8) == 2) = false by decide, Bool.false_eq_true, ite_false, reduceCtorEq] at h
  · rw [show (if reverse then (1 : UInt8) else 0) = if reverse = true then 1 else 0 from rfl, hc] at h
    revert h
    cases scan reverse (fun i => Native.read data w.bytes ((a * n + i) * w.bytes))
      (fun i => Native.read data w.bytes ((b * n + i) * w.bytes)) n <;>
    simp [code] <;> exact fun h => h.symm

theorem read_zero (data : ByteArray) (w off : Nat) (h : data.size ≤ off) :
    Native.read data w off = 0 := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read, ih (off + 1) (by omega)]
    rw [getElem!_neg _ _ (by simpa using Nat.not_lt.mpr h)]
    rfl

end Scan

/-- Exponent reads past the arena are zero. -/
theorem exponent_zero {T : MonomialTable} {n : Nat} (hT : Coherent T n) {a : Nat}
    (ha : T.count ≤ a) (i : Nat) : T.exponent a i = 0 := by
  apply UInt64.toNat_inj.mp
  rw [MonomialTable.exponent, read_toNat, read_zero]
  · rfl
  · rw [hT.exponents, hT.arity]
    exact Nat.mul_le_mul_right _ (by nlinarith)

namespace Scan

theorem read64_zero (data : ByteArray) (off : Nat) (h : data.size ≤ off) :
    Packed.read64 data off = 0 := by
  unfold Packed.read64
  repeat rw [getElem!_neg _ _ (by simp; omega)]
  rfl

theorem sum_vec (T : MonomialTable) (n id : Nat) :
    ∑ i : Fin n, (vec T n id)[i] = (seg (fun i => (T.exponent id i).toNat) 0 n).sum := by
  rw [← vec_toList, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

end Scan

/-- Cached degrees are exponent sums for every identifier; past the arena both are zero. -/
theorem Coherent.degree_eq {T : MonomialTable} {n : Nat} (hT : Coherent T n) (a : Nat) :
    T.degree a = (seg (fun i => (T.exponent a i).toNat) 0 n).sum := by
  by_cases ha : a < T.count
  · rw [hT.degree a ha, sum_vec]
  · have hz : seg (fun i => (T.exponent a i).toNat) 0 n = seg (fun _ => 0) 0 n := by
      apply List.ext_getElem
      · simp [seg]
      · intro i h1 h2
        simp only [seg, List.getElem_map, List.getElem_range']
        simp [seg] at h1
        rw [exponent_zero hT (by omega)]; rfl
    rw [hz, MonomialTable.degree, MonomialTable.metaWord, read64_zero]
    · simp [seg]
    · rw [hT.metadata]; omega

namespace Scan

theorem ucompare (x y : UInt64) : compare x y = compare x.toNat y.toNat := by
  simp only [compare, compareOfLessAndEq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]

theorem fallback_lex (x y : Nat → Nat) (n : Nat) :
    ((List.find? (fun k => decide ¬x k = y k) (List.range' 0 n)).map
      (fun k => compare (x k) (y k))).getD .eq = scan false x y n := by
  rw [find_compareLex _ _ _ _ (fun _ _ => compare_eq_iff_eq)]
  simp [scan, seg]

theorem fallback_rev (x y : Nat → Nat) (n : Nat) :
    ((List.find? (fun k => decide ¬x (n - 1 - k) = y (n - 1 - k)) (List.range' 0 n)).map
      (fun k => compare (y (n - 1 - k)) (x (n - 1 - k)))).getD .eq = scan true x y n := by
  rw [find_compareLex (List.range' 0 n) (fun k => x (n - 1 - k)) (fun k => y (n - 1 - k))
    (fun p q => compare q p) (fun _ _ => compare_eq_iff_eq.trans eq_comm)]
  have h1 := seg_reverse x 0 n
  have h2 := seg_reverse y 0 n
  simp only [Nat.sub_zero] at h1 h2
  simp only [scan, ite_true, h1, h2]

end Scan

/-- Packed comparison is the named order on the exponent vectors, for every order shape. -/
theorem compare_eq {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (a b : Nat) : T.compare order a b = order.cmp n (vec T n a) (vec T n b) := by
  by_cases hab : a = b
  · subst hab
    simp only [MonomialTable.compare, beq_self_eq_true, ite_true]
    exact (Std.ReflCmp.compare_self (cmp := order.cmp n)).symm
  have hdeg := hT.degree_eq
  obtain rfl := hT.arity
  have hX (c : Nat) : (fun i => Native.read T.exponents T.width.bytes ((c * T.arity + i) * T.width.bytes)) =
      fun i => (T.exponent c i).toNat := funext fun i => (read_toNat _ _ _).symm
  rw [← Certificate.compare_eq, vec_toList, vec_toList]
  unfold MonomialTable.compare
  cases order <;> simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    bne_self_eq_false, beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true,
    reduceCtorEq, bne_iff_ne, beq_iff_eq, ne_eq, not_false_eq_true, pure_bind,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← UInt64.toNat_inj, forIn_find,
    show (TermOrder.lex == TermOrder.grevlex) = false by decide,
    show (TermOrder.grlex == TermOrder.grevlex) = false by decide, ucompare, hab, hdeg]
  · have hr : Certificate.compare .lex (seg (fun i => (T.exponent a i).toNat) 0 T.arity)
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity) =
        scan false (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat) T.arity := by
      simp [Certificate.compare, Certificate.baseCompare, scan, MvPoly.Kernel.expCmp_eq_compare,
        List.compare_eq_compareLex]
    rw [hr]
    split
    · rename_i r heq
      rw [native_compare heq, hX, hX]; rfl
    · have key := fallback_lex (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat) T.arity
      split <;> rename_i heq <;> rw [heq] at key <;> exact key
  · have hr : Certificate.compare .grlex (seg (fun i => (T.exponent a i).toNat) 0 T.arity)
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity) =
        (compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
          (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum).then
        (scan false (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat) T.arity) := by
      simp [Certificate.compare, Certificate.baseCompare, scan, MvPoly.Kernel.expCmp_eq_compare,
        List.compare_eq_compareLex]
    rw [hr]
    by_cases hd : compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum = .eq
    · simp only [hd, not_true_eq_false, ite_false, Ordering.eq_then]
      split
      · rename_i r heq
        rw [native_compare heq, hX, hX]; rfl
      · have key := fallback_lex (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat)
          T.arity
        split <;> rename_i heq <;> rw [heq] at key <;> exact key
    · simp only [hd, not_false_eq_true, ite_true]
      revert hd
      cases compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum <;> intro hd
      · rfl
      · exact absurd rfl hd
      · rfl
  · have hr : Certificate.compare .grevlex (seg (fun i => (T.exponent a i).toNat) 0 T.arity)
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity) =
        (compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
          (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum).then
        (scan true (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat) T.arity) := by
      simp [Certificate.compare, Certificate.baseCompare, scan]
    rw [hr]
    by_cases hd : compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum = .eq
    · simp only [hd, not_true_eq_false, ite_false, Ordering.eq_then]
      split
      · rename_i r heq
        rw [native_compare heq, hX, hX]; rfl
      · have key := fallback_rev (fun i => (T.exponent a i).toNat) (fun i => (T.exponent b i).toNat)
          T.arity
        split <;> rename_i heq <;> rw [heq] at key <;> exact key
    · simp only [hd, not_false_eq_true, ite_true]
      revert hd
      cases compare (seg (fun i => (T.exponent a i).toNat) 0 T.arity).sum
        (seg (fun i => (T.exponent b i).toNat) 0 T.arity).sum <;> intro hd
      · rfl
      · exact absurd rfl hd
      · rfl
  · rename_i blocks rest _
    rw [compareBlocksOn_eq]
    simp only [Certificate.compare, seg, List.length_map, List.length_range', Nat.sub_zero]
    rfl

/-- Strict packed comparison in the context order is the transported Mathlib order. -/
theorem compare_lt {context : Context} {T : MonomialTable} (hT : Coherent T context.variables)
    (a b : Nat) :
    T.compare context.order a b = .lt ↔
      (order context).toSyn (mono T context.variables a) <
        (order context).toSyn (mono T context.variables b) := by
  rw [compare_eq hT]
  exact HexGroebnerTheory.compare_lt _ _ _

/-- Strict packed comparison in the context order, from the other side. -/
theorem compare_gt {context : Context} {T : MonomialTable} (hT : Coherent T context.variables)
    (a b : Nat) :
    T.compare context.order a b = .gt ↔
      (order context).toSyn (mono T context.variables b) <
        (order context).toSyn (mono T context.variables a) := by
  rw [← compare_lt hT, compare_eq hT, compare_eq hT]
  exact Std.OrientedCmp.gt_iff_lt

/-- Non-strict packed comparison in the context order is the transported Mathlib order. -/
theorem compare_le {context : Context} {T : MonomialTable} (hT : Coherent T context.variables)
    (a b : Nat) :
    (T.compare context.order a b).isLE ↔
      (order context).toSyn (mono T context.variables a) ≤
        (order context).toSyn (mono T context.variables b) := by
  rw [compare_eq hT]
  exact HexGroebnerTheory.compare_le _ _ _

/-- Packed comparison reports equality exactly for equal exponent vectors. -/
theorem compare_eq_iff_mono {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    (a b : Nat) : T.compare order a b = .eq ↔ mono T n a = mono T n b := by
  rw [compare_eq hT, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact HexMvPolyTheory.monoEquiv.injective.eq_iff.symm

/-- On arena identifiers, packed comparison reports equality exactly for equal identifiers. -/
theorem compare_eq_iff_id {T : MonomialTable} {n : Nat} (hT : Coherent T n) (order : TermOrder)
    {a b : Nat} (ha : a < T.count) (hb : b < T.count) : T.compare order a b = .eq ↔ a = b := by
  rw [compare_eq hT, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact ⟨hT.injective a ha b hb, fun h => h ▸ rfl⟩

namespace Scan

theorem seg_get (v : Array Nat) : seg (fun i => v[i]!) 0 v.size = v.toList := by
  apply List.ext_getElem
  · simp [seg]
  · intro i h1 h2
    simp [seg] at h1 ⊢
    simp [getElem!_pos v i h1]

end Scan

/-- Comparison of interchange exponent arrays of the arity is the named order. -/
theorem compareExponents_eq (order : TermOrder) {n : Nat} {x y : Array Nat} (hx : x.size = n)
    (hy : y.size = n) :
    order.compareExponents x y =
      order.cmp n (MvPoly.Kernel.mono n x.toList) (MvPoly.Kernel.mono n y.toList) := by
  have hlx : x.toList.length = n := by simpa using hx
  have hly : y.toList.length = n := by simpa using hy
  rw [← Certificate.compare_mono order hlx hly]
  have sx := seg_get x
  have sy := seg_get y
  rw [hx] at sx
  rw [hy] at sy
  cases order <;>
    simp only [TermOrder.compareExponents, compareOn_eq, compareBlocksOn_eq, hx, sx, sy,
      Certificate.compare, hlx]

/-- Interchange decoding of an identifier is its exponent vector. -/
theorem exponentsAt_eq {T : MonomialTable} {n : Nat} (hT : Coherent T n) (id : Nat) :
    T.exponentsAt id = (vec T n id).toArray := by
  apply Array.ext
  · simp [MonomialTable.exponentsAt, hT.arity]
  · intro i h1 h2
    simp [MonomialTable.exponentsAt, vec]

/-- The kernel monomial of an identifier's interchange exponents is its exponent vector. -/
theorem mono_exponentsAt {T : MonomialTable} {n : Nat} (hT : Coherent T n) (id : Nat) :
    MvPoly.Kernel.mono n (T.exponentsAt id).toList = vec T n id := by
  rw [exponentsAt_eq hT]
  exact MvPoly.Kernel.mono_toList _



/-- info: 'HexGroebnerTheory.Refines.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_eq

/-- info: 'HexGroebnerTheory.Refines.compare_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_lt

/-- info: 'HexGroebnerTheory.Refines.compare_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_gt

/-- info: 'HexGroebnerTheory.Refines.compare_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_le

/-- info: 'HexGroebnerTheory.Refines.compare_eq_iff_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_eq_iff_mono

/-- info: 'HexGroebnerTheory.Refines.compare_eq_iff_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_eq_iff_id

/-- info: 'HexGroebnerTheory.Refines.compareExponents_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compareExponents_eq

/-- info: 'HexGroebnerTheory.Refines.exponentsAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exponentsAt_eq

/-- info: 'HexGroebnerTheory.Refines.mono_exponentsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mono_exponentsAt

end HexGroebnerTheory.Refines
