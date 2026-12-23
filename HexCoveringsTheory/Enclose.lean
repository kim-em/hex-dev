/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoverings.Enclose
public import HexRealRootsTheory.ChainCorrespond

/-!
# Soundness of signs by bisection

`Hex.Coverings.Hex.Coverings.Enclose.sign m r I`, when nonzero, is the sign of `r` at a root
of `m` in the open interval `I` (`sign_spec`). The Horner evaluations it uses
are evaluations of the polynomial (`hom_fst`, `taylor_fst`), the Taylor bound
fixes the sign on the enclosing interval (`signOn_spec`), and the sign change of
`m` across that interval gives the root (`bisect_spec`).
-/

@[expose] public section

open Hex Polynomial HexRealRootsTheory

namespace Hex.Coverings.Enclose

/-- Horner value of an integer coefficient list, lowest degree first, at a real point. -/
noncomputable def ev (cs : List Int) (x : ℝ) : ℝ := cs.foldr (fun c acc => (c : ℝ) + x * acc) 0

/-- The Horner value of the empty coefficient list is `0`. -/
@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl

/-- Horner's rule: the value of `c :: cs` at `x` is `c + x · ev cs x`. -/
@[simp] theorem ev_cons (c : Int) (cs : List Int) (x : ℝ) : ev (c :: cs) x = c + x * ev cs x :=
  rfl

/-- The Horner value of a coefficient list is a continuous function of the point. -/
theorem continuous_ev : ∀ cs : List Int, Continuous (ev cs)
  | [] => by show Continuous fun _ => (0 : ℝ); exact continuous_const
  | c :: cs => by
    have : ev (c :: cs) = fun x => (c : ℝ) + x * ev cs x := rfl
    rw [this]
    exact continuous_const.add (continuous_id.mul (continuous_ev cs))

/-- The Horner value of `cs` at `x` is `∑ i < cs.length, cs.getD i 0 · xⁱ`. -/
theorem ev_eq_sum : ∀ (cs : List Int) (x : ℝ),
    ev cs x = ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * x ^ i
  | [], x => by simp
  | c :: cs, x => by
    rw [ev_cons, ev_eq_sum cs x, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The Horner value of the coefficient array of `p` at `x` is the value at `x` of `p` as a real
polynomial, so the signs that `Enclose` computes by Horner's rule are signs of `toPolyℝ p`. -/
theorem ev_toList (p : ZPoly) (x : ℝ) : ev p.toArray.toList x = (toPolyℝ p).eval x := by
  rw [ev_eq_sum, eval_toPolyℝ, Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have h := Hex.DensePoly.toArray_getD p i
  rw [Array.getD_eq_getD_getElem?] at h
  exact h

private theorem ev_addL : ∀ (p q : List Int) (x : ℝ), ev (addL p q) x = ev p x + ev q x
  | [], q, x => by simp [addL]
  | a :: p, [], x => by simp [addL]
  | a :: p, b :: q, x => by
    simp only [addL, ev_cons, ev_addL p q x]
    push_cast
    ring

private theorem ev_map_mul (C : Int) : ∀ (q : List Int) (x : ℝ),
    ev (q.map (C * ·)) x = C * ev q x
  | [], x => by simp
  | b :: q, x => by
    simp only [List.map_cons, ev_cons, ev_map_mul C q x]
    push_cast
    ring

private theorem ev_mulLin (C : Int) (q : List Int) (x : ℝ) :
    ev (mulLin C q) x = (C + x) * ev q x := by
  rw [mulLin, ev_addL, ev_map_mul, ev_cons]
  push_cast
  ring

private theorem hom_snd (a N : Int) : ∀ cs : List Int, (hom a N cs).2 = N ^ cs.length
  | [] => by simp [hom]
  | c :: cs => by simp [hom, hom_snd a N cs, pow_succ]

/-- For `N ≠ 0`, `hom a N cs` evaluates `cs` at the rational point `a / N` in integers:
`N · (hom a N cs).1 = N ^ cs.length · ev cs (a / N)`. For `N > 0` the first component therefore
has the sign of the polynomial at `a / N`. -/
theorem hom_fst (a N : Int) (hN : (N : ℝ) ≠ 0) : ∀ cs : List Int,
    (N : ℝ) * (hom a N cs).1 = (N : ℝ) ^ cs.length * ev cs (a / N)
  | [] => by simp [hom]
  | c :: cs => by
    have ih := hom_fst a N hN cs
    have hd : (N : ℝ) * ((a : ℝ) / N) = a := mul_div_cancel₀ _ hN
    simp only [hom, hom_snd, List.length_cons, ev_cons]
    push_cast
    linear_combination (a : ℝ) * ih - (N : ℝ) ^ cs.length * ev cs (a / N) * hd

private theorem taylor_snd (C N : Int) : ∀ cs : List Int, (taylor C N cs).2 = N ^ cs.length
  | [] => by simp [taylor]
  | c :: cs => by simp [taylor, taylor_snd C N cs, pow_succ]

/-- For `N ≠ 0`, `(taylor C N cs).1` is the expansion of `cs` about `C / N`, in the variable `y`
with `x = (C + y) / N` and cleared of denominators:
`N · ev (taylor C N cs).1 y = N ^ cs.length · ev cs ((C + y) / N)`. -/
theorem taylor_fst (C N : Int) (hN : (N : ℝ) ≠ 0) (y : ℝ) : ∀ cs : List Int,
    (N : ℝ) * ev (taylor C N cs).1 y = (N : ℝ) ^ cs.length * ev cs ((C + y) / N)
  | [] => by simp [taylor]
  | c :: cs => by
    have ih := taylor_fst C N hN y cs
    have hd : (N : ℝ) * (((C : ℝ) + y) / N) = C + y := mul_div_cancel₀ _ hN
    simp only [taylor, ev_addL, ev_mulLin, ev_cons, ev_nil, taylor_snd, List.length_cons]
    push_cast
    linear_combination ((C : ℝ) + y) * ih - (N : ℝ) ^ cs.length * ev cs ((C + y) / N) * hd

/-- For `|y| ≤ P`, the Horner value of `bs` at `y` is at most `absSum P bs = Σ |bᵢ| Pⁱ` in
absolute value: the bound behind the Taylor test of `signOn`. -/
private theorem abs_ev_le (P : Int) (y : ℝ) (hy : |y| ≤ P) :
    ∀ bs : List Int, |ev bs y| ≤ absSum P bs
  | [] => by simp [absSum]
  | b :: bs => by
    have ih := abs_ev_le P y hy bs
    have hP : (0 : ℝ) ≤ P := (abs_nonneg y).trans hy
    simp only [ev_cons, absSum]
    push_cast
    calc |(b : ℝ) + y * ev bs y| ≤ |(b : ℝ)| + |y| * |ev bs y| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(b : ℝ)| + P * absSum P bs := by
          gcongr

/-- The integer sign of a real number. -/
noncomputable abbrev isgn (x : ℝ) : Int := (SignType.sign x : Int)

/-- The sign of an integer, read as a real number, is its integer sign `Int.sign`. -/
theorem isgn_intCast (b : Int) : isgn (b : ℝ) = b.sign := by
  rcases lt_trichotomy b 0 with h | rfl | h
  · have : (b : ℝ) < 0 := by exact_mod_cast h
    simp [isgn, sign_neg this, Int.sign_eq_neg_one_of_neg h]
  · simp [isgn]
  · have : (0 : ℝ) < b := by exact_mod_cast h
    simp [isgn, sign_pos this, Int.sign_eq_one_of_pos h]

/-- A perturbation `e` smaller in absolute value than `b` does not change the sign of `b`. -/
theorem isgn_add_of_abs_lt {b e : ℝ} (h : |e| < |b|) : isgn (b + e) = isgn b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb] at h
    have : b + e < 0 := by linarith [le_abs_self e]
    simp [isgn, sign_neg this, sign_neg hb]
  · simp at h; linarith [abs_nonneg e]
  · rw [abs_of_pos hb] at h
    have : 0 < b + e := by linarith [neg_abs_le e]
    simp [isgn, sign_pos this, sign_pos hb]

/-- Multiplying by a positive real number does not change the sign. -/
theorem isgn_mul_pos {c x : ℝ} (hc : 0 < c) : isgn (c * x) = isgn x := by
  simp [isgn, sign_mul, sign_pos hc]

/-- A real number of sign `1` is positive. -/
theorem pos_of_isgn {x : ℝ} (h : isgn x = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [isgn, sign_neg hx] at h
  · simp [isgn] at h
  · exact hx

/-- A real number of sign `-1` is negative. -/
theorem neg_of_isgn {x : ℝ} (h : isgn x = -1) : x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · simp [isgn] at h
  · simp [isgn, sign_pos hx] at h

/-- The sign of a real number is `-1`, `0` or `1`. -/
theorem isgn_cases (x : ℝ) : isgn x = -1 ∨ isgn x = 0 ∨ isgn x = 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [isgn, sign_neg hx]
  · simp [isgn]
  · simp [isgn, sign_pos hx]

private theorem two_pow_cast (k : Nat) : ((Int.ofNat (2 ^ k) : Int) : ℝ) = (2 : ℝ) ^ k := by
  show (((2 ^ k : Nat) : Int) : ℝ) = _
  push_cast
  ring

/-- With the positive dyadic denominator `N = 2^k`, the integer `(hom a N cs).1` has the sign
of the polynomial with coefficient list `cs` at the dyadic point `a / 2^k`. -/
private theorem isgn_hom (a : Int) (k : Nat) (cs : List Int) :
    (hom a (Int.ofNat (2 ^ k)) cs).1.sign = isgn (ev cs (a / (2 : ℝ) ^ k)) := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h := hom_fst a (Int.ofNat (2 ^ k)) (by rw [two_pow_cast]; exact hN.ne') cs
  rw [two_pow_cast] at h
  rw [← isgn_intCast, ← isgn_mul_pos hN, h, isgn_mul_pos (by positivity)]

/-- A settled `signOn` is the sign of the polynomial on the whole interval. -/
theorem signOn_spec {cs : List Int} {lo hi : Int} {k : Nat} (h : signOn cs lo hi k ≠ 0)
    {x : ℝ} (hlo : (lo : ℝ) / 2 ^ k ≤ x) (hhi : x ≤ (hi : ℝ) / 2 ^ k) :
    isgn (ev cs x) = signOn cs lo hi k := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set N : Int := Int.ofNat (2 ^ (k + 1)) with hNdef
  have hNr : (N : ℝ) = 2 * 2 ^ k := by rw [hNdef, two_pow_cast, pow_succ]; ring
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  set y : ℝ := N * x - (lo + hi) with hy
  have hlo' : (lo : ℝ) ≤ 2 ^ k * x := by rwa [div_le_iff₀' hk] at hlo
  have hhi' : 2 ^ k * x ≤ (hi : ℝ) := by rwa [le_div_iff₀' hk] at hhi
  have hyP : |y| ≤ ((hi - lo : Int) : ℝ) := by
    rw [abs_le, hy, hNr]; push_cast; constructor <;> nlinarith
  have hx : (((lo + hi : Int) : ℝ) + y) / N = x := by
    rw [hy]; push_cast; field_simp; ring
  have ht := taylor_fst (lo + hi) N hNpos.ne' y cs
  rw [hx] at ht
  unfold signOn at h ⊢
  rw [← hNdef] at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i b bs hb
    split at h
    · rename_i hlt
      rw [hb] at ht
      rw [ite_eq_left hlt]
      have hbound : |y * ev bs y| < |(b : ℝ)| := by
        rw [abs_mul]
        have hP : (0 : ℝ) ≤ ((hi - lo : Int) : ℝ) := (abs_nonneg y).trans hyP
        calc |y| * |ev bs y| ≤ ((hi - lo : Int) : ℝ) * absSum (hi - lo) bs :=
              mul_le_mul hyP (abs_ev_le _ y hyP bs) (abs_nonneg _) hP
          _ < |(b : ℝ)| := by
              have := Int.cast_lt (R := ℝ).mpr hlt
              push_cast at this ⊢
              exact this
      have hev : isgn (ev (b :: bs) y) = b.sign := by
        rw [ev_cons, isgn_add_of_abs_lt hbound, isgn_intCast]
      rw [← hev, ← isgn_mul_pos hNpos (x := ev (b :: bs) y), ht, isgn_mul_pos (by positivity)]
    · exact absurd rfl h

/-- A settled bisection gives a root of `ms` in the interval at which `cs` has
the reported sign. -/
theorem bisect_spec (ms cs : List Int) (sHi : Int) (L U : ℝ) : ∀ (fuel : Nat) (lo hi : Int)
    (k : Nat), lo < hi → sHi ≠ 0 → isgn (ev ms (lo / 2 ^ k)) = -sHi →
    isgn (ev ms (hi / 2 ^ k)) = sHi → L ≤ lo / 2 ^ k → (hi : ℝ) / 2 ^ k ≤ U →
    bisect ms cs sHi fuel lo hi k ≠ 0 →
    ∃ ξ, L < ξ ∧ ξ < U ∧ ev ms ξ = 0 ∧ isgn (ev cs ξ) = bisect ms cs sHi fuel lo hi k
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | fuel + 1, lo, hi, k, hlh, hs, hsl, hsh, hL, hU, h => by
    have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hab : (lo : ℝ) / 2 ^ k < hi / 2 ^ k :=
      div_lt_div_of_pos_right (by exact_mod_cast hlh) hk
    have hmid1 : ((2 * lo : Int) : ℝ) / 2 ^ (k + 1) = lo / 2 ^ k := by
      push_cast; rw [pow_succ]; field_simp
    have hmid2 : ((2 * hi : Int) : ℝ) / 2 ^ (k + 1) = hi / 2 ^ k := by
      push_cast; rw [pow_succ]; field_simp
    have hmlo : (lo : ℝ) / 2 ^ k < ((lo + hi : Int) : ℝ) / 2 ^ (k + 1) := by
      rw [← hmid1]; exact div_lt_div_of_pos_right (Int.cast_lt.mpr (by omega)) (by positivity)
    have hmhi : ((lo + hi : Int) : ℝ) / 2 ^ (k + 1) < hi / 2 ^ k := by
      rw [← hmid2]; exact div_lt_div_of_pos_right (Int.cast_lt.mpr (by omega)) (by positivity)
    simp only [bisect] at h ⊢
    by_cases hso : signOn cs lo hi k != 0
    · rw [ite_eq_left hso] at h ⊢
      have hso' : signOn cs lo hi k ≠ 0 := by simpa using hso
      -- the root of `ms` between the endpoints
      have hroot : ∃ ξ, (lo : ℝ) / 2 ^ k < ξ ∧ ξ < hi / 2 ^ k ∧ ev ms ξ = 0 := by
        have hc := (continuous_ev ms).continuousOn (s := Set.Icc ((lo : ℝ) / 2 ^ k) (hi / 2 ^ k))
        rcases isgn_cases (ev ms (hi / 2 ^ k)) with h1 | h1 | h1
        · have hpos : 0 < ev ms (lo / 2 ^ k) := pos_of_isgn (by rw [hsh] at h1; rw [hsl]; omega)
          have hneg := neg_of_isgn h1
          obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' hab.le hc ⟨hneg, hpos⟩
          exact ⟨ξ, h1, h2, h3⟩
        · exact absurd (h1.symm.trans hsh).symm hs
        · have hneg : ev ms (lo / 2 ^ k) < 0 := neg_of_isgn (by rw [hsh] at h1; rw [hsl]; omega)
          have hpos := pos_of_isgn h1
          obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hab.le hc ⟨hneg, hpos⟩
          exact ⟨ξ, h1, h2, h3⟩
      obtain ⟨ξ, h1, h2, h3⟩ := hroot
      exact ⟨ξ, hL.trans_lt h1, h2.trans_le hU, h3, signOn_spec hso' h1.le h2.le⟩
    · rw [ite_eq_right hso] at h ⊢
      have hsm := isgn_hom (lo + hi) (k + 1) ms
      split at h
      · exact absurd rfl h
      · rename_i hz
        rw [ite_eq_right hz]
        split
        · rename_i he
          rw [ite_eq_left he] at h
          have he' : (hom (lo + hi) (Int.ofNat (2 ^ (k + 1))) ms).1.sign = sHi := by
            simpa using he
          refine bisect_spec ms cs sHi L U fuel (2 * lo) (lo + hi) (k + 1) (by omega) hs
            (by rw [hmid1]; exact hsl) (by rw [← hsm, he']) (by rw [hmid1]; exact hL)
            (hmhi.le.trans hU) h
        · rename_i he
          rw [ite_eq_right he] at h
          have hz' : (hom (lo + hi) (Int.ofNat (2 ^ (k + 1))) ms).1.sign ≠ 0 := by simpa using hz
          have he' : (hom (lo + hi) (Int.ofNat (2 ^ (k + 1))) ms).1.sign ≠ sHi := by simpa using he
          have hneg : (hom (lo + hi) (Int.ofNat (2 ^ (k + 1))) ms).1.sign = -sHi := by
            have := isgn_cases (ev ms (hi / 2 ^ k))
            rw [hsh] at this
            rw [hsm] at hz' he' ⊢
            rcases isgn_cases (ev ms (((lo + hi : Int) : ℝ) / 2 ^ (k + 1))) with h1 | h1 | h1 <;>
              rcases this with h2 | h2 | h2 <;> simp_all
          exact bisect_spec ms cs sHi L U fuel (lo + hi) (2 * hi) (k + 1) (by omega) hs
            (by rw [← hsm, hneg]) (by rw [hmid2]; exact hsh) (hL.trans hmlo.le)
            (by rw [hmid2]; exact hU) h

private theorem toReal_ofIntWithPrec (n : Int) (k : Nat) :
    HexRealRootsTheory.Dyadic.toReal (Dyadic.ofIntWithPrec n k) = (n : ℝ) / 2 ^ k := by
  rw [toReal_eq_cast_toRat, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  push_cast
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **Soundness of signs by bisection.** A nonzero `Hex.Coverings.Enclose.sign m r I` is the
sign of `r` at a root of `m` in the open interval `I`. -/
theorem sign_spec {m r : ZPoly} {I : DyadicInterval} (h : Hex.Coverings.Enclose.sign m r I ≠ 0) :
    ∃ ξ, HexRealRootsTheory.Dyadic.toReal I.lower < ξ ∧ ξ < HexRealRootsTheory.Dyadic.toReal I.upper ∧ toPolyℝ m ≠ 0 ∧
      (toPolyℝ m).eval ξ = 0 ∧ isgn ((toPolyℝ r).eval ξ) = Hex.Coverings.Enclose.sign m r I := by
  unfold Hex.Coverings.Enclose.sign at h ⊢
  rcases hl : numExp I.lower with ⟨nl, el⟩
  rcases hh : numExp I.upper with ⟨nh, eh⟩
  simp only [hl, hh] at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hble1, hble2⟩, hlh⟩, hprod⟩ := hc
    set k := (max (max el eh) 0).toNat
    set lo := nl * Int.ofNat (2 ^ ((k : Int) - el).toNat)
    set hi := nh * Int.ofNat (2 ^ ((k : Int) - eh).toNat)
    have hL : HexRealRootsTheory.Dyadic.toReal I.lower ≤ (lo : ℝ) / 2 ^ k := by
      rw [← toReal_ofIntWithPrec]
      exact toReal_le_toReal (Dyadic.ble_iff_toRat.mp hble1 |> Dyadic.toRat_le_toRat_iff.mp)
    have hU : (hi : ℝ) / 2 ^ k ≤ HexRealRootsTheory.Dyadic.toReal I.upper := by
      rw [← toReal_ofIntWithPrec]
      exact toReal_le_toReal (Dyadic.ble_iff_toRat.mp hble2 |> Dyadic.toRat_le_toRat_iff.mp)
    rw [isgn_hom, isgn_hom] at hprod
    have hsl := isgn_cases (ev m.toArray.toList (lo / 2 ^ k))
    have hsh := isgn_cases (ev m.toArray.toList (hi / 2 ^ k))
    have hs : (hom hi (Int.ofNat (2 ^ k)) m.toArray.toList).1.sign ≠ 0 := by
      rw [isgn_hom]; rcases hsl with h1 | h1 | h1 <;> rcases hsh with h2 | h2 | h2 <;>
        simp_all
    have hlo : isgn (ev m.toArray.toList (lo / 2 ^ k)) =
        -(hom hi (Int.ofNat (2 ^ k)) m.toArray.toList).1.sign := by
      rw [isgn_hom]; rcases hsl with h1 | h1 | h1 <;> rcases hsh with h2 | h2 | h2 <;>
        simp_all
    obtain ⟨ξ, h1, h2, h3, h4⟩ := bisect_spec m.toArray.toList r.toArray.toList _ _ _ fuel lo hi k
      hlh hs hlo (isgn_hom hi k _).symm hL hU h
    refine ⟨ξ, h1, h2, ?_, by rwa [← ev_toList], by rwa [← ev_toList]⟩
    intro hm
    have : isgn (ev m.toArray.toList (lo / 2 ^ k)) = 0 := by
      rw [ev_toList, hm]; simp [isgn]
    rw [this] at hlo
    exact hs (by linarith)
  · exact absurd rfl h

end Hex.Coverings.Enclose
