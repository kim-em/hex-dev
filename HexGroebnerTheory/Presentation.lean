/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Coefficients
public import HexMvPolyTheory.Kernel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

public section

/-! Fields presented by natural certificate codes.

A `Presentation C K` is a bijection between a Mathlib field `K` and the codes
below `C.size` that sends zero and one to the codes `0` and `1` and turns the
field operations into the code operations of `C`. Every certificate theorem is
stated for an arbitrary presentation; prime fields and finite extensions are
instances. The denotation transports term lists coefficientwise and then uses
the existing `HexMvPolyTheory` equivalence. -/

namespace HexGroebnerTheory

open Hex.Groebner
open Hex.MvPoly.Kernel

universe u

/-- An exact encoding of the field `K` by the certificate codes of `C`. -/
structure Presentation (C : Coefficients) (K : Type u) [Field K] where
  /-- Canonical code of a field element. -/
  encode : K → Nat
  /-- Field element read from a code. -/
  decode : Nat → K
  encode_lt : ∀ x, encode x < C.size
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ a, a < C.size → encode (decode a) = a
  encode_zero : encode 0 = 0
  encode_one : encode 1 = 1
  encode_add : ∀ x y, encode (x + y) = C.add (encode x) (encode y)
  encode_mul : ∀ x y, encode (x * y) = C.mul (encode x) (encode y)
  encode_neg : ∀ x, encode (-x) = C.neg (encode x)

namespace Presentation

variable {C : Coefficients} {K : Type u} [Field K] (L : Presentation C K)

theorem encode_injective : Function.Injective L.encode := fun x y h => by
  rw [← L.decode_encode x, h, L.decode_encode]

theorem encode_eq_zero {x : K} : L.encode x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact L.encode_injective (h.trans L.encode_zero.symm)
  · rintro rfl
    exact L.encode_zero

theorem decode_eq_zero {a : Nat} (ha : a < C.size) : L.decode a = 0 ↔ a = 0 := by
  rw [← L.encode_eq_zero, L.encode_decode a ha]

theorem decode_one : L.decode 1 = 1 := by
  rw [← L.encode_one, L.decode_encode]

theorem decode_injective {a b : Nat} (ha : a < C.size) (hb : b < C.size)
    (h : L.decode a = L.decode b) : a = b := by
  rw [← L.encode_decode a ha, ← L.encode_decode b hb, h]

/-- Read codes as field coefficients. -/
@[expose] def read (a : PolyList Nat) : PolyList K := CoeffMap.map L.decode a

/-- Quote field coefficients as codes. -/
@[expose] def quote (a : PolyList K) : PolyList Nat := CoeffMap.map L.encode a

@[simp] theorem read_nil : L.read [] = [] := rfl

@[simp] theorem read_cons (t : List Nat × Nat) (a : PolyList Nat) :
    L.read (t :: a) = (t.1, L.decode t.2) :: L.read a := rfl

@[simp] theorem read_quote (a : PolyList K) : L.read (L.quote a) = a := by
  unfold read quote
  rw [CoeffMap.map_map]
  unfold CoeffMap.map
  apply List.map_id''
  intro t
  simp [L.decode_encode]

theorem quote_read {a : PolyList Nat} (ha : ∀ t ∈ a, t.2 < C.size) :
    L.quote (L.read a) = a := by
  unfold read quote
  rw [CoeffMap.map_map]
  unfold CoeffMap.map
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro t ht
  exact Prod.ext rfl (L.encode_decode t.2 (ha t ht))

theorem quote_bound (a : PolyList K) : ∀ t ∈ L.quote a, t.2 < C.size := by
  simp only [quote, CoeffMap.map, List.forall_mem_map]
  exact fun t _ => L.encode_lt t.2

theorem quote_canonical {n : Nat} {a : PolyList K} :
    C.Canonical n (L.quote a) ↔ Canonical n a := by
  simp only [Coefficients.Canonical, quote, CoeffMap.canonical_map _ (fun _ => L.encode_eq_zero)]
  exact and_iff_left (L.quote_bound a)

theorem read_canonical {n : Nat} {a : PolyList Nat} (ha : C.Canonical n a) :
    Canonical n (L.read a) := by
  apply L.quote_canonical.mp
  rwa [L.quote_read ha.2]

variable [DecidableEq K]

theorem quote_add (a b : PolyList K) :
    L.quote (add a b) = C.addPoly (L.quote a) (L.quote b) := by
  let : Add Nat := ⟨C.add⟩
  exact CoeffMap.map_add _ (fun _ => L.encode_eq_zero) L.encode_add a b

theorem quote_mul (a b : PolyList K) :
    L.quote (mul a b) = C.mulPoly (L.quote a) (L.quote b) := by
  let : Add Nat := ⟨C.add⟩
  let : Mul Nat := ⟨C.mul⟩
  exact CoeffMap.map_mul _ (fun _ => L.encode_eq_zero) L.encode_add L.encode_mul a b

theorem quote_neg (a : PolyList K) : L.quote (neg a) = C.negPoly (L.quote a) :=
  CoeffMap.map_mapCoeffs _ (fun _ => L.encode_eq_zero) _ _ L.encode_neg a

theorem quote_smul (c : K) (a : PolyList K) :
    L.quote (smul c a) = C.smulPoly (L.encode c) (L.quote a) :=
  CoeffMap.map_mapCoeffs _ (fun _ => L.encode_eq_zero) _ _ (L.encode_mul c) a

theorem read_addPoly {a b : PolyList Nat}
    (ha : ∀ t ∈ a, t.2 < C.size) (hb : ∀ t ∈ b, t.2 < C.size) :
    L.read (C.addPoly a b) = add (L.read a) (L.read b) := by
  have h := L.quote_add (L.read a) (L.read b)
  rw [L.quote_read ha, L.quote_read hb] at h
  rw [← h, L.read_quote]

theorem read_mulPoly {a b : PolyList Nat}
    (ha : ∀ t ∈ a, t.2 < C.size) (hb : ∀ t ∈ b, t.2 < C.size) :
    L.read (C.mulPoly a b) = mul (L.read a) (L.read b) := by
  have h := L.quote_mul (L.read a) (L.read b)
  rw [L.quote_read ha, L.quote_read hb] at h
  rw [← h, L.read_quote]

theorem read_negPoly {a : PolyList Nat} (ha : ∀ t ∈ a, t.2 < C.size) :
    L.read (C.negPoly a) = neg (L.read a) := by
  have h := L.quote_neg (L.read a)
  rw [L.quote_read ha] at h
  rw [← h, L.read_quote]

theorem read_smulPoly {c : Nat} (hc : c < C.size) {a : PolyList Nat}
    (ha : ∀ t ∈ a, t.2 < C.size) :
    L.read (C.smulPoly c a) = smul (L.decode c) (L.read a) := by
  have h := L.quote_smul (L.decode c) (L.read a)
  rw [L.quote_read ha, L.encode_decode c hc] at h
  rw [← h, L.read_quote]

include L in
theorem addPoly_canonical {n : Nat} {a b : PolyList Nat}
    (ha : C.Canonical n a) (hb : C.Canonical n b) : C.Canonical n (C.addPoly a b) := by
  rw [← L.quote_read ha.2, ← L.quote_read hb.2, ← L.quote_add]
  exact L.quote_canonical.mpr (add_canonical (L.read_canonical ha) (L.read_canonical hb))

include L in
theorem mulPoly_canonical {n : Nat} {a b : PolyList Nat}
    (ha : C.Canonical n a) (hb : C.Canonical n b) : C.Canonical n (C.mulPoly a b) := by
  rw [← L.quote_read ha.2, ← L.quote_read hb.2, ← L.quote_mul]
  exact L.quote_canonical.mpr (mul_canonical (L.read_canonical ha) (L.read_canonical hb))

include L in
theorem negPoly_canonical {n : Nat} {a : PolyList Nat}
    (ha : C.Canonical n a) : C.Canonical n (C.negPoly a) := by
  rw [← L.quote_read ha.2, ← L.quote_neg]
  exact L.quote_canonical.mpr (neg_canonical (L.read_canonical ha))

include L in
theorem smulPoly_canonical {n c : Nat} (hc : c < C.size) {a : PolyList Nat}
    (ha : C.Canonical n a) : C.Canonical n (C.smulPoly c a) := by
  rw [← L.quote_read ha.2, ← L.encode_decode c hc, ← L.quote_smul]
  exact L.quote_canonical.mpr (smul_canonical _ (L.read_canonical ha))

include L in
theorem subPoly_canonical {n : Nat} {a b : PolyList Nat}
    (ha : C.Canonical n a) (hb : C.Canonical n b) : C.Canonical n (C.subPoly a b) :=
  L.addPoly_canonical ha (L.negPoly_canonical hb)

variable {n : Nat} {cmp : Hex.Mono n → Hex.Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- Mathlib denotation of a code list. -/
@[expose] noncomputable def denote (a : PolyList Nat) : MvPolynomial (Fin n) K :=
  HexMvPolyTheory.Kernel.denote (cmp := cmp) (L.read a)

@[simp] theorem denote_nil : L.denote (cmp := cmp) [] = 0 := by
  unfold denote
  exact map_zero _

theorem denote_cons (e : List Nat) (c : Nat) (a : PolyList Nat) :
    L.denote (cmp := cmp) ((e, c) :: a) =
      MvPolynomial.monomial (HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono n e))
        (L.decode c) + L.denote (cmp := cmp) a := by
  unfold denote HexMvPolyTheory.Kernel.denote
  change HexMvPolyTheory.equiv (cmp := cmp)
    (Hex.MvPoly.monomial (Hex.MvPoly.Kernel.mono n e) (L.decode c) +
      Hex.MvPoly.Kernel.denote (L.read a)) = _
  rw [map_add]
  simp [HexMvPolyTheory.equiv_apply]

theorem denote_addPoly {a b : PolyList Nat} (ha : C.Canonical n a) (hb : C.Canonical n b) :
    L.denote (cmp := cmp) (C.addPoly a b) = L.denote (cmp := cmp) a + L.denote (cmp := cmp) b := by
  unfold denote
  rw [L.read_addPoly ha.2 hb.2]
  exact HexMvPolyTheory.Kernel.denote_add (cmp := cmp) _ _

theorem denote_mulPoly {a b : PolyList Nat} (ha : C.Canonical n a) (hb : C.Canonical n b) :
    L.denote (cmp := cmp) (C.mulPoly a b) = L.denote (cmp := cmp) a * L.denote (cmp := cmp) b := by
  unfold denote
  rw [L.read_mulPoly ha.2 hb.2]
  exact HexMvPolyTheory.Kernel.denote_mul (cmp := cmp) _ _ (L.read_canonical ha).1 (L.read_canonical hb).1

theorem denote_negPoly {a : PolyList Nat} (ha : C.Canonical n a) :
    L.denote (cmp := cmp) (C.negPoly a) = -L.denote (cmp := cmp) a := by
  unfold denote
  rw [L.read_negPoly ha.2]
  exact HexMvPolyTheory.Kernel.denote_neg (cmp := cmp) _

theorem denote_subPoly {a b : PolyList Nat} (ha : C.Canonical n a) (hb : C.Canonical n b) :
    L.denote (cmp := cmp) (C.subPoly a b) = L.denote (cmp := cmp) a - L.denote (cmp := cmp) b := by
  unfold Coefficients.subPoly
  rw [L.denote_addPoly ha (L.negPoly_canonical hb), L.denote_negPoly hb, sub_eq_add_neg]

theorem denote_smulPoly {c : Nat} (hc : c < C.size) {a : PolyList Nat} (ha : C.Canonical n a) :
    L.denote (cmp := cmp) (C.smulPoly c a) =
      MvPolynomial.C (L.decode c) * L.denote (cmp := cmp) a := by
  unfold denote
  rw [L.read_smulPoly hc ha.2]
  exact HexMvPolyTheory.Kernel.denote_smul (cmp := cmp) _ _

theorem isZero_iff {a : PolyList Nat} (ha : C.Canonical n a) :
    Hex.MvPoly.Kernel.isZero a = true ↔ L.denote (cmp := cmp) a = 0 := by
  unfold denote
  rw [← HexMvPolyTheory.Kernel.isZero_iff (cmp := cmp) (L.read_canonical ha)]
  cases a <;> rfl

theorem beq_iff {a b : PolyList Nat} (ha : C.Canonical n a) (hb : C.Canonical n b) :
    Hex.MvPoly.Kernel.beq a b = true ↔ L.denote (cmp := cmp) a = L.denote (cmp := cmp) b := by
  unfold denote
  rw [← HexMvPolyTheory.Kernel.beq_iff (cmp := cmp) (L.read_canonical ha) (L.read_canonical hb),
    Hex.MvPoly.Kernel.beq_eq_true_iff, Hex.MvPoly.Kernel.beq_eq_true_iff]
  constructor
  · rintro rfl
    rfl
  · intro h
    rw [← L.quote_read ha.2, ← L.quote_read hb.2, h]

theorem denote_eq_zero_iff {a : PolyList Nat} (ha : C.Canonical n a) :
    L.denote (cmp := cmp) a = 0 ↔ a = [] := by
  rw [← L.isZero_iff ha]
  cases a <;> simp [Hex.MvPoly.Kernel.isZero]

/-- Residues modulo a prime present `ZMod p` by least natural representatives. -/
@[expose] def prime (p : Nat) [Fact p.Prime] : Presentation (Coefficients.prime p) (ZMod p) where
  encode := ZMod.val
  decode := Nat.cast
  encode_lt x := ZMod.val_lt x
  decode_encode x := ZMod.natCast_zmod_val x
  encode_decode _ ha := ZMod.val_natCast_of_lt ha
  encode_zero := ZMod.val_zero
  encode_one := ZMod.val_one p
  encode_add x y := ZMod.val_add x y
  encode_mul x y := ZMod.val_mul x y
  encode_neg x := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have hk : -x = (k : ZMod (k + 1)) * x := by
      have h : ((k + 1 : Nat) : ZMod (k + 1)) = 0 := ZMod.natCast_self _
      push_cast at h
      linear_combination (-x) * h
    show (-x).val = Hex.MvPoly.Kernel.residueMul (k + 1) k x.val
    rw [hk, ZMod.val_mul, ZMod.val_natCast_of_lt (Nat.lt_succ_self k)]
    rfl

@[simp] theorem prime_decode (p : Nat) [Fact p.Prime] (c : Nat) :
    (prime p).decode c = (c : ZMod p) := rfl

end Presentation

end HexGroebnerTheory
