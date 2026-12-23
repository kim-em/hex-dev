/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst
public import HexRealFormulaTheory.Evaluation
public import HexVirtualSubstTheory.Soundness

@[expose] public section

/-!
Arity preservation: eliminating the last coordinate of a valid formula of
arity `n + 1` produces a valid formula of arity `n`, so the public `QF`
wrapper's decoder never fails on eliminator output.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly MvPoly.Kernel

/-- A canonical list polynomial in `n` coordinates. -/
abbrev Canon (n : Nat) (p : ListPoly) : Prop := Canonical n p

/-- The zero polynomial is canonical in any number of coordinates. -/
theorem canon_nil (n : Nat) : Canon n [] := ⟨by simp, .nil, by simp⟩

/-- The constant `const n c` is canonical in `n` coordinates. -/
theorem canon_const (n : Nat) (c : Int) : Canon n (const n c) := by
  unfold const
  split
  · exact canon_nil n
  · rename_i h
    exact ⟨by simp [length_zeroExp], by simp, by simpa using h⟩

/-- The sum of canonical polynomials is canonical. -/
theorem canon_add {p q : ListPoly} (hp : Canon n p) (hq : Canon n q) : Canon n (ListPoly.add p q) :=
  add_canonical hp hq

/-- The product of canonical polynomials is canonical. -/
theorem canon_mul {p q : ListPoly} (hp : Canon n p) (hq : Canon n q) : Canon n (ListPoly.mul p q) :=
  mul_canonical hp hq

/-- The negation of a canonical polynomial is canonical. -/
theorem canon_neg {p : ListPoly} (hp : Canon n p) : Canon n (ListPoly.neg p) := neg_canonical hp

/-- The difference of canonical polynomials is canonical. -/
theorem canon_sub {p q : ListPoly} (hp : Canon n p) (hq : Canon n q) : Canon n (ListPoly.sub p q) :=
  sub_canonical hp hq

/-- An integer multiple of a canonical polynomial is canonical. -/
theorem canon_smul (c : Int) {p : ListPoly} (hp : Canon n p) : Canon n (ListPoly.smul c p) :=
  smul_canonical c hp

/-- Every exponent list of `p` has length `m`. -/
abbrev Lengths (m : Nat) (p : ListPoly) : Prop := ∀ t ∈ p, t.1.length = m

/-- The coefficient of `x^k`, `x` being coordinate `n`, of a polynomial whose exponent lists have
length `n + 1` is canonical in `n` coordinates. -/
theorem canon_coeff {p : ListPoly} (hp : Lengths (n + 1) p) (k : Nat) :
    Canon n (coeff n k p) := by
  apply normalize_canonical
  intro t ht
  obtain ⟨u, hu, h⟩ := List.mem_filterMap.mp ht
  split at h
  · cases h; simp [hp u hu]
  · cases h

/-- Canonical coefficients. -/
def ListPoly.Quadratic.Canon (n : Nat) (q : Quadratic) : Prop :=
  VirtualSubst.Canon n q.a ∧ VirtualSubst.Canon n q.b ∧ VirtualSubst.Canon n q.c

/-- The coefficients `a`, `b`, `c` of `quadratic n p` are canonical in `n` coordinates when the
exponent lists of `p` have length `n + 1`. -/
theorem canon_quadratic {p : ListPoly} (hp : Lengths (n + 1) p) : (quadratic n p).Canon n :=
  ⟨canon_coeff hp 2, canon_coeff hp 1, canon_coeff hp 0⟩

/-- Canonical root data. -/
def Root.Canon (n : Nat) (r : Root) : Prop :=
  VirtualSubst.Canon n r.u ∧ VirtualSubst.Canon n r.v ∧ VirtualSubst.Canon n r.w ∧
    VirtualSubst.Canon n r.d

/-- Canonical data at a test point. -/
def Point.Canon (n : Nat) : Point → Prop
  | .negInf => True
  | .root r | .eps r => r.Canon n

/-! # Formulas -/

/-- An atom built from a canonical polynomial in `n` coordinates has arity `n`. -/
theorem valid_mkAtom {p : ListPoly} (hp : Canon n p) (c : Cmp) : (mkAtom p c).Valid n := by
  unfold mkAtom
  split
  · split <;> trivial
  · exact hp.1

/-- The disjunction of formulas of arity `n` has arity `n`. -/
theorem valid_mkOrList {ps : List Formula} (h : ∀ p ∈ ps, p.Valid n) :
    (mkOrList ps).Valid n := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact valid_mkOr (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Every sign formula has arity `n`. -/
def Sign.Valid (n : Nat) (s : Sign) : Prop :=
  s.zero.Valid n ∧ s.pos.Valid n ∧ s.neg.Valid n

/-- A comparison read off sign formulas of arity `n` has arity `n`. -/
theorem valid_cmp {s : Sign} (hs : s.Valid n) (c : Cmp) : (s.cmp c).Valid n := by
  obtain ⟨hz, hp, hn⟩ := hs
  cases c <;> simp only [Sign.cmp] <;> repeat first | apply valid_mkOr | assumption

/-- The sign formulas of a canonical polynomial in `n` coordinates have arity `n`. -/
theorem valid_ofPoly {p : ListPoly} (hp : Canon n p) : (Sign.ofPoly p).Valid n :=
  ⟨valid_mkAtom hp _, valid_mkAtom hp _, valid_mkAtom hp _⟩

/-- The formula `posRadical flip U V d H` has arity `n` when `U`, `V`, `d` and `H` are canonical
in `n` coordinates. -/
theorem valid_posRadical (flip : Bool) {U V d H : ListPoly} (hU : Canon n U) (hV : Canon n V)
    (hd : Canon n d) (hH : Canon n H) : (posRadical flip U V d H).Valid n := by
  have hU' := valid_mkAtom hU; have hV' := valid_mkAtom hV
  have hd' := valid_mkAtom hd; have hH' := valid_mkAtom hH
  unfold posRadical
  repeat first | apply valid_mkOr | apply valid_mkAnd | apply hU' | apply hV' | apply hd' | apply hH'

/-- The formulas returned by `radicalSign U V d` have arity `n` when `U`, `V` and `d` are
canonical in `n` coordinates. -/
theorem valid_radicalSign {U V d : ListPoly} (hU : Canon n U) (hV : Canon n V)
    (hd : Canon n d) : (radicalSign U V d).Valid n := by
  unfold radicalSign
  split
  · exact valid_ofPoly hU
  · have hH := canon_sub (canon_mul hU hU) (canon_mul (canon_mul hV hV) hd)
    exact ⟨valid_mkAnd (valid_mkAtom hH _) (valid_mkAtom (canon_mul hU hV) _),
      valid_posRadical _ hU hV hd hH, valid_posRadical _ hU hV hd hH⟩

/-- The formulas returned by `r.sign q` have arity `n` when the root data and the coefficients
of `q` are canonical in `n` coordinates. -/
theorem valid_rootSign {r : Root} {q : Quadratic} (hr : r.Canon n) (hq : q.Canon n) :
    (r.sign q).Valid n := by
  obtain ⟨hu, hv, hw, hd⟩ := hr
  obtain ⟨ha, hb, hc⟩ := hq
  unfold Root.sign
  split
  · exact valid_ofPoly hc
  · dsimp only [Root.value]
    apply valid_radicalSign _ _ hd
    · exact canon_add (canon_add (canon_mul ha (canon_add (canon_mul hu hu)
        (canon_mul (canon_mul hv hv) hd))) (canon_mul hb (canon_mul hu hw)))
        (canon_mul hc (canon_mul hw hw))
    · exact canon_add (canon_smul 2 (canon_mul ha (canon_mul hu hv)))
        (canon_mul hb (canon_mul hv hw))

/-- Dropping the known-zero leading coefficient keeps the coefficients canonical. -/
theorem canon_reduce (r : Root) {q : Quadratic} (hq : q.Canon n) : (r.reduce q).Canon n := by
  unfold Root.reduce
  split
  · exact ⟨canon_nil n, hq.2⟩
  · exact hq

/-- The formulas returned by `r.epsSign q` have arity `n` when the root data and the coefficients
of `q` are canonical in `n` coordinates. -/
theorem valid_epsSign {r : Root} {q : Quadratic} (hr : r.Canon n) (hq : q.Canon n) :
    (r.epsSign q).Valid n := by
  obtain ⟨z0, p0, n0⟩ := valid_rootSign hr hq
  obtain ⟨z1, p1, n1⟩ := valid_rootSign (q := ⟨[], ListPoly.smul 2 q.a, q.b⟩) hr
    ⟨canon_nil n, canon_smul 2 hq.1, hq.2.1⟩
  obtain ⟨z2, p2, n2⟩ := valid_ofPoly hq.1
  unfold Root.epsSign
  refine ⟨?_, ?_, ?_⟩ <;>
    repeat first | apply valid_mkOr | apply valid_mkAnd | assumption

/-- The sign formulas of `q` at negative infinity have arity `n` when its coefficients are canonical
in `n` coordinates. -/
theorem valid_negInfSign {q : Quadratic} (hq : q.Canon n) : (negInfSign q).Valid n := by
  have ha := valid_mkAtom hq.1; have hb := valid_mkAtom hq.2.1; have hc := valid_mkAtom hq.2.2
  unfold negInfSign
  refine ⟨?_, ?_, ?_⟩ <;> repeat first | apply valid_mkOr | apply valid_mkAnd | apply ha | apply hb | apply hc

/-- The formulas returned by `t.sign n p` have arity `n` when the test-point data are canonical in
`n` coordinates and every exponent list of `p` has length `n + 1`. -/
theorem valid_pointSign {t : Point} (ht : t.Canon n) {p : ListPoly} (hp : Lengths (n + 1) p) :
    (t.sign n p).Valid n := by
  have hq := canon_quadratic hp
  cases t with
  | negInf => exact valid_negInfSign hq
  | root r => exact valid_rootSign ht (canon_reduce r hq)
  | eps r =>
    simp only [Point.sign]
    have hs := valid_epsSign ht (canon_reduce r hq)
    split
    · exact ⟨trivial, hs.2⟩
    · exact hs

/-- Substituting a test point with canonical data for coordinate `n` maps a formula of arity `n + 1`
to one of arity `n`. -/
theorem valid_substitute {t : Point} (ht : t.Canon n) {φ : Formula}
    (hφ : φ.Valid (n + 1)) : (substitute n t φ).Valid n := by
  induction φ with
  | atom p c => exact valid_cmp (valid_pointSign ht hφ) c
  | tt | ff => trivial
  | not p ih => exact valid_mkNot (ih hφ)
  | and p q ihp ihq => exact valid_mkAnd (ihp hφ.1) (ihq hφ.2)
  | or p q ihp ihq => exact valid_mkOr (ihp hφ.1) (ihq hφ.2)
  | iff p q ihp ihq => exact valid_mkIff (ihp hφ.1) (ihq hφ.2)

/-! # Test points -/

/-- Each boundary point of a polynomial whose exponent lists have length `n + 1` has a guard of
arity `n` and canonical root data. -/
theorem canon_boundaries {p : ListPoly} (hp : Lengths (n + 1) p) {t : TestPoint}
    (ht : t ∈ boundaries n p) : t.guard.Valid n ∧ t.point.Canon n := by
  obtain ⟨ha, hb, hc⟩ := canon_quadratic (n := n) hp
  have hD := canon_sub (canon_mul hb hb) (canon_smul 4 (canon_mul ha hc))
  have hpair : ∀ {g : Formula} {r : Root}, g.Valid n → r.Canon n →
      t ∈ TestPoint.pair g r → t.guard.Valid n ∧ t.point.Canon n := by
    intro g r hg hr h
    simp only [TestPoint.pair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨hg, hr⟩
  unfold boundaries at ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · split at ht
    · simp at ht
    · have hg := valid_mkAnd (valid_mkAtom ha .ne) (valid_mkAtom hD .ge)
      split at ht
      · exact hpair hg ⟨canon_neg hb, canon_nil n, canon_smul 2 ha, canon_nil n⟩ ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact hpair hg ⟨canon_neg hb, canon_const n 1, canon_smul 2 ha, hD⟩ ht
        · exact hpair hg ⟨canon_neg hb, canon_const n (-1), canon_smul 2 ha, hD⟩ ht
  · split at ht
    · simp at ht
    · exact hpair (valid_mkAnd (valid_mkAtom ha .eq) (valid_mkAtom hb .ne))
        ⟨canon_neg hc, canon_nil n, hb, canon_nil n⟩ ht

/-- Every atom polynomial of a formula of arity `m` has exponent lists of length `m`. -/
theorem lengths_of_mem_polys {φ : Formula} (hφ : φ.Valid m) {p : ListPoly}
    (hp : p ∈ Formula.polys φ) : Lengths m p := by
  induction φ with
  | atom q c =>
    simp only [Formula.polys_atom, List.mem_singleton] at hp
    subst hp; exact hφ
  | tt | ff => simp at hp
  | not q ih => exact ih hφ hp
  | and q r ihq ihr | or q r ihq ihr | iff q r ihq ihr =>
    rcases List.mem_append.mp (by simpa using hp) with h | h
    · exact ihq hφ.1 h
    · exact ihr hφ.2 h

/-- Each test point of a formula of arity `n + 1` has a guard of arity `n` and canonical data. -/
theorem canon_testPoints {φ : Formula} (hφ : φ.Valid (n + 1)) {t : TestPoint}
    (ht : t ∈ testPoints n φ) : t.guard.Valid n ∧ t.point.Canon n := by
  simp only [testPoints, List.mem_cons, List.mem_filter, List.mem_flatMap, mem_dedup] at ht
  rcases ht with rfl | ⟨⟨p, hp, ht⟩, _⟩
  · exact ⟨trivial, trivial⟩
  · exact canon_boundaries (lengths_of_mem_polys hφ hp) ht

/-! # The eliminator -/

/-- Normalizing the atom polynomials preserves arity. -/
theorem valid_normalizeAtoms {φ : Formula} (hφ : φ.Valid m) :
    (Formula.normalizeAtoms φ).Valid m := by
  induction φ with
  | atom p c => exact (normalize_canonical hφ).1
  | tt | ff => trivial
  | not p ih => exact ih hφ
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq => exact ⟨ihp hφ.1, ihq hφ.2⟩

/-- The monomial `a * y^e` is canonical in `n` coordinates when `e` has length `n`. -/
theorem canon_mono {e : List Nat} (he : e.length = n) (a : Int) : Canon n (Gauss.mono e a) := by
  unfold Gauss.mono
  split
  · exact canon_nil n
  · rename_i h
    exact ⟨by simp [he], by simp, by simpa using h⟩

/-- For `c` canonical in `n` coordinates, `Gauss.npow n c fuel k` is canonical for every `fuel`
and `k`. -/
theorem canon_npow {c : ListPoly} (hc : Canon n c) : ∀ fuel k, Canon n (Gauss.npow n c fuel k)
  | 0, _ => canon_const n 1
  | fuel + 1, k => by
    simp only [Gauss.npow]
    split
    · exact canon_const n 1
    · have h := canon_npow hc fuel (k / 2)
      split
      · exact canon_mul h h
      · exact canon_mul (canon_mul h h) hc

/-- For every `b` and `e`, `Gauss.substWith n b c e p` is canonical in `n` coordinates when `c` is
canonical there and the exponent lists of `p` have length `n + 1`. -/
theorem canon_substWith {p c : ListPoly} (hp : Lengths (n + 1) p) (hc : Canon n c) (b : Int)
    (e : Nat) : Canon n (Gauss.substWith n b c e p) := by
  simp only [Gauss.substWith]
  apply mergeRows_canonical
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have hlen : t.1.length = n + 1 := hp t ht
  exact canon_mul (canon_mono (by simp [hlen]) _) (canon_npow (canon_neg hc) _ _)

/-- The Gauss substitution `Gauss.subst n b c p` is canonical in `n` coordinates when `c` is and the
exponent lists of `p` have length `n + 1`. -/
theorem canon_subst {p c : ListPoly} (hp : Lengths (n + 1) p) (hc : Canon n c) (b : Int) :
    Canon n (Gauss.subst n b c p) := by
  unfold Gauss.subst
  split
  · apply normalize_canonical
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    simp [hp u hu]
  · exact canon_substWith hp hc b _

/-- For every `b`, `Gauss.substFormula n b c φ` has arity `n` when `φ` has arity `n + 1` and `c`
is canonical in `n` coordinates. -/
theorem valid_substFormula {φ : Formula} (hφ : φ.Valid (n + 1)) {c : ListPoly} (hc : Canon n c)
    (b : Int) : (Gauss.substFormula n b c φ).Valid n := by
  induction φ with
  | atom p cmp => exact valid_mkAtom (canon_subst hφ hc b) cmp
  | tt | ff => trivial
  | not p ih => exact valid_mkNot (ih hφ)
  | and p q ihp ihq => exact valid_mkAnd (ihp hφ.1) (ihq hφ.2)
  | or p q ihp ihq => exact valid_mkOr (ihp hφ.1) (ihq hφ.2)
  | iff p q ihp ihq => exact valid_mkIff (ihp hφ.1) (ihq hφ.2)

/-- A successful `elimCore n` output has arity `n`. -/
theorem Kernel.elimCore_valid {φ ψ : Formula} {budget : Budget} {neg : Bool}
    (h : Kernel.elimCore n φ budget neg = .success ψ) : ψ.Valid n := by
  obtain ⟨hv, ⟨fits, hp⟩ | ⟨-, rfl⟩⟩ := Kernel.elimCore_eq h
  · have hv' := valid_normalizeAtoms hv
    obtain ⟨p, hpe, b, c, hl, rfl⟩ := Gauss.eliminate?_spec hp
    obtain ⟨-, -, -, rfl⟩ := Gauss.linear?_spec hl
    exact valid_substFormula hv'
      (canon_coeff (lengths_of_mem_polys hv' (Gauss.mem_polys_of_mem_equations _ _ hpe)) 0) b
  · have hv' := valid_normalizeAtoms hv
    apply valid_mkOrList
    intro f hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    have h := canon_testPoints hv' (elimSet_sub ht)
    exact valid_mkAnd h.1 (valid_substitute h.2 hv')

/-- Eliminator output has the eliminated arity. -/
theorem Kernel.elim_valid {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elim n φ budget = .success ψ) : ψ.Valid n := by
  unfold Kernel.elim at h
  split at h
  · rename_i ψ' h'
    rw [Kernel.checkSize_eq h]
    exact valid_simplify (Kernel.elimCore_valid h')
  · cases h

/-- A formula of arity `n` decodes to a quantifier-free formula in `n` variables. -/
theorem decode_isSome {φ : Formula} (hφ : φ.Valid n) : ∃ χ, φ.decode n = some χ := by
  induction φ with
  | atom p c =>
    refine ⟨.atom ⟨MvPoly.ofTerms (p.map fun t => (MvPoly.Kernel.mono n t.1, t.2)), c⟩, ?_⟩
    simp only [Kernel.Body.decode]
    have h : (p.all fun t => t.1.length == n) = true :=
      List.all_eq_true.mpr fun t ht => by simpa using hφ t ht
    simp only [h, ↓reduceIte]
  | tt | ff => exact ⟨_, rfl⟩
  | not p ih =>
    obtain ⟨χ, h⟩ := ih hφ
    exact ⟨.not χ, by simp [Kernel.Body.decode, h]⟩
  | and p q ihp ihq =>
    obtain ⟨χ, h⟩ := ihp hφ.1
    obtain ⟨χ', h'⟩ := ihq hφ.2
    exact ⟨.and χ χ', by simp [Kernel.Body.decode, h, h']⟩
  | or p q ihp ihq =>
    obtain ⟨χ, h⟩ := ihp hφ.1
    obtain ⟨χ', h'⟩ := ihq hφ.2
    exact ⟨.or χ χ', by simp [Kernel.Body.decode, h, h']⟩
  | iff p q ihp ihq =>
    obtain ⟨χ, h⟩ := ihp hφ.1
    obtain ⟨χ', h'⟩ := ihq hφ.2
    exact ⟨.iff χ χ', by simp [Kernel.Body.decode, h, h']⟩

/-- Building the elimination disjuncts never declines with `malformed`. -/
theorem Kernel.disjuncts_ne_malformed {φ : Formula} {budget : Budget} :
    ∀ {pts : List TestPoint} {nodes terms : Nat},
      Kernel.disjuncts n φ budget pts nodes terms ≠ .declined .malformed
  | [], _, _ => by simp [Kernel.disjuncts]
  | t :: ts, nodes, terms => by
    unfold Kernel.disjuncts
    split
    · simp
    dsimp only
    split
    · simp
    split
    · simp
    · split
      · simp
      · rename_i r h
        rw [← h]; exact Kernel.disjuncts_ne_malformed

/-- On an input of arity `n + 1`, `elimCore` never declines with `malformed`. -/
theorem Kernel.elimCore_ne_malformed {φ : Formula} (hφ : φ.Valid (n + 1)) (budget : Budget)
    {neg : Bool} :
    Kernel.elimCore n φ budget neg ≠ .declined .malformed := by
  unfold Kernel.elimCore
  split
  · rename_i h; exact absurd hφ h
  · dsimp only
    split
    · simp
    · split
      · unfold Kernel.degreeReason; split <;> simp
      · split
        · simp
        · split
          · simp
          · rename_i r h
            intro hr; cases hr; exact Kernel.disjuncts_ne_malformed h

/-- The public eliminator never reports `malformed`: its input is encoded at
the right arity, and the output always decodes. -/
theorem elim_ne_malformed (φ : QF (n + 1)) (budget : Budget) :
    elim φ budget ≠ .declined .malformed := by
  unfold elim
  split
  · rename_i ψ h
    obtain ⟨χ, hχ⟩ := decode_isSome (Kernel.elim_valid h)
    rw [hχ]; simp
  · rename_i r h
    intro hr
    cases hr
    unfold Kernel.elim at h
    split at h
    · unfold Kernel.checkSize at h; split_ifs at h <;> cases h
    · rename_i r' h'
      cases h
      exact Kernel.elimCore_ne_malformed φ.kernelBody_valid budget h'

end Hex.VirtualSubst
