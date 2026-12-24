/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Algebraic
public import HexRealClosureTheory.Scaled
public import HexRealClosureTheory.ExceptDecidableEq
public import HexSignDetTheory.QueryHandle
public import HexPolyTheory.Interpret
public import HexPolyTheory.Pseudo

public section

/-!
# Interpretation of simple algebraic extensions

Given a lawful coefficient interpretation `f` into a real closed field `K`, this file interprets a
selected-root `Context` and its `Element`s: `Context.rootValue` is the root chosen by the
descriptor, `Context.evalPoly` evaluates a stored polynomial there, and `Element.denote` evaluates a
stored representative.

The sign layer is proved correct: `Context.signQuery_spec`, `Context.intervalSign?_spec`,
`Context.singleSign?_spec` and `Context.signPoly_spec` show that the full sign computation, and each
shortcut whenever it returns `some sign`, gives the sign of the interpreted value, and
`Context.queryPoly_sign` and `Context.evalPoly_reduce` show query reduction and reduction by the
defining polynomial preserve it. Inversion uses the gcd and extended gcd of `Scaled`, which
invert each divisor's leading coefficient once per division, interpreted in
`HexRealClosureTheory.Scaled`. On
elements, `Element.denote_add`, `Element.denote_mul`, `Element.denote_inv`, `Element.denote_div` and
the related `denote` lemmas show the field operations are homomorphic under the interpretation
hypotheses, which include preservation of coefficient inversion, while `Element.equal_spec` and `Element.compare_spec`
show equality and comparison agree with the interpreted values.
-/

namespace Hex.RealClosure.Algebraic

open HexPolyTheory HexPolyTheory.Interpret HexRealRootsTheory

variable {E : Type u} {K : Type v} {Ctx : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
variable (h1 : f 1 = 1) (ha : ∀ a b, f (a + b) = f a + f b)
variable (hs : ∀ a b, f (a - b) = f a - f b)
variable (hm : ∀ a b, f (a * b) = f a * f b)
variable (hnat : ∀ n : Nat, f (n : E) = (n : K))
variable (hsign : ∀ a, coeffSign a = (SignType.sign (f a) : Int))

/-- The root selected by the actual shared descriptor in the supplied ambient
real closed field. This interpretation is never a core constructor argument. -/
@[expose] noncomputable def Context.rootValue (context : Context E Ctx coeffSign parent) : K :=
  context.root.root f hz h1 ha hs hm hnat hsign

/-- Evaluate a stored polynomial, with coefficients interpreted by `f`, at the selected root
`Context.rootValue`. -/
@[expose] noncomputable def Context.evalPoly (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : K :=
  (interpret f hz p).eval (context.rootValue f hz h1 ha hs hm hnat hsign)

variable (hn : ∀ a, f (-a) = -f a) (hi : ∀ a, f a⁻¹ = (f a)⁻¹)

include hz h1 ha hs hm hnat hsign hn hi in
/-- Native construction retains a prepared query domain whenever the actual
coefficient operations have the supplied lawful interpretation. -/
theorem Context.handle_success (context : Context E Ctx coeffSign parent) :
    ∃ handle : SignDet.QueryHandle context.root, context.handle = some handle := by
  rw [context.handle_checked]
  exact context.root.prepareQueries_success f hz h1 ha hs hm hnat hsign hn hi

include hz h1 ha hs hm hnat hsign hn hi in
/-- The original selected-sign producer cannot return an error under the
predecessor interpretation. `Context.buildSigns_eq` transfers this result to
the retained-domain adapter used by scalar arithmetic. -/
theorem Context.buildSigns_ne_error (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (error : SignDet.BuildError) :
    context.root.buildSigns [p] ≠ .error error := by
  obtain ⟨signs, h⟩ := context.root.buildSigns_success f hz h1 ha hs hm hnat hsign hn hi [p]
  rw [h]
  intro he
  cases he

/-- A polynomial of size at most one evaluates to the interpretation of its constant coefficient. -/
theorem Context.evalPoly_const (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (hsize : p.size ≤ 1) :
    context.evalPoly f hz h1 ha hs hm hnat hsign p = f (p.coeff 0) := by
  have hp : p = DensePoly.C (p.coeff 0) := by
    apply DensePoly.ext_coeff
    intro i
    rw [DensePoly.coeff_C]
    split
    · rename_i hi
      subst i
      rfl
    · exact DensePoly.coeff_eq_zero_of_size_le p (by omega)
  calc
    _ = context.evalPoly f hz h1 ha hs hm hnat hsign (DensePoly.C (p.coeff 0)) :=
      congrArg (context.evalPoly f hz h1 ha hs hm hnat hsign) hp
    _ = f (p.coeff 0) := by simp only [evalPoly, interpret_C, Polynomial.eval_C]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), the sign query on a stored
polynomial returns the sign of its value at the selected root. -/
theorem Context.signQuery_spec (context : Context E Ctx coeffSign parent) (p : DensePoly E) :
    context.signQuery p =
      (SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) : Int) := by
  by_cases hsize : p.size ≤ 1
  · rw [context.signQuery_const p hsize,
      context.evalPoly_const f hz h1 ha hs hm hnat hsign p hsize]
    exact hsign (p.coeff 0)
  · obtain ⟨signs, h⟩ := context.root.buildSigns_success f hz h1 ha hs hm hnat hsign hn hi [p]
    rw [context.signQuery_of_success p signs h (by omega)]
    exact signs.value_at_root f hz h1 ha hs hm hnat hsign

/-- The selected root is a root of the interpreted defining polynomial `context.root.raw.head`. -/
theorem Context.evalPoly_head (context : Context E Ctx coeffSign parent) :
    context.evalPoly f hz h1 ha hs hm hnat hsign context.root.raw.head = 0 := by
  have hr := (context.root.root_spec f hz h1 ha hs hm hnat hsign).1
  exact ((Tarski.mem_rootsIn_iff _ (context.root.head_ne_zero f hz) _ _ _).mp hr).1

include hn in
/-- The actual positive pseudo-remainder retains the selected-root sign.
No division law or field structure on stored coefficients is required. -/
theorem Context.queryPoly_sign (context : Context E Ctx coeffSign parent) (p : DensePoly E) :
    SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign (context.queryPoly p)) =
      SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) := by
  unfold Context.queryPoly
  split
  · rfl
  · split
    · rfl
    · rw [context.queryRemainder_eq]
      have hhead : context.root.raw.head ≠ 0 := by
        intro h
        apply context.root.head_ne_zero f hz
        simp only [h, interpret_zero]
      have hsignNeg : ∀ a, coeffSign a < 0 ↔ f a < 0 := by
        intro a
        rw [hsign]
        rcases lt_trichotomy (f a) 0 with h | h | h
        · simp [_root_.sign_neg h, h]
        · simp [h]
        · simp [_root_.sign_pos h, not_lt.mpr h.le]
      have hpos := positive_multiplier f hz h1 ha hs hm hn coeffSign hsignNeg p
        context.root.raw.head hhead
      have he := congrArg
        (fun q : Polynomial K => q.eval (context.rootValue f hz h1 ha hs hm hnat hsign))
        (positive_reconstruct f hz h1 ha hs hm hn coeffSign p context.root.raw.head)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add] at he
      change f (DensePoly.positivePseudoDiv coeffSign p context.root.raw.head).multiplier *
          context.evalPoly f hz h1 ha hs hm hnat hsign p =
        (interpret f hz (DensePoly.positivePseudoDiv coeffSign p context.root.raw.head).quotient).eval
            (context.rootValue f hz h1 ha hs hm hnat hsign) *
          context.evalPoly f hz h1 ha hs hm hnat hsign context.root.raw.head +
        context.evalPoly f hz h1 ha hs hm hnat hsign
          (DensePoly.positivePseudoDiv coeffSign p context.root.raw.head).remainder at he
      rw [context.evalPoly_head f hz h1 ha hs hm hnat hsign, mul_zero, zero_add] at he
      rw [← he, _root_.sign_mul, _root_.sign_pos hpos, one_mul]

omit [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] [LinearOrder K]
  [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem linear_eval (p : DensePoly E) (small : p.size ≤ 2) (x : K) :
    (interpret f hz p).eval x = f (p.coeff 0) + f (p.coeff 1) * x := by
  have polynomial : interpret f hz p =
      Polynomial.C (f (p.coeff 0)) + Polynomial.C (f (p.coeff 1)) * Polynomial.X := by
    ext i
    rcases i with _ | i
    · simp [coeff_interpret]
    · rcases i with _ | i
      · simp [coeff_interpret]
      · rw [coeff_interpret, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
        simp
        exact (hz _).mpr rfl
  rw [polynomial]
  simp

omit [DecidableEq K] [IsRealClosed K] in
private theorem linear_pos {a b lower upper x : K}
    (bounds : lower ≤ x ∧ x ≤ upper)
    (left : 0 < a + b * lower) (right : 0 < a + b * upper) : 0 < a + b * x := by
  by_cases nonnegative : 0 ≤ b
  · have monotone := mul_le_mul_of_nonneg_left bounds.1 nonnegative
    linarith
  · have antitone := mul_le_mul_of_nonpos_left bounds.2 (le_of_lt (lt_of_not_ge nonnegative))
    linarith

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem sign_pos_iff (x : K) : (SignType.sign x : Int) = 1 ↔ 0 < x := by
  constructor
  · intro h
    have sign : SignType.sign x = 1 := by
      cases chosen : SignType.sign x <;> simp [chosen] at h ⊢
    exact sign_eq_one_iff.mp sign
  · intro h
    rw [sign_eq_one_iff.mpr h]
    rfl

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem sign_neg_iff (x : K) : (SignType.sign x : Int) = -1 ↔ x < 0 := by
  constructor
  · intro h
    have sign : SignType.sign x = -1 := by
      cases chosen : SignType.sign x <;> simp [chosen] at h ⊢
    exact sign_eq_neg_one_iff.mp sign
  · intro h
    rw [sign_eq_neg_one_iff.mpr h]
    rfl

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem sign_zero_iff (x : K) : (SignType.sign x : Int) = 0 ↔ x = 0 := by
  constructor
  · intro h
    have sign : SignType.sign x = 0 := by
      cases chosen : SignType.sign x <;> simp [chosen] at h ⊢
    exact sign_eq_zero_iff.mp sign
  · intro h
    simp [h]

omit [DecidableEq K] [IsRealClosed K] in
private theorem linear_lower_sign {a b lower upper x : K}
    (bounds : lower < x ∧ x < upper) (zero : a + b * lower = 0) :
    SignType.sign (a + b * x) = SignType.sign (a + b * upper) := by
  have coefficient : a = -b * lower := by linarith
  have identity : (a + b * x) * (upper - lower) = (a + b * upper) * (x - lower) := by
    rw [coefficient]
    ring
  have signs := congrArg SignType.sign identity
  simpa only [_root_.sign_mul, _root_.sign_pos (sub_pos.mpr (lt_trans bounds.1 bounds.2)),
    _root_.sign_pos (sub_pos.mpr bounds.1), mul_one] using signs

omit [DecidableEq K] [IsRealClosed K] in
private theorem linear_upper_sign {a b lower upper x : K}
    (bounds : lower < x ∧ x < upper) (zero : a + b * upper = 0) :
    SignType.sign (a + b * x) = SignType.sign (a + b * lower) := by
  have coefficient : a = -b * upper := by linarith
  have identity : (a + b * x) * (upper - lower) = (a + b * lower) * (upper - x) := by
    rw [coefficient]
    ring
  have signs := congrArg SignType.sign identity
  simpa only [_root_.sign_mul, _root_.sign_pos (sub_pos.mpr (lt_trans bounds.1 bounds.2)),
    _root_.sign_pos (sub_pos.mpr bounds.2), mul_one] using signs

include h1 ha hs hm hnat hsign in
/-- If `f` preserves and reflects zero, preserves `1`, `+`, `-`, `*` and natural-number casts,
and agrees with `coeffSign` on signs, the interpreted defining polynomial is squarefree, as
checked by the accepted descriptor. -/
theorem Context.head_squarefree (context : Context E Ctx coeffSign parent) :
    Squarefree (interpret f hz context.root.raw.head) := by
  obtain ⟨_, _, hc, _⟩ := SignDet.RawDescriptor.check_eq context.root.accepted
  exact (context.root.evidence.check_domain f hz h1 ha hs hm hnat coeffSign hsign
    parent context.root.raw.head context.root.raw.lower context.root.raw.upper
      context.root.raw.queries hc).2.1

omit [DecidableEq K] in
/-- A squarefree polynomial changes sign across a root that is its only root
in an interval: the values at the ends have opposite signs. -/
private theorem sign_change_of_unique_root (h : Polynomial K) (sq : Squarefree h)
    {lo x hi : K} (hlo : lo < x) (hhi : x < hi) (hx : h.eval x = 0)
    (unique : ∀ y, lo ≤ y → y ≤ hi → h.eval y = 0 → y = x) :
    h.eval lo * h.eval hi < 0 := by
  have hroot : h.IsRoot x := hx
  set g := h /ₘ (Polynomial.X - Polynomial.C x)
  have factor : (Polynomial.X - Polynomial.C x) * g = h :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have gx : g.eval x ≠ 0 := by
    intro gzero
    have hg : (Polynomial.X - Polynomial.C x) ∣ g := Polynomial.dvd_iff_isRoot.mpr gzero
    obtain ⟨r, hr⟩ := hg
    have hdiv : (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C x) ∣ h :=
      ⟨r, by rw [← factor, hr, mul_assoc]⟩
    exact Polynomial.not_isUnit_X_sub_C x (sq _ hdiv)
  have noRoot : ∀ y ∈ Set.Icc lo hi, g.eval y ≠ 0 := by
    intro y hy gy
    have hy0 : h.eval y = 0 := by
      rw [← factor, Polynomial.eval_mul, gy, mul_zero]
    have := unique y hy.1 hy.2 hy0
    subst this
    exact gx gy
  have gpos := Polynomial.eval_mul_pos_of_no_roots g (le_of_lt (lt_trans hlo hhi)) noRoot
  have hlo' : h.eval lo = (lo - x) * g.eval lo := by
    rw [← factor, Polynomial.eval_mul]; simp
  have hhi' : h.eval hi = (hi - x) * g.eval hi := by
    rw [← factor, Polynomial.eval_mul]; simp
  rw [hlo', hhi']
  have hneg : (lo - x) * (hi - x) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlo) (sub_pos.mpr hhi)
  nlinarith [mul_neg_of_neg_of_pos hneg gpos]

omit [DecidableEq K] [IsRealClosed K] in
private theorem linear_side_sign {A B c t s : K} (hc : A + B * c = 0) (ht : t < c) (hs : s < c) :
    SignType.sign (A + B * t) = SignType.sign (A + B * s) := by
  have et : A + B * t = B * (t - c) := by linear_combination hc
  have es : A + B * s = B * (s - c) := by linear_combination hc
  rw [et, es, _root_.sign_mul, _root_.sign_mul, _root_.sign_neg (sub_neg.mpr ht),
    _root_.sign_neg (sub_neg.mpr hs)]

omit [DecidableEq K] [IsRealClosed K] in
private theorem linear_side_sign' {A B c t s : K} (hc : A + B * c = 0) (ht : c < t) (hs : c < s) :
    SignType.sign (A + B * t) = SignType.sign (A + B * s) := by
  have et : A + B * t = B * (t - c) := by linear_combination hc
  have es : A + B * s = B * (s - c) := by linear_combination hc
  rw [et, es, _root_.sign_mul, _root_.sign_mul, _root_.sign_pos (sub_pos.mpr ht),
    _root_.sign_pos (sub_pos.mpr hs)]

include hn hi in
/-- A cached root count of one leaves only the selected root in the interval. -/
theorem Context.rootsIn_singleton (context : Context E Ctx coeffSign parent)
    (handle : SignDet.QueryHandle context.root) (cached : context.handle = some handle)
    (count : context.rootCount = some 1) :
    Tarski.rootsIn (interpret f hz context.root.raw.head) (context.root.raw.lower.map f)
        (context.root.raw.upper.map f) =
      {context.rootValue f hz h1 ha hs hm hnat hsign} := by
  have binding : context.rootCount = some (Sturm.countPrepared handle.domain) := by
    rw [context.count_checked, cached]
    rfl
  have count_eq : Sturm.countPrepared handle.domain = 1 :=
    Option.some.inj (binding.symm.trans count)
  obtain ⟨operation, head, lower, upper⟩ := handle.bindings
  have counted := HexSturmTheory.countPrepared_sound f hz h1 ha hs hm hnat
    coeffSign hsign hn hi handle.domain operation
  rw [head, lower, upper, count_eq] at counted
  have cardinal : (Tarski.rootsIn (interpret f hz context.root.raw.head)
      (context.root.raw.lower.map f) (context.root.raw.upper.map f)).card = 1 := by
    exact_mod_cast counted.symm
  obtain ⟨x, singleton⟩ := Finset.card_eq_one.mp cardinal
  have chosen := (context.root.root_spec f hz h1 ha hs hm hnat hsign).1
  rw [singleton, Finset.mem_singleton] at chosen
  rw [singleton]
  exact congrArg _ chosen.symm

include hn hi in
/-- The one-evaluation side test for a crossing linear query in a count-one
interval: the query vanishes at `c` inside the interval, and the squarefree
defining polynomial's sign at `c` against its sign at the upper endpoint
places the selected root on one side of `c`. -/
theorem Context.rootSide_spec (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (size : p.size = 2) (lo up : E)
    (hlo : context.root.raw.lower = .finite lo) (hup : context.root.raw.upper = .finite up)
    (strict : coeffSign (p.eval lo) = 1 ∨ coeffSign (p.eval lo) = -1)
    (opposite : coeffSign (p.eval up) = 0 - coeffSign (p.eval lo))
    (count : context.rootCount = some 1) (sign : Int)
    (accepted : context.rootSide p up (coeffSign (p.eval lo)) (coeffSign (p.eval up)) =
      some sign) :
    sign = (SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) : Int) := by
  -- The selected root and its interval.
  set x := context.rootValue f hz h1 ha hs hm hnat hsign with hxdef
  have chosen := (context.root.root_spec f hz h1 ha hs hm hnat hsign).1
  have bounds := ((Tarski.mem_rootsIn _ _ _ _).mp chosen).2
  simp only [hlo, hup, Endpoint.map, Tarski.inInterval_finite] at bounds
  change f lo < x ∧ x < f up at bounds
  set H := interpret f hz context.root.raw.head
  have hH : H ≠ 0 := context.root.head_ne_zero f hz
  have hx : H.eval x = 0 := context.evalPoly_head f hz h1 ha hs hm hnat hsign
  -- Exactly one root of the defining polynomial in the interval.
  obtain ⟨handle, cached⟩ := context.handle_success f hz h1 ha hs hm hnat hsign hn hi
  have singleton := context.rootsIn_singleton f hz h1 ha hs hm hnat hsign hn hi handle cached count
  have unique : ∀ y, f lo < y → y < f up → H.eval y = 0 → y = x := by
    intro y h₁ h₂ h₃
    have mem : y ∈ Tarski.rootsIn H (context.root.raw.lower.map f)
        (context.root.raw.upper.map f) := by
      rw [Tarski.mem_rootsIn_iff _ hH]
      simp only [hlo, hup, Endpoint.map, Tarski.inInterval_finite]
      exact ⟨h₃, h₁, h₂⟩
    rw [singleton, Finset.mem_singleton] at mem
    exact mem
  -- The query as a linear function and its root `c`.
  set A := f (p.coeff 0)
  set B := f (p.coeff 1)
  have atPoint : ∀ point : E, coeffSign (p.eval point) =
      (SignType.sign (A + B * f point) : Int) := by
    intro point
    rw [hsign, ← eval_interpret f hz ha hm, linear_eval f hz p (by omega)]
  have left := atPoint lo
  have right := atPoint up
  have hPU : (0 < A + B * f lo ∧ A + B * f up < 0) ∨ (A + B * f lo < 0 ∧ 0 < A + B * f up) := by
    rw [right, left] at opposite
    rcases strict with h | h <;> rw [left] at h
    · rw [h] at opposite
      exact Or.inl ⟨(sign_pos_iff _).mp h, (sign_neg_iff _).mp opposite⟩
    · rw [h] at opposite
      exact Or.inr ⟨(sign_neg_iff _).mp h, (sign_pos_iff _).mp opposite⟩
  have hprodLU : (A + B * f lo) * (A + B * f up) < 0 := by
    rcases hPU with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_neg_of_pos_of_neg h₁ h₂
    · exact mul_neg_of_neg_of_pos h₁ h₂
  have hB : B ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, add_zero] at hprodLU
    nlinarith [mul_self_nonneg A]
  set c := f ((0 - p.coeff 0) * (p.coeff 1)⁻¹)
  have hc : c = -A / B := by
    simp only [c, hm, hs, hi, (hz 0).mpr rfl, A, B]
    change (0 - A) * B⁻¹ = _
    ring
  have hroot : A + B * c = 0 := by
    rw [hc]; field_simp; ring
  have inside : f lo < c ∧ c < f up := by
    have el : A + B * f lo = B * (f lo - c) := by linear_combination hroot
    have eu : A + B * f up = B * (f up - c) := by linear_combination hroot
    rw [el, eu] at hprodLU
    have hBB : 0 < B * B := mul_self_pos.mpr hB
    have hside : (f lo - c) * (f up - c) < 0 := by
      by_contra hge
      push Not at hge
      nlinarith
    have hlu := lt_trans bounds.1 bounds.2
    constructor
    · by_contra hge
      push Not at hge
      nlinarith
    · by_contra hge
      push Not at hge
      nlinarith
  -- Evaluate the decision.
  have atRoot : coeffSign (context.root.raw.head.eval ((0 - p.coeff 0) * (p.coeff 1)⁻¹)) =
      (SignType.sign (H.eval c) : Int) := by
    rw [hsign, ← eval_interpret f hz ha hm]
  have atUpper : coeffSign (context.root.raw.head.eval up) =
      (SignType.sign (H.eval (f up)) : Int) := by
    rw [hsign, ← eval_interpret f hz ha hm]
  rw [Context.evalPoly, linear_eval f hz p (by omega), ← hxdef]
  unfold Context.rootSide at accepted
  simp only [atRoot, atUpper] at accepted
  split at accepted
  · rename_i zero
    have hcz : H.eval c = 0 := (sign_zero_iff _).mp zero
    have hcx := unique c inside.1 inside.2 hcz
    rw [← Option.some.inj accepted, ← hcx, hroot]
    simp
  · rename_i nonzero
    have hcz : H.eval c ≠ 0 := fun h => nonzero (by simp [h])
    split at accepted
    · cases accepted
    · rename_i upperNonzero
      have huz : H.eval (f up) ≠ 0 := fun h => upperNonzero (by simp [h])
      split at accepted
      · rename_i same
        -- The selected root lies below `c`.
        have below : x < c := by
          by_contra hge
          push Not at hge
          have hne : x ≠ c := fun h => hcz (h ▸ hx)
          have hgt : c < x := lt_of_le_of_ne hge (Ne.symm hne)
          have crossing := sign_change_of_unique_root H
            (context.head_squarefree f hz h1 ha hs hm hnat hsign) hgt bounds.2 hx
            (fun y h₁ h₂ h₃ => unique y (lt_of_lt_of_le inside.1 h₁)
              (lt_of_le_of_ne h₂ (fun h => huz (h ▸ h₃))) h₃)
          rcases lt_or_gt_of_ne hcz with h | h <;> rcases lt_or_gt_of_ne huz with k | k
          · nlinarith [mul_pos_of_neg_of_neg h k]
          · rw [(sign_neg_iff _).mpr h, (sign_pos_iff _).mpr k] at same; cases same
          · rw [(sign_pos_iff _).mpr h, (sign_neg_iff _).mpr k] at same; cases same
          · nlinarith [mul_pos h k]
        rw [← Option.some.inj accepted, left,
          linear_side_sign hroot below inside.1]
      · rename_i differ
        -- The defining polynomial changes sign on `(c, upper)`, so the root is there.
        have hprod : H.eval c * H.eval (f up) < 0 := by
          rcases lt_or_gt_of_ne hcz with h | h <;> rcases lt_or_gt_of_ne huz with k | k
          · rw [(sign_neg_iff _).mpr h, (sign_neg_iff _).mpr k] at differ; exact absurd rfl differ
          · exact mul_neg_of_neg_of_pos h k
          · exact mul_neg_of_pos_of_neg h k
          · rw [(sign_pos_iff _).mpr h, (sign_pos_iff _).mpr k] at differ; exact absurd rfl differ
        obtain ⟨y, hy, hy0⟩ := Polynomial.exists_root_Ioo_of_mul_neg H inside.2 hprod
        have hyx := unique y (lt_trans inside.1 hy.1) hy.2 hy0
        have above : c < x := hyx ▸ hy.1
        rw [← Option.some.inj accepted, right,
          linear_side_sign' hroot above inside.2]

include hn hi in
/-- The executable endpoint shortcut has the same selected-root sign over any
lawful ordered real closed coefficient interpretation. -/
theorem Context.intervalSign?_spec (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (sign : Int) (accepted : context.intervalSign? p = some sign) :
    sign = (SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) : Int) := by
  unfold Context.intervalSign? at accepted
  split at accepted
  · rename_i size
    cases lower : context.root.raw.lower <;> cases upper : context.root.raw.upper <;>
      simp only [lower, upper, reduceCtorEq] at accepted
    rename_i a b
    have bounds := ((Tarski.mem_rootsIn _ _ _ _).mp
      (context.root.root_spec f hz h1 ha hs hm hnat hsign).1).2
    simp only [lower, upper, Endpoint.map, Tarski.inInterval_finite] at bounds
    change f a < context.rootValue f hz h1 ha hs hm hnat hsign ∧
      context.rootValue f hz h1 ha hs hm hnat hsign < f b at bounds
    have atEndpoint : ∀ point : E, coeffSign (p.eval point) =
        (SignType.sign (f (p.coeff 0) + f (p.coeff 1) * f point) : Int) := by
      intro point
      rw [hsign, ← eval_interpret f hz ha hm, linear_eval f hz p (by omega)]
    rw [Context.evalPoly, linear_eval f hz p (by omega)]
    split at accepted
    · rename_i zero
      have equal : coeffSign (p.eval b) = sign := Option.some.inj accepted
      have left := (sign_zero_iff _).mp ((atEndpoint a).symm.trans zero)
      rw [← equal, atEndpoint b, linear_lower_sign bounds left]
    · split at accepted
      · rename_i zero
        have equal : coeffSign (p.eval a) = sign := Option.some.inj accepted
        have right := (sign_zero_iff _).mp ((atEndpoint b).symm.trans zero)
        rw [← equal, atEndpoint a, linear_upper_sign bounds right]
      · split at accepted
        · cases accepted
        · rename_i strict
          have strict := not_not.mp strict
          split at accepted
          · rename_i same
            have checked := And.intro strict same
            have equal : coeffSign (p.eval a) = sign := Option.some.inj accepted
            rcases checked.1 with positive | negative
            · have left := (sign_pos_iff _).mp ((atEndpoint a).symm.trans positive)
              have right := (sign_pos_iff _).mp ((atEndpoint b).symm.trans (checked.2.trans positive))
              rw [sign_eq_one_iff.mpr (linear_pos ⟨bounds.1.le, bounds.2.le⟩ left right)]
              exact equal.symm.trans positive
            · have left := (sign_neg_iff _).mp ((atEndpoint a).symm.trans negative)
              have right := (sign_neg_iff _).mp ((atEndpoint b).symm.trans (checked.2.trans negative))
              have result : f (p.coeff 0) + f (p.coeff 1) * context.rootValue f hz h1 ha hs hm hnat hsign < 0 := by
                have positive := linear_pos (a := -f (p.coeff 0)) (b := -f (p.coeff 1))
                  ⟨bounds.1.le, bounds.2.le⟩ (by linarith) (by linarith)
                linarith
              rw [sign_eq_neg_one_iff.mpr result]
              exact equal.symm.trans negative
          · split at accepted
            · rename_i crossing
              have side := context.rootSide_spec f hz h1 ha hs hm hnat hsign hn hi p size a b
                lower upper strict crossing.1 crossing.2 sign accepted
              rwa [Context.evalPoly, linear_eval f hz p (by omega)] at side
            · cases accepted
  · cases accepted

include hn hi in
/-- The direct prepared scalar query agrees with the descriptor's chosen root
when the actual complete interval count is one. Thom constraints remain in the
fallback for intervals containing several roots. -/
theorem Context.singleSign?_spec (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (sign : Int) (accepted : context.singleSign? p = some sign) :
    sign = (SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) : Int) := by
  unfold Context.singleSign? at accepted
  cases cached : context.handle with
  | none => simp [cached] at accepted
  | some handle =>
    simp only [cached] at accepted
    split at accepted
    · rename_i single
      have equal := Option.some.inj accepted
      have singleton := context.rootsIn_singleton f hz h1 ha hs hm hnat hsign hn hi handle
        cached single
      obtain ⟨operation, head, lower, upper⟩ := handle.bindings
      have query := HexSturmTheory.queryPrepared_sound f hz h1 ha hs hm hnat
        coeffSign hsign hn hi handle.domain operation p
      rw [head, lower, upper, Tarski.rootSum_singleton _ _ _ _ _ singleton] at query
      exact equal.symm.trans query
    · cases accepted

include hn hi in
/-- Query reduction preserves the existing interpretation of actual native signs. -/
theorem Context.signPoly_spec (context : Context E Ctx coeffSign parent) (p : DensePoly E) :
    context.signPoly p =
      (SignType.sign (context.evalPoly f hz h1 ha hs hm hnat hsign p) : Int) := by
  unfold Context.signPoly
  dsimp only
  split
  · rename_i small
    rw [← context.queryPoly_sign f hz h1 ha hs hm hnat hsign hn,
      context.evalPoly_const f hz h1 ha hs hm hnat hsign (context.queryPoly p) small]
    exact hsign _
  · cases accepted : context.intervalSign? (context.queryPoly p) with
    | none =>
      cases direct : context.singleSign? (context.queryPoly p) with
      | none =>
        rw [context.signQuery_spec f hz h1 ha hs hm hnat hsign hn hi,
          context.queryPoly_sign f hz h1 ha hs hm hnat hsign hn]
      | some sign =>
        rw [context.singleSign?_spec f hz h1 ha hs hm hnat hsign hn hi _ sign direct,
          context.queryPoly_sign f hz h1 ha hs hm hnat hsign hn]
    | some sign =>
      rw [context.intervalSign?_spec f hz h1 ha hs hm hnat hsign hn hi _ sign accepted,
        context.queryPoly_sign f hz h1 ha hs hm hnat hsign hn]

/-- Reduction by the defining polynomial does not change the value at the selected root. -/
theorem Context.evalPoly_reduce (context : Context E Ctx coeffSign parent) (p : DensePoly E) :
    context.evalPoly f hz h1 ha hs hm hnat hsign (context.reduce p) =
      context.evalPoly f hz h1 ha hs hm hnat hsign p := by
  unfold Context.reduce
  split
  · rename_i hreduce
    have hmonic := context.monic_of_reduce hreduce
    unfold evalPoly
    have hr := congrArg Prod.snd
      (interpret_divModMonic f hz hs hm h1 p context.root.raw.head hmonic)
    dsimp only at hr
    rw [hr]
    have he := congrArg
      (fun q : Polynomial K => q.eval (context.rootValue f hz h1 ha hs hm hnat hsign))
      (EuclideanDomain.div_add_mod (interpret f hz p) (interpret f hz context.root.raw.head))
    have hzero := context.evalPoly_head f hz h1 ha hs hm hnat hsign
    change (interpret f hz context.root.raw.head).eval
      (context.rootValue f hz h1 ha hs hm hnat hsign) = 0 at hzero
    simpa only [Polynomial.eval_add, Polynomial.eval_mul,
      hzero, zero_mul, zero_add] using he
  · rfl

include hz h1 ha hs hm hnat hsign hn hi in
/-- A supplied checked selected-sign certificate on the actual reduced query
proves the exact scalar fact needed to restore a coefficient. The producer is
not a premise: correctness of the total sign operation identifies its result
with the same root value proved by the supplied replay. -/
theorem Context.signPoly_checked (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (signs : SignDet.SelectedSigns context.root [context.queryPoly p]) :
    context.signPoly p = signs.value := by
  rw [context.signPoly_spec f hz h1 ha hs hm hnat hsign hn hi,
    ← context.queryPoly_sign f hz h1 ha hs hm hnat hsign hn p]
  exact (signs.value_at_root f hz h1 ha hs hm hnat hsign).symm

/-- The zero polynomial evaluates to zero. -/
theorem Context.evalPoly_zero (context : Context E Ctx coeffSign parent) :
    context.evalPoly f hz h1 ha hs hm hnat hsign 0 = 0 := by
  simp [evalPoly]


namespace Element

variable {context : Context E Ctx coeffSign parent}

/-- Evaluate the stored representative at the descriptor's selected root. -/
@[expose] noncomputable def denote (a : Element context) : K :=
  context.evalPoly f hz h1 ha hs hm hnat hsign a.polynomial

/-- The zero element denotes zero. -/
@[simp] theorem denote_zero : denote f hz h1 ha hs hm hnat hsign (0 : Element context) = 0 := by
  rw [denote, polynomial_zero]
  exact context.evalPoly_zero f hz h1 ha hs hm hnat hsign

include hn hi in
/-- The cached sign belongs to the actual selected value. -/
theorem sign_spec (a : Element context) :
    a.sign = (SignType.sign (a.denote f hz h1 ha hs hm hnat hsign) : Int) := by
  cases h : a.stored with
  | none =>
    simp only [sign, polynomial, denote, h]
    rw [context.evalPoly_zero f hz h1 ha hs hm hnat hsign]
    simp only [_root_.sign_zero, SignType.coe_zero]
  | some p =>
    simp only [sign, polynomial, denote, h]
    rw [← p.checked]
    exact context.signPoly_spec f hz h1 ha hs hm hnat hsign hn hi p.polynomial

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem int_sign_zero (x : K) : (SignType.sign x : Int) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply sign_eq_zero_iff.mp
    cases hx : SignType.sign x <;> simp_all
  · intro h
    subst x
    simp only [_root_.sign_zero, SignType.coe_zero]

include hn hi in
/-- Zero is canonical even though nonzero representatives need not be. -/
theorem denote_eq_zero (a : Element context) :
    a.denote f hz h1 ha hs hm hnat hsign = 0 ↔ a = 0 := by
  rw [← int_sign_zero, ← a.sign_spec f hz h1 ha hs hm hnat hsign hn hi]
  exact a.sign_eq_zero

include hn hi in
/-- Packing performs a sign query and may retain a monic remainder; neither
branch changes the selected value. -/
theorem denote_ofPoly (p : DensePoly E) :
    (ofPoly (context := context) p).denote f hz h1 ha hs hm hnat hsign =
      context.evalPoly f hz h1 ha hs hm hnat hsign p := by
  unfold denote polynomial
  rw [stored_ofPoly]
  by_cases hzero : context.signPoly (context.reduce p) = 0
  · simp only [hzero, ↓reduceDIte]
    have hv : context.evalPoly f hz h1 ha hs hm hnat hsign (context.reduce p) = 0 := by
      apply (int_sign_zero _).mp
      rw [← context.signPoly_spec f hz h1 ha hs hm hnat hsign hn hi]
      exact hzero
    rw [context.evalPoly_zero f hz h1 ha hs hm hnat hsign,
      ← context.evalPoly_reduce f hz h1 ha hs hm hnat hsign p, hv]
  · simp only [hzero, ↓reduceDIte]
    exact context.evalPoly_reduce f hz h1 ha hs hm hnat hsign p

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), addition of elements is addition
of their values in `K`. -/
theorem denote_add (a b : Element context) :
    (a + b).denote f hz h1 ha hs hm hnat hsign =
      a.denote f hz h1 ha hs hm hnat hsign + b.denote f hz h1 ha hs hm hnat hsign := by
  change (ofPoly (context := context) _).denote f hz h1 ha hs hm hnat hsign = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [denote, Context.evalPoly, interpret_add f hz ha, Polynomial.eval_add]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), subtraction of elements is
subtraction of their values in `K`. -/
theorem denote_sub (a b : Element context) :
    (a - b).denote f hz h1 ha hs hm hnat hsign =
      a.denote f hz h1 ha hs hm hnat hsign - b.denote f hz h1 ha hs hm hnat hsign := by
  change (ofPoly (context := context) _).denote f hz h1 ha hs hm hnat hsign = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [denote, Context.evalPoly, interpret_sub f hz hs, Polynomial.eval_sub]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), negation of an element negates
its value in `K`. -/
theorem denote_neg (a : Element context) :
    (-a).denote f hz h1 ha hs hm hnat hsign =
      -(a.denote f hz h1 ha hs hm hnat hsign) := by
  change (ofPoly (context := context) (0 - a.polynomial)).denote f hz h1 ha hs hm hnat hsign = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [denote, Context.evalPoly, interpret_sub f hz hs, interpret_zero,
    zero_sub, Polynomial.eval_neg]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), multiplication of elements is
multiplication of their values in `K`. -/
theorem denote_mul (a b : Element context) :
    (a * b).denote f hz h1 ha hs hm hnat hsign =
      a.denote f hz h1 ha hs hm hnat hsign * b.denote f hz h1 ha hs hm hnat hsign := by
  change (ofPoly (context := context) _).denote f hz h1 ha hs hm hnat hsign = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [denote, Context.evalPoly, interpret_mul f hz ha hm, Polynomial.eval_mul]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), the element `1` denotes `1`. -/
theorem denote_one : (1 : Element context).denote f hz h1 ha hs hm hnat hsign = 1 := by
  change (ofPoly 1).denote _ _ _ _ _ _ _ _ = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [Context.evalPoly, interpret_one f hz h1, Polynomial.eval_one]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), the natural-number cast into
elements denotes the same natural number in `K`. -/
theorem denote_nat (n : Nat) :
    (n : Element context).denote f hz h1 ha hs hm hnat hsign = (n : K) := by
  change (ofPoly (DensePoly.C (n : E))).denote _ _ _ _ _ _ _ _ = _
  rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [Context.evalPoly, interpret_C, Polynomial.eval_C, hnat]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), `Element.equal` decides equality
of the values in `K`, not of the stored representatives. -/
theorem equal_spec (a b : Element context) : a.equal b = true ↔
    a.denote f hz h1 ha hs hm hnat hsign = b.denote f hz h1 ha hs hm hnat hsign := by
  rw [equal, decide_eq_true_eq, sign_spec f hz h1 ha hs hm hnat hsign hn hi,
    int_sign_zero, denote_sub f hz h1 ha hs hm hnat hsign hn hi, sub_eq_zero]

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), the element built from a
coefficient `c` denotes the interpretation `f c`. -/
theorem denote_ofCoeff (c : E) :
    (ofCoeff (context := context) c).denote f hz h1 ha hs hm hnat hsign = f c := by
  rw [ofCoeff, denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
  simp only [Context.evalPoly, interpret_C, Polynomial.eval_C]

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem int_sign_neg (x : K) : (SignType.sign x : Int) < 0 ↔ x < 0 := by
  rw [← (sign_eq_neg_one_iff (a := x))]
  cases SignType.sign x <;> decide

include hn hi in
/-- Comparison uses the same selected values as arithmetic and semantic equality. -/
theorem compare_spec (a b : Element context) :
    a.compare b =
      if a.denote f hz h1 ha hs hm hnat hsign < b.denote f hz h1 ha hs hm hnat hsign then .lt
      else if a.denote f hz h1 ha hs hm hnat hsign = b.denote f hz h1 ha hs hm hnat hsign
        then .eq else .gt := by
  simp only [compare, sign_spec f hz h1 ha hs hm hnat hsign hn hi,
    denote_sub f hz h1 ha hs hm hnat hsign hn hi, int_sign_neg, int_sign_zero,
    sub_neg, sub_eq_zero]

variable (hd : ∀ a b, f (a / b) = f a / f b)

omit [Neg E] [NatCast E] [Div E] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
include hs hm hi in
/-- The computed complementary factor transfers through a zero-reflecting
coefficient interpretation, without injectivity or field laws on storage. -/
theorem inverseFactors_map (head p : DensePoly E) :
    DensePoly.Interpret.map f hz (inverseFactors head p).2 =
      (DensePoly.divMod (DensePoly.Interpret.map f hz head)
        (DensePoly.monicize (DensePoly.gcd (DensePoly.Interpret.map f hz head)
          (DensePoly.Interpret.map f hz p)))).1 := by
  rw [inverseFactors_eq]
  dsimp only
  split
  · next hsize =>
    rw [← Scaled.map_gcd_eq_gcd f hz hs hm hi, ← DensePoly.Interpret.map_monicize f hz hm hi]
    let G := DensePoly.Interpret.map f hz
      (DensePoly.monicize (Scaled.gcd head p))
    have hG : G.size = 1 := by simpa only [G, DensePoly.Interpret.map_size] using hsize
    have hraw : DensePoly.gcd (DensePoly.Interpret.map f hz head)
        (DensePoly.Interpret.map f hz p) ≠ 0 := by
      intro hzero
      have h0 : G = 0 := by
        simp only [G, DensePoly.Interpret.map_monicize f hz hm hi,
          Scaled.map_gcd_eq_gcd f hz hs hm hi, hzero, DensePoly.monicize_zero]
      rw [h0] at hG
      exact absurd hG (by simp [DensePoly.size_zero])
    have hmonic : G.Monic := by
      simpa only [G, DensePoly.Interpret.map_monicize f hz hm hi,
        Scaled.map_gcd_eq_gcd f hz hs hm hi] using DensePoly.monicize_monic hraw
    have hone : G = 1 := by
      rw [DensePoly.eq_C_leadingCoeff_of_size_one hG,
        DensePoly.leadingCoeff_eq_one_of_monic hmonic]
      rfl
    change _ = (DensePoly.divMod _ G).1
    rw [hone]
    have hne : (1 : DensePoly K) ≠ 0 := by
      intro h0
      rw [← hone] at h0
      rw [h0] at hG
      exact absurd hG (by simp [DensePoly.size_zero])
    have h := DensePoly.divMod_mul_field
      (DensePoly.Interpret.map f hz head) 1 hne
    rw [DensePoly.mul_one_right_poly] at h
    exact h.symm
  · have h := congrArg Prod.fst (Scaled.map_divMod_eq_divMod f hz hs hm hi
      head (DensePoly.monicize
        (Scaled.gcd head p)))
    dsimp only at h
    rw [h, DensePoly.Interpret.map_monicize f hz hm hi,
      Scaled.map_gcd_eq_gcd f hz hs hm hi]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
include hs hm hi in
/-- The complementary factor of an element, through the interpretation. -/
theorem cofactor_map (a : Element context) :
    DensePoly.Interpret.map f hz a.inverseFactor.2 =
      (DensePoly.divMod (DensePoly.Interpret.map f hz context.root.raw.head)
        (DensePoly.monicize (DensePoly.gcd
          (DensePoly.Interpret.map f hz context.root.raw.head)
          (DensePoly.Interpret.map f hz a.polynomial)))).1 := by
  exact inverseFactors_map (f := f) (hz := hz) (hs := hs) (hm := hm) (hi := hi) _ _

include hi in
/-- The actual gcd split keeps the selected root in the complementary factor,
which is squarefree and relatively prime to the nonzero operand. The stored gcd
does not vanish at the selected root, and when it is nonconstant the stored
complementary factor is nonconstant of smaller degree than the defining
polynomial. -/
theorem cofactor_spec (a : Element context)
    (hne : a.denote f hz h1 ha hs hm hnat hsign ≠ 0) :
    context.evalPoly f hz h1 ha hs hm hnat hsign a.inverseFactor.2 = 0 ∧
      Squarefree (interpret f hz a.inverseFactor.2) ∧
        IsRelPrime (interpret f hz a.inverseFactor.2) (interpret f hz a.polynomial) ∧
          context.evalPoly f hz h1 ha hs hm hnat hsign a.inverseFactor.1 ≠ 0 ∧
            (0 < a.inverseFactor.1.natDegree →
              1 ≤ a.inverseFactor.2.natDegree ∧
                a.inverseFactor.2.natDegree < context.root.raw.head.natDegree) := by
  let p := DensePoly.Interpret.map f hz context.root.raw.head
  let q := DensePoly.Interpret.map f hz a.polynomial
  let g := DensePoly.monicize (DensePoly.gcd p q)
  let h := (DensePoly.divMod p g).1
  let x := context.rootValue f hz h1 ha hs hm hnat hsign
  have hpzero : (toPolynomial p).eval x = 0 := by
    have he := context.evalPoly_head f hz h1 ha hs hm hnat hsign
    simpa only [Context.evalPoly, interpret_map] using he
  have hden : a.denote f hz h1 ha hs hm hnat hsign = (toPolynomial q).eval x := by
    simp only [denote, Context.evalPoly, interpret_map]
    rfl
  rw [hden] at hne
  have hq : q ≠ 0 := by
    intro hzero
    apply hne
    rw [hzero, toPolynomial_zero, Polynomial.eval_zero]
  have hgraw : DensePoly.gcd p q ≠ 0 := DensePoly.gcd_ne_zero_right p q hq
  have hgdvdp : g ∣ p :=
    DensePoly.monicize_dvd_of_dvd hgraw (DensePoly.gcd_dvd_left p q)
  have hgdvdq : g ∣ q :=
    DensePoly.monicize_dvd_of_dvd hgraw (DensePoly.gcd_dvd_right p q)
  have hrem : (DensePoly.divMod p g).2 = 0 := DensePoly.mod_eq_zero_of_dvd p g hgdvdp
  have hfactor : p = h * g := by
    have hc := DensePoly.divMod_spec p g
    simpa only [h, hrem, DensePoly.add_zero_semiring] using hc.symm
  have hpoly : toPolynomial p = toPolynomial h * toPolynomial g := by
    rw [hfactor, toPolynomial_mul]
  have hgval : (toPolynomial g).eval x ≠ 0 := by
    intro hgzero
    obtain ⟨r, hr⟩ := hgdvdq
    apply hne
    rw [hr, toPolynomial_mul, Polynomial.eval_mul, hgzero, zero_mul]
  have hhzero : (toPolynomial h).eval x = 0 := by
    have he := congrArg (fun t : Polynomial K => t.eval x) hpoly
    rw [Polynomial.eval_mul, hpzero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hgval
  have hsq : Squarefree (toPolynomial h * toPolynomial g) := by
    rw [← hpoly]
    simpa only [interpret_map] using context.head_squarefree f hz h1 ha hs hm hnat hsign
  have hrel : IsRelPrime (toPolynomial h) (toPolynomial g) :=
    IsRelPrime.of_squarefree_mul hsq
  obtain ⟨s, t, hbez⟩ := DensePoly.bezout_monicize_gcd p q
  have hb : toPolynomial g = toPolynomial s * toPolynomial p +
      toPolynomial t * toPolynomial q := by
    have he := congrArg toPolynomial hbez
    simpa only [toPolynomial_add, toPolynomial_mul] using he.symm
  have hcoprime : IsRelPrime (toPolynomial h) (toPolynomial q) := by
    intro z hz_h hz_q
    have hz_p : z ∣ toPolynomial p := by
      rw [hpoly]
      exact dvd_mul_of_dvd_left hz_h _
    have hz_g : z ∣ toPolynomial g := by
      rw [hb]
      exact dvd_add (dvd_mul_of_dvd_right hz_p _) (dvd_mul_of_dvd_right hz_q _)
    exact hrel hz_h hz_g
  have hh : interpret f hz a.inverseFactor.2 = toPolynomial h := by
    rw [interpret_map, a.cofactor_map f hz hs hm hi]
  have hgstored : interpret f hz a.inverseFactor.1 = toPolynomial g := by
    have h1g : a.inverseFactor.1 = DensePoly.monicize (Scaled.gcd context.root.raw.head
        a.polynomial) := by
      simp only [inverseFactor, inverseFactors_eq]
      split <;> rfl
    rw [interpret_map, h1g, DensePoly.Interpret.map_monicize f hz hm hi,
      Scaled.map_gcd_eq_gcd f hz hs hm hi]
  have hprod0 : toPolynomial h * toPolynomial g ≠ 0 := hsq.ne_zero
  have hh0 : toPolynomial h ≠ 0 := left_ne_zero_of_mul hprod0
  have hg0 : toPolynomial g ≠ 0 := right_ne_zero_of_mul hprod0
  have hdeg : context.root.raw.head.natDegree =
      a.inverseFactor.2.natDegree + a.inverseFactor.1.natDegree := by
    rw [← natDegree_interpret f hz context.root.raw.head, ← natDegree_interpret f hz
      a.inverseFactor.2, ← natDegree_interpret f hz a.inverseFactor.1, hh, hgstored,
      interpret_map, hpoly, Polynomial.natDegree_mul hh0 hg0]
  have hhpos : 1 ≤ a.inverseFactor.2.natDegree := by
    rw [← natDegree_interpret f hz a.inverseFactor.2, hh]
    refine Nat.one_le_iff_ne_zero.mpr fun hzdeg => hh0 ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero hzdeg] at hhzero ⊢
    rw [Polynomial.eval_C] at hhzero
    rw [hhzero, Polynomial.C_0]
  refine ⟨?_, ?_, ?_, ?_, fun hgpos => ⟨hhpos, by omega⟩⟩
  · rw [Context.evalPoly, hh]
    exact hhzero
  · rw [hh]
    exact hsq.of_mul_left
  · rw [hh, interpret_map]
    exact hcoprime
  · rw [Context.evalPoly, hgstored]
    exact hgval

include hi in
/-- The one-sided extended gcd returned for the complementary factor is an
actual nonzero constant polynomial over the stored predecessor coefficients. -/
theorem cofactor_constant (a : Element context)
    (hne : a.denote f hz h1 ha hs hm hnat hsign ≠ 0) :
    ∃ c : E, c ≠ 0 ∧
      (Scaled.xgcdLeft a.polynomial a.inverseFactor.2).gcd = DensePoly.C c := by
  let q := a.polynomial
  let h := a.inverseFactor.2
  let eg := Scaled.xgcdLeft q h
  have hcoprime := (a.cofactor_spec f hz h1 ha hs hm hnat hsign hi hne).2.2.1
  have hunit : IsUnit (EuclideanDomain.gcd (interpret f hz q) (interpret f hz h)) :=
    EuclideanDomain.gcd_isUnit_iff.mpr hcoprime.symm.isCoprime
  have hge : eg.gcd = Scaled.gcd q h := Scaled.xgcdLeft_gcd q h
  have hassoc : Associated (interpret f hz eg.gcd)
      (EuclideanDomain.gcd (interpret f hz q) (interpret f hz h)) := by
    rw [hge]
    exact Scaled.interpret_gcd f hz hs hm hi q h
  have hunit' : IsUnit (interpret f hz eg.gcd) := hassoc.isUnit_iff.mpr hunit
  have heg : eg.gcd ≠ 0 := by
    intro hzero
    exact hunit'.ne_zero ((interpret_eq_zero f hz eg.gcd).mpr hzero)
  have hdeg : eg.gcd.natDegree = 0 := by
    have hr := Polynomial.natDegree_eq_zero_of_isUnit hunit'
    simpa only [natDegree_interpret] using hr
  have hsize : eg.gcd.size = 1 := by
    have hpos : 0 < eg.gcd.size := Nat.pos_of_ne_zero (by
      intro hzsize
      exact heg ((DensePoly.size_eq_zero_iff eg.gcd).mp hzsize))
    have hdsize := DensePoly.natDegree_eq_size_sub_one eg.gcd
    omega
  exact ⟨eg.gcd.leadingCoeff, DensePoly.leadingCoeff_ne_zero_of_pos_size eg.gcd (by omega),
    DensePoly.eq_C_leadingCoeff_of_size_one hsize⟩

include hi in
/-- The exact inverse polynomial computed by inversion, from pseudo-division by a
linear operand or from a scaled Bézout coefficient, is the inverse at the selected
root; no successful split or constant gcd is assumed. -/
theorem candidate_spec (a : Element context)
    (hne : a.denote f hz h1 ha hs hm hnat hsign ≠ 0) :
    context.evalPoly f hz h1 ha hs hm hnat hsign a.inverseCandidate =
      (a.denote f hz h1 ha hs hm hnat hsign)⁻¹ := by
  let x := context.rootValue f hz h1 ha hs hm hnat hsign
  -- Any polynomial vanishing at the selected root whose one-sided extended gcd with the
  -- operand is a nonzero constant yields the inverse by its scaled Bézout coefficient.
  have scaled : ∀ h : DensePoly E,
      context.evalPoly f hz h1 ha hs hm hnat hsign h = 0 → ∀ c : E, c ≠ 0 →
      (Scaled.xgcdLeft a.polynomial h).gcd = DensePoly.C c →
      context.evalPoly f hz h1 ha hs hm hnat hsign
          (DensePoly.scale (Scaled.xgcdLeft a.polynomial h).gcd.leadingCoeff⁻¹
            (Scaled.xgcdLeft a.polynomial h).left) =
        (a.denote f hz h1 ha hs hm hnat hsign)⁻¹ := by
    intro h hroot c hc hgcd
    let eg := Scaled.xgcdLeft a.polynomial h
    obtain ⟨t, hbez⟩ := Scaled.interpret_bezout f hz h1 ha hs hm hi a.polynomial h
    have he := congrArg (fun p : Polynomial K => p.eval x) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at he
    have hp : (interpret f hz eg.left).eval x * a.denote f hz h1 ha hs hm hnat hsign = f c := by
      change (interpret f hz eg.left).eval x * a.denote f hz h1 ha hs hm hnat hsign +
        t.eval x * context.evalPoly f hz h1 ha hs hm hnat hsign h =
          (interpret f hz eg.gcd).eval x at he
      rw [hroot, mul_zero, add_zero, hgcd, interpret_C, Polynomial.eval_C] at he
      exact he
    have hc' : f c ≠ 0 := fun hzero => hc ((hz c).mp hzero)
    have hcand : context.evalPoly f hz h1 ha hs hm hnat hsign
        (DensePoly.scale eg.gcd.leadingCoeff⁻¹ eg.left) =
        (f c)⁻¹ * (interpret f hz eg.left).eval x := by
      change (interpret f hz (DensePoly.scale eg.gcd.leadingCoeff⁻¹ eg.left)).eval x = _
      rw [interpret_scale f hz hm, Polynomial.eval_mul, Polynomial.eval_C,
        hi, hgcd, DensePoly.leadingCoeff_C]
    have hprod : a.denote f hz h1 ha hs hm hnat hsign *
        context.evalPoly f hz h1 ha hs hm hnat hsign
          (DensePoly.scale eg.gcd.leadingCoeff⁻¹ eg.left) = 1 := by
      rw [hcand]
      calc
        _ = (f c)⁻¹ * ((interpret f hz eg.left).eval x *
            a.denote f hz h1 ha hs hm hnat hsign) := by ring
        _ = 1 := by rw [hp, inv_mul_cancel₀ hc']
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    exact hprod
  have gcd : context.evalPoly f hz h1 ha hs hm hnat hsign
      (inversePolynomial context.root.raw.head a.polynomial) =
        (a.denote f hz h1 ha hs hm hnat hsign)⁻¹ := by
    rw [inversePolynomial_eq]
    dsimp only
    split
    · next hsize =>
      exact scaled context.root.raw.head (context.evalPoly_head f hz h1 ha hs hm hnat hsign)
        _ (DensePoly.leadingCoeff_ne_zero_of_pos_size _ (by rw [hsize]; exact Nat.one_pos))
        (DensePoly.eq_C_leadingCoeff_of_size_one hsize)
    · obtain ⟨c, hc, hgcd⟩ := a.cofactor_constant f hz h1 ha hs hm hnat hsign hi hne
      exact scaled a.inverseFactor.2
        (a.cofactor_spec f hz h1 ha hs hm hnat hsign hi hne).1 c hc hgcd
  change context.evalPoly f hz h1 ha hs hm hnat hsign
    (invert context.root.raw.head a.polynomial) = _
  unfold invert
  dsimp only
  split
  · exact gcd
  · next hzero =>
    have hhead0 : context.root.raw.head.isZero = false := by simpa using hzero
    simp only [inverseFinish_step _ _ hhead0]
    split
    · split
      · next hsize =>
        -- The first division leaves `r ≡ p`; pseudo-division gives `bⁿ·head = q·r + c`,
        -- so at the selected root `q·p = -c`.
        let head := context.root.raw.head
        let r := (Scaled.divModInv a.polynomial head).1.2
        let qr := DensePoly.pseudoDivMod head r
        have hhead : (interpret f hz head).eval x = 0 :=
          context.evalPoly_head f hz h1 ha hs hm hnat hsign
        have hpr : (interpret f hz r).eval x = a.denote f hz h1 ha hs hm hnat hsign := by
          have hrem : interpret f hz r = interpret f hz a.polynomial % interpret f hz head := by
            have h := congrArg Prod.snd (Scaled.map_divMod_eq_divMod f hz hs hm hi a.polynomial head)
            dsimp only at h
            change interpret f hz (Scaled.divModInv a.polynomial head).1.2 = _
            simp only [interpret_map]
            rw [Scaled.divModInv_fst, h]
            exact toPolynomial_mod _ _
          rw [hrem, EuclideanDomain.mod_eq_sub_mul_div, Polynomial.eval_sub, Polynomial.eval_mul,
            hhead, zero_mul, sub_zero]
          rfl
        have hrec := pseudo_reconstruct f hz h1 ha hs hm head r
        have he := congrArg (fun p : Polynomial K => p.eval x) hrec
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at he
        have hr : qr.2 = DensePoly.C qr.2.leadingCoeff :=
          DensePoly.eq_C_leadingCoeff_of_size_one hsize
        have hc : qr.2.leadingCoeff ≠ 0 :=
          DensePoly.leadingCoeff_ne_zero_of_pos_size _ (by rw [hsize]; exact Nat.one_pos)
        have hc' : f qr.2.leadingCoeff ≠ 0 := fun hzero => hc ((hz _).mp hzero)
        have hp : (interpret f hz qr.1).eval x * a.denote f hz h1 ha hs hm hnat hsign =
            -f qr.2.leadingCoeff := by
          change _ = (interpret f hz qr.1).eval x * (interpret f hz r).eval x +
            (interpret f hz qr.2).eval x at he
          rw [hhead, mul_zero, hr, interpret_C, Polynomial.eval_C, hpr] at he
          linear_combination -he
        have hcand : context.evalPoly f hz h1 ha hs hm hnat hsign
            (DensePoly.scale qr.2.leadingCoeff⁻¹ (0 - qr.1)) =
            -((f qr.2.leadingCoeff)⁻¹ * (interpret f hz qr.1).eval x) := by
          change (interpret f hz (DensePoly.scale qr.2.leadingCoeff⁻¹ (0 - qr.1))).eval x = _
          rw [interpret_scale f hz hm, interpret_sub f hz hs, interpret_zero, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_zero, hi]
          ring
        have hprod : a.denote f hz h1 ha hs hm hnat hsign *
            context.evalPoly f hz h1 ha hs hm hnat hsign
              (DensePoly.scale qr.2.leadingCoeff⁻¹ (0 - qr.1)) = 1 := by
          rw [hcand]
          calc
            _ = -((f qr.2.leadingCoeff)⁻¹ * ((interpret f hz qr.1).eval x *
                a.denote f hz h1 ha hs hm hnat hsign)) := by ring
            _ = 1 := by rw [hp, mul_neg, neg_neg, inv_mul_cancel₀ hc']
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne]
        exact hprod
      · exact gcd
    · exact gcd

include hn hi in
/-- Inversion is total, fixes canonical zero, and inverts every nonzero value. -/
theorem denote_inv (a : Element context) :
    (a⁻¹).denote f hz h1 ha hs hm hnat hsign =
      (a.denote f hz h1 ha hs hm hnat hsign)⁻¹ := by
  change (inv a).denote f hz h1 ha hs hm hnat hsign = _
  unfold inv
  cases h : a.stored with
  | none =>
    have ha0 : a = 0 := by apply ext; rw [stored_zero]; exact h
    rw [ha0, denote_zero, inv_zero]
  | some p =>
    rw [denote_ofPoly f hz h1 ha hs hm hnat hsign hn hi]
    apply candidate_spec f hz h1 ha hs hm hnat hsign hi a
    intro hzero
    have hsignzero : a.sign = 0 := by
      rw [a.sign_spec f hz h1 ha hs hm hnat hsign hn hi, hzero]
      simp only [_root_.sign_zero, SignType.coe_zero]
    exact p.nonzero (by simpa only [sign, h] using hsignzero)

include hn hi in
/-- If `f` also preserves negation and inversion (`hn`, `hi`), division of elements is division
of their values in `K`. -/
theorem denote_div (a b : Element context) :
    (a / b).denote f hz h1 ha hs hm hnat hsign =
      a.denote f hz h1 ha hs hm hnat hsign / b.denote f hz h1 ha hs hm hnat hsign := by
  change (a * b⁻¹).denote f hz h1 ha hs hm hnat hsign = _
  rw [denote_mul f hz h1 ha hs hm hnat hsign hn hi,
    denote_inv f hz h1 ha hs hm hnat hsign hn hi, div_eq_mul_inv]

end Element

end Hex.RealClosure.Algebraic

/-- info: 'Hex.RealClosure.Algebraic.Context.buildSigns_ne_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.buildSigns_ne_error
/-- info: 'Hex.RealClosure.Algebraic.Element.denote_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Element.denote_eq_zero
/-- info: 'Hex.RealClosure.Algebraic.Element.denote_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Element.denote_inv
/-- info: 'Hex.RealClosure.Algebraic.Element.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Element.compare_spec

/-- info: 'Hex.RealClosure.Algebraic.Context.handle_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.handle_success

/-- info: 'Hex.RealClosure.Algebraic.Context.queryPoly_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.queryPoly_sign

/-- info: 'Hex.RealClosure.Algebraic.Context.signQuery_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.signQuery_spec

/-- info: 'Hex.RealClosure.Algebraic.Context.signPoly_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.signPoly_spec

/-- info: 'Hex.RealClosure.Algebraic.Context.intervalSign?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.intervalSign?_spec

/-- info: 'Hex.RealClosure.Algebraic.Context.singleSign?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.singleSign?_spec
