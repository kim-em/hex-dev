/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSturm
public import HexRealRootsTheory.TarskiGcd

public section

namespace HexSturmTheory

open Hex DensePoly HexPolyTheory.Interpret

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strict extended order under interpretation of finite endpoints. -/
@[expose] def EndpointLt (f : E → K) : Endpoint E → Endpoint E → Prop
  | .negInf, .finite _ | .negInf, .posInf | .finite _, .posInf => True
  | .finite a, .finite b => f a < f b
  | _, _ => False

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- Negative infinity is below precisely the other endpoints. -/
@[simp] theorem EndpointLt.negInf_lt_iff (f : E → K) (b : Endpoint E) :
    EndpointLt f .negInf b ↔ b ≠ .negInf := by
  cases b <;> simp [EndpointLt]

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- Positive infinity is above precisely the other endpoints. -/
@[simp] theorem EndpointLt.lt_posInf_iff (f : E → K) (a : Endpoint E) :
    EndpointLt f a .posInf ↔ a ≠ .posInf := by
  cases a <;> simp [EndpointLt]

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- No endpoint is above positive infinity. -/
@[simp] theorem EndpointLt.not_posInf_lt (f : E → K) (b : Endpoint E) :
    ¬ EndpointLt f .posInf b := by
  cases b <;> simp [EndpointLt]

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- No endpoint is below negative infinity. -/
@[simp] theorem EndpointLt.not_lt_negInf (f : E → K) (a : Endpoint E) :
    ¬ EndpointLt f a .negInf := by
  cases a <;> simp [EndpointLt]

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- Finite endpoint order is the order of the interpreted coefficients. -/
@[simp] theorem EndpointLt.finite_iff (f : E → K) (a b : E) :
    EndpointLt f (.finite a) (.finite b) ↔ f a < f b := Iff.rfl

omit [Zero E] [DecidableEq E] [Field K] [DecidableEq K] [IsStrictOrderedRing K] in
/-- Mapping finite endpoints composes their interpretation; infinities stay fixed. -/
@[simp] theorem EndpointLt.map {D : Type w} (g : D → K) (c : E → D)
    (a b : Endpoint E) :
    EndpointLt g (a.map c) (b.map c) ↔ EndpointLt (g ∘ c) a b := by
  cases a <;> cases b <;> rfl

/-- Infinite endpoints impose no evaluation condition. -/
@[expose] def Nonvanishing (f : E → K) (p : Polynomial K) : Endpoint E → Prop
  | .finite a => p.eval (f a) ≠ 0
  | _ => True

omit [Zero E] [DecidableEq E] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Negative infinity imposes no polynomial nonvanishing guard. -/
@[simp] theorem Nonvanishing.negInf (f : E → K) (p : Polynomial K) :
    Nonvanishing f p .negInf := trivial

omit [Zero E] [DecidableEq E] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Positive infinity imposes no polynomial nonvanishing guard. -/
@[simp] theorem Nonvanishing.posInf (f : E → K) (p : Polynomial K) :
    Nonvanishing f p .posInf := trivial

omit [Zero E] [DecidableEq E] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- A finite endpoint must have nonzero interpreted polynomial value. -/
@[simp] theorem Nonvanishing.finite_iff (f : E → K) (p : Polynomial K) (a : E) :
    Nonvanishing f p (.finite a) ↔ p.eval (f a) ≠ 0 := Iff.rfl

omit [Zero E] [DecidableEq E] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Mapping an endpoint composes the finite evaluation map and retains infinities. -/
@[simp] theorem Nonvanishing.map {D : Type w} (g : D → K) (c : E → D)
    (p : Polynomial K) (a : Endpoint E) :
    Nonvanishing g p (a.map c) ↔ Nonvanishing (g ∘ c) p a := by
  cases a <;> rfl

omit [Zero E] [DecidableEq E] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- A nonzero constant factor preserves endpoint nonvanishing. -/
theorem Nonvanishing.scale (f : E → K) (p : Polynomial K) (a : Endpoint E)
    (c : K) (hc : c ≠ 0) :
    Nonvanishing f (Polynomial.C c * p) a ↔ Nonvanishing f p a := by
  cases a <;> simp [Nonvanishing, Polynomial.eval_mul, Polynomial.eval_C, hc]

/-- The exact mathematical domain of an ordered-field query. -/
@[expose] def Domain (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
    (p : DensePoly E) (a b : Endpoint E) : Prop :=
  interpret f hz p ≠ 0 ∧ Squarefree (interpret f hz p) ∧ EndpointLt f a b ∧
    Nonvanishing f (interpret f hz p) a ∧ Nonvanishing f (interpret f hz p) b

omit [IsStrictOrderedRing K] in
/-- A valid domain has a nonzero squarefree head, ordered endpoints and
nonvanishing at each finite endpoint. -/
theorem domain_iff (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
    (p : DensePoly E) (a b : Endpoint E) :
    Domain f hz p a b ↔
      interpret f hz p ≠ 0 ∧ Squarefree (interpret f hz p) ∧ EndpointLt f a b ∧
        Nonvanishing f (interpret f hz p) a ∧ Nonvanishing f (interpret f hz p) b := Iff.rfl

omit [IsStrictOrderedRing K] in
/-- A lawful domain has a nonzero interpreted head. -/
theorem Domain.head_ne_zero {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    interpret f hz p ≠ 0 := h.1

omit [IsStrictOrderedRing K] in
/-- The interpreted head of a lawful domain is squarefree. -/
theorem Domain.squarefree {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    Squarefree (interpret f hz p) := h.2.1

omit [IsStrictOrderedRing K] in
/-- A lawful domain has strictly ordered interpreted endpoints. -/
theorem Domain.lt {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    EndpointLt f a b := h.2.2.1

omit [IsStrictOrderedRing K] in
/-- A lawful domain retains the lower endpoint nonvanishing guard. -/
theorem Domain.lower_nonvanishing {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    Nonvanishing f (interpret f hz p) a := h.2.2.2.1

omit [IsStrictOrderedRing K] in
/-- A lawful domain retains the upper endpoint nonvanishing guard. -/
theorem Domain.upper_nonvanishing {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    Nonvanishing f (interpret f hz p) b := h.2.2.2.2

/-- The domain of a root-sum query: a nonzero head with ordered endpoints and
nonvanishing at each finite endpoint. Repeated roots are allowed. -/
@[expose] def QueryDomain (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
    (p : DensePoly E) (a b : Endpoint E) : Prop :=
  interpret f hz p ≠ 0 ∧ EndpointLt f a b ∧
    Nonvanishing f (interpret f hz p) a ∧ Nonvanishing f (interpret f hz p) b

omit [IsStrictOrderedRing K] in
/-- The squarefree query domain is the root-sum domain with a squarefree head. -/
theorem domain_iff_query (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
    (p : DensePoly E) (a b : Endpoint E) :
    Domain f hz p a b ↔ QueryDomain f hz p a b ∧ Squarefree (interpret f hz p) := by
  constructor
  · rintro ⟨hp, hsf, hab, ha, hb⟩
    exact ⟨⟨hp, hab, ha, hb⟩, hsf⟩
  · rintro ⟨⟨hp, hab, ha, hb⟩, hsf⟩
    exact ⟨hp, hsf, hab, ha, hb⟩

omit [IsStrictOrderedRing K] in
/-- A lawful domain is a root-sum domain. -/
theorem Domain.query {f : E → K} {hz : ∀ a, f a = 0 ↔ a = 0}
    {p : DensePoly E} {a b : Endpoint E} (h : Domain f hz p a b) :
    QueryDomain f hz p a b :=
  ((domain_iff_query f hz p a b).mp h).1

variable [One E] [Add E] [Sub E] [Mul E] [Neg E] [NatCast E] [Inv E]
variable (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
variable (ha : ∀ a b, f (a + b) = f a + f b)
variable (hs : ∀ a b, f (a - b) = f a - f b)
variable (hm : ∀ a b, f (a * b) = f a * f b)
variable (sign : E → Int)
variable (hneg : ∀ a, sign a < 0 ↔ f a < 0)
variable (hzero : ∀ a, sign a = 0 ↔ f a = 0)

include hs hneg in
omit [DecidableEq K] [One E] [Neg E] [NatCast E] [Inv E] in
/-- Finite comparison signs and structural infinity order give strict
mathematical endpoint order. -/
theorem endpoint_lt (a b : Endpoint E) :
    a.lt (EndpointSigns.ofSign sign) b = true ↔ EndpointLt f a b := by
  cases a <;> cases b <;>
    simp [Endpoint.lt, EndpointSigns.ofSign, hneg, hs]

include hz ha hm hzero in
omit [LinearOrder K] [IsStrictOrderedRing K] [One E] [Neg E] [NatCast E] [Inv E] in
/-- Horner nonvanishing reflects semantic evaluation. -/
theorem endpoint_nonvanishing (p : DensePoly E) (a : Endpoint E) :
    a.nonvanishing (EndpointSigns.ofSign sign) p = true ↔ Nonvanishing f (interpret f hz p) a := by
  cases a <;>
    simp [Endpoint.nonvanishing, EndpointSigns.ofSign, hzero, eval_interpret f hz ha hm]

include hz ha hs hm hneg hzero in
omit [One E] [NatCast E] [Neg E] [Inv E] in
/-- All executable endpoint guards have their exact semantic meaning. -/
theorem checkEndpoints_iff (p : DensePoly E) (a b : Endpoint E) :
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign) p a b = true ↔
      interpret f hz p ≠ 0 ∧ EndpointLt f a b ∧
        Nonvanishing f (interpret f hz p) a ∧ Nonvanishing f (interpret f hz p) b := by
  have hp : (!p.isZero) = true ↔ interpret f hz p ≠ 0 := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    change (¬ p.isZero = true) ↔ _
    rw [DensePoly.isZero_eq_true_iff, DensePoly.size_eq_zero_iff]
    exact not_congr (interpret_eq_zero f hz p).symm
  simp only [TarskiCertificate.checkEndpoints, Bool.and_eq_true, hp, endpoint_lt f hs sign hneg,
    endpoint_nonvanishing f hz ha hm sign hzero, and_assoc]

include hz ha hs hm hneg hzero in
omit [One E] [NatCast E] [Neg E] [Inv E] in
/-- The executable endpoint guards decide exactly the root-sum domain. -/
theorem checkEndpoints_iff_query (p : DensePoly E) (a b : Endpoint E) :
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign) p a b = true ↔
      QueryDomain f hz p a b :=
  checkEndpoints_iff f hz ha hs hm sign hneg hzero p a b

include hz ha hs hm hneg hzero in
/-- Root-sum querying fails exactly off its mathematical domain. -/
theorem queryRootSum_isSome (p g : DensePoly E) (a b : Endpoint E) :
    (Sturm.queryRootSum sign p g a b).isSome = true ↔ QueryDomain f hz p a b := by
  change (TarskiCertificate.queryRootSum sign (EndpointSigns.ofSign sign) (Sturm.normalize sign)
    p g a b).isSome = true ↔ _
  rw [TarskiCertificate.queryRootSum_isSome]
  exact checkEndpoints_iff_query f hz ha hs hm sign hneg hzero p a b

include hz ha hs hm hneg hzero in
omit [One E] [Neg E] [Inv E] in
/-- Accepted root-sum replay establishes the root-sum domain. -/
theorem checkRootSum_domain {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (p g : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx)
    (hc : Sturm.checkRootSum sign context p g a b value cert = true) : QueryDomain f hz p a b := by
  simp only [Sturm.checkRootSum, TarskiCertificate.checkRootSum, Bool.and_eq_true] at hc
  exact (checkEndpoints_iff_query f hz ha hs hm sign hneg hzero p a b).mp hc.1.2

variable (h1 : f (1 : E) = 1) (hn : ∀ a, f (-a) = -f a)
variable (hi : ∀ a, f a⁻¹ = (f a)⁻¹)
variable (hnat : ∀ n : Nat, f (n : E) = (n : K))
variable (hpos : ∀ a, sign a = 1 ↔ 0 < f a)

include hz hm hneg hn hi in
omit [Add E] [Sub E] [NatCast E] in
/-- Field normalization divides by a positive absolute leading coefficient,
so even a negative leading sign is retained by the actual chain entry. -/
theorem normalize_eq (p : DensePoly E) (hp : p ≠ 0) :
    0 < f (Sturm.normalize sign p).1 ∧
      Polynomial.C (f (Sturm.normalize sign p).1) *
        interpret f hz (Sturm.normalize sign p).2 = interpret f hz p := by
  have hl : f p.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_interpret f hz p]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => hp ((interpret_eq_zero f hz p).mp h))
  have hfactor : 0 < f (if sign p.leadingCoeff < 0 then -p.leadingCoeff else p.leadingCoeff) := by
    split
    · rename_i h
      rw [hn]
      exact neg_pos.mpr ((hneg _).mp h)
    · rename_i h
      exact lt_of_le_of_ne (le_of_not_gt (fun hh => h ((hneg _).mpr hh))) (Ne.symm hl)
  refine ⟨hfactor, ?_⟩
  by_cases hunit : p.size = 1 ∧ (1 : E) * 1 = 1 ∧ (1 : E) ≠ 0
  · obtain ⟨hsize, hone, hnz⟩ := hunit
    have hf1 : f (1 : E) = 1 := by
      have h := hm (1 : E) 1
      rw [hone] at h
      have hne : f (1 : E) ≠ 0 := fun h0 => hnz ((hz _).mp h0)
      exact (mul_eq_left₀ hne).mp h.symm
    have hdeg : (interpret f hz p).natDegree = 0 := by
      rw [natDegree_interpret, DensePoly.natDegree_eq_size_sub_one, hsize]
    have hconst : interpret f hz p = Polynomial.C (f p.leadingCoeff) := by
      rw [← leadingCoeff_interpret f hz p, Polynomial.leadingCoeff, hdeg]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
    simp only [Sturm.normalize, hsize, hone, hnz, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, interpret_C, hconst, ← Polynomial.C_mul]
    by_cases hs : sign p.leadingCoeff < 0 <;> simp [hs, hn, hf1]
  · simp only [Sturm.normalize, hunit, ↓reduceIte, interpret_scale f hz hm, hi]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (ne_of_gt hfactor), Polynomial.C_1, one_mul]

include hz ha hs hm h1 hn hi hpos hneg in
/-- The field frontend uses the shared producer with positive normalization. -/
theorem chain_checks (p g : DensePoly E) (hp : p ≠ 0) :
    SignedRemainderChain.check sign p g (SignedRemainderChain.build sign (Sturm.normalize sign) p g) = true := by
  exact HexRealRootsTheory.Tarski.build_checks f hz ha hs hm h1 hn sign hpos hneg
    (Sturm.normalize sign) (normalize_eq f hz hm sign hneg hn hi) p g hp

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- Query failure is exactly mathematical domain failure, for arbitrary
noninjective coefficient interpretations into ordered fields. -/
theorem query_isSome (p g : DensePoly E) (a b : Endpoint E) :
    (Sturm.query sign p g a b).isSome = true ↔ Domain f hz p a b := by
  change (TarskiCertificate.query sign (EndpointSigns.ofSign sign) (Sturm.normalize sign) p g a b).isSome = true ↔ _
  rw [HexRealRootsTheory.Tarski.query_isSome f hz ha hs hm hnat sign hpos h1
    (EndpointSigns.ofSign sign) (Sturm.normalize sign) (chain_checks f hz ha hs hm sign hneg h1 hn hi hpos),
    checkEndpoints_iff f hz ha hs hm sign hneg hzero]
  simp only [domain_iff, and_left_comm, and_comm]

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- Preparation succeeds on exactly the same mathematical domain. -/
theorem prepare_isSome (p : DensePoly E) (a b : Endpoint E) :
    (Sturm.prepare sign p a b).isSome = true ↔ Domain f hz p a b := by
  rw [Sturm.prepare_isSome sign p 1 a b]
  exact query_isSome f hz ha hs hm sign hneg hzero h1 hn hi hnat hpos p 1 a b

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- Successful preparation establishes the domain and exact input bindings. -/
theorem prepare_sound (p : DensePoly E) (a b : Endpoint E) (domain : Sturm.PreparedDomain E)
    (h : Sturm.prepare sign p a b = some domain) :
    Domain f hz p a b ∧ domain.sign = sign ∧ domain.head = p ∧
      domain.lower = a ∧ domain.upper = b := by
  refine ⟨(prepare_isSome f hz ha hs hm sign hneg hzero h1 hn hi hnat hpos p a b).mp ?_,
    Sturm.prepare_eq_some sign p a b domain h⟩
  rw [h]
  rfl

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- Every opaque prepared object carries a valid domain for its bound inputs. -/
theorem prepared_domain (domain : Sturm.PreparedDomain E) (hsign : domain.sign = sign) :
    Domain f hz domain.head domain.lower domain.upper := by
  apply (query_isSome f hz ha hs hm sign hneg hzero h1 hn hi hnat hpos
    domain.head 1 domain.lower domain.upper).mp
  rw [← hsign, Sturm.query_prepared]
  rfl

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- Reusing a head's stored chain succeeds on exactly the mathematical domains
with the requested endpoints, including finite and infinite bounds. -/
theorem withEndpoints_isSome (domain : Sturm.PreparedDomain E)
    (binding : domain.sign = sign) (a b : Endpoint E) :
    (domain.withEndpoints? a b).isSome = true ↔ Domain f hz domain.head a b := by
  rw [Sturm.PreparedDomain.withEndpoints_eq, binding]
  exact prepare_isSome f hz ha hs hm sign hneg hzero h1 hn hi hnat hpos domain.head a b

include hz ha hs hm h1 hn hi hnat hpos hneg hzero in
/-- The actual retargeted object has a valid domain at its new endpoints.
Literal head, sign and chain preservation are supplied by the core bindings theorem. -/
theorem withEndpoints_domain (domain next : Sturm.PreparedDomain E)
    (binding : domain.sign = sign) (a b : Endpoint E)
    (result : domain.withEndpoints? a b = some next) : Domain f hz next.head a b := by
  have prepared := (Sturm.PreparedDomain.withEndpoints_eq domain a b).symm.trans result
  rw [binding] at prepared
  obtain ⟨valid, _, head, _, _⟩ :=
    prepare_sound f hz ha hs hm sign hneg hzero h1 hn hi hnat hpos domain.head a b next prepared
  rw [head]
  exact valid

include hz ha hs hm h1 hn hi hpos hneg in
/-- Every produced certificate passes the shared literal replay. The sign
range is a law of the supplied exact coefficient sign operation. -/
theorem certify_checks (hbound : ∀ x, -1 ≤ sign x ∧ sign x ≤ 1)
    {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (p g : DensePoly E) (a b : Endpoint E) (cert : TarskiCertificate E E Ctx)
    (hcert : Sturm.certify sign context p g a b = some cert) :
    Sturm.check sign context p g a b cert.value cert = true := by
  apply TarskiCertificate.certify_checks sign (EndpointSigns.ofSign sign) (Sturm.normalize sign)
    (chain_checks f hz ha hs hm sign hneg h1 hn hi hpos) _ context p g a b cert hcert
  intro q e
  exact Endpoint.signAt_bounds sign (EndpointSigns.ofSign sign) hbound
    (fun q x => hbound (q.eval x)) q e

include hz ha hs hm h1 hn hi hpos hneg in
/-- Every produced root-sum certificate passes root-sum replay. -/
theorem certifyRootSum_checks (hbound : ∀ x, -1 ≤ sign x ∧ sign x ≤ 1)
    {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (p g : DensePoly E) (a b : Endpoint E) (cert : TarskiCertificate E E Ctx)
    (hcert : Sturm.certifyRootSum sign context p g a b = some cert) :
    Sturm.checkRootSum sign context p g a b cert.value cert = true := by
  apply TarskiCertificate.certifyRootSum_checks sign (EndpointSigns.ofSign sign) (Sturm.normalize sign)
    (chain_checks f hz ha hs hm sign hneg h1 hn hi hpos) _ context p g a b cert hcert
  intro q e
  exact Endpoint.signAt_bounds sign (EndpointSigns.ofSign sign) hbound
    (fun q x => hbound (q.eval x)) q e

include hz ha hs hm h1 hn hi hpos hneg in
/-- Prepared certificates pass replay with their exact bound inputs and context. -/
theorem certifyPrepared_checks (hbound : ∀ x, -1 ≤ sign x ∧ sign x ≤ 1)
    {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hsign : domain.sign = sign) (g : DensePoly E) :
    Sturm.check sign context domain.head g domain.lower domain.upper
      (Sturm.certifyPrepared context domain g).value
      (Sturm.certifyPrepared context domain g) = true := by
  apply certify_checks f hz ha hs hm sign hneg h1 hn hi hpos hbound
    context domain.head g domain.lower domain.upper
  rw [← hsign]
  exact Sturm.certify_prepared context domain g

include hz ha hs hm h1 hn hi hpos hneg in
/-- Reusing the query-one chain still produces an accepted literal certificate
at this domain's current endpoints and the caller's exact context. -/
theorem certifyCountPrepared_checks (hbound : ∀ x, -1 ≤ sign x ∧ sign x ≤ 1)
    {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (domain : Sturm.PreparedDomain E) (binding : domain.sign = sign) :
    Sturm.check sign context domain.head 1 domain.lower domain.upper
      (Sturm.countPrepared domain) (Sturm.certifyCountPrepared context domain) = true := by
  rw [Sturm.countPrepared_eq, Sturm.certifyCountPrepared_eq,
    ← Sturm.certifyPrepared_value context domain 1]
  exact certifyPrepared_checks f hz ha hs hm sign hneg h1 hn hi hpos hbound context domain binding 1

include hz ha hs hm h1 hnat hpos hneg hzero in
omit [Neg E] [Inv E] in
/-- Accepted replay establishes the mathematical domain from its supplied
squarefree witness, without running a gcd or query producer. -/
theorem check_domain {Ctx : Type w} [DecidableEq Ctx] (context : Ctx)
    (p g : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx)
    (hc : Sturm.check sign context p g a b value cert = true) : Domain f hz p a b := by
  simp only [Sturm.check, TarskiCertificate.check_eq, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] at hc
  obtain ⟨_, _, _, _, _, _, hg, hsf, hconst, _⟩ := hc
  obtain ⟨hp, hab, ha', hb'⟩ := (checkEndpoints_iff f hz ha hs hm sign hneg hzero p a b).mp hg
  exact ⟨hp, (HexRealRootsTheory.Tarski.check_squarefree f hz ha hs hm hnat sign hpos h1
    p cert.squarefree hsf).mp hconst, hab, ha', hb'⟩

omit [IsStrictOrderedRing K] in
/-- Canonical ordered coefficients provide the exact sign laws used by the
representation-independent frontend proofs. -/
theorem orderSign_spec (x : K) :
    (Sturm.orderSign x = 1 ↔ 0 < x) ∧ (Sturm.orderSign x < 0 ↔ x < 0) ∧
      (Sturm.orderSign x = 0 ↔ x = 0) ∧ -1 ≤ Sturm.orderSign x ∧ Sturm.orderSign x ≤ 1 := by
  by_cases hn : x < 0
  · simp [Sturm.orderSign, hn, ne_of_lt hn, not_lt_of_ge (le_of_lt hn)]
  · by_cases hz : x = 0
    · simp [Sturm.orderSign, hz]
    · have hp : 0 < x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      simp [Sturm.orderSign, hn, hz, hp]

end HexSturmTheory
